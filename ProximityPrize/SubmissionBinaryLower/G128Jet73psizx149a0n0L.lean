import ProximityPrize.SubmissionBinaryLower.WidePrice73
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
private noncomputable def fg73r2:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fg73r3:FQ.R:=.le (.mul (4) (.k 128)) (.v 0)
private noncomputable def fg73r4:FQ.R:=.lt (.v 0) (.mul (4) (.k 128))
private noncomputable def fg73r5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fg73r6:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def fg73r7:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def fg73r8:FQ.R:=.le (.v 0) (.sub (.v 1) (.mul (2) (.v 2)))
private noncomputable def fg73r9:FQ.R:=.le (.add (.sub (.v 1) (.mul (2) (.v 2))) (.k 1)) (.v 0)
private noncomputable def fg73r10:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fg73r11:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 128))
private noncomputable def fg73r12:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r13:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r14:FQ.R:=.le (.mul (2) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r15:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fg73r16:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r17:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fg73r18:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 0)))
private noncomputable def fg73r19:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.mul (4) (.v 5)))
private noncomputable def fg73r20:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fg73r21:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fg73r22:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fg73r23:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fg73r24:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 0)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def fg73r25:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fg73r26:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fg73r27:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 5)) (.mul (2) (.v 3)))
private noncomputable def fg73r28:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fg73r29:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 42))
private noncomputable def fg73r30:FQ.R:=.le (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def fg73r31:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 0)) (.k 1)) (.v 4)) (.v 5)) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def fg73r32:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fg73r33:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def fg73r34:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fg73r35:FQ.R:=.le (.sub (.mul (2) (.v 0)) (.mul (2) (.v 2))) (.v 4)
private noncomputable def fg73r36:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 0))) (.v 4)) (.v 3)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def fg73r37:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fg73r38:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fg73r39:FQ.R:=.le (.add (.v 2) (.v 7)) (.k 1)
private noncomputable def fg73r40:FQ.R:=.le (.add (.sub (.mul (4) (.v 7)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 5)) (.v 0))
private noncomputable def fg73r41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 1)) (.v 0))) (.k 128)
private noncomputable def fg73r42:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def fg73r43:FQ.R:=.le (.v 4) (.add (.v 5) (.v 1))
private noncomputable def fg73r44:FQ.R:=.le (.sub (.mul (2) (.v 4)) (.mul (2) (.v 1))) (.v 7)
private noncomputable def fg73r45:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.v 7)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 1))) (.k 1))
private noncomputable def fg73r46:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def fg73r47:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (2) (.k 128))
private noncomputable def fg73r48:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4)))
private noncomputable def fg73r49:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def fg73r50:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def fg73r51:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fg73r52:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def fg73r53:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def fg73r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 128))
private noncomputable def fg73r55:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def fg73r56:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fg73r57:FQ.R:=.le (.add (.v 2) (.v 0)) (.k 1)
private noncomputable def fg73r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def fg73r59:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fg73r60:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 6)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def fg73r61:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 1)) (.v 4))
private noncomputable def fg73r62:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fg73r63:FQ.R:=.le (.v 0) (.k 69)
private noncomputable def fg73r64:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fg73r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def fg73r66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r67:FQ.R:=.le (.add (.v 5) (.v 6)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 7)) (.v 1)) (.mul (3) (.v 0))) (.mul (4) (.v 8))) (.v 6)) (.v 3)) (.v 0))
private noncomputable def fg73r68:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fg73r69:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fg73r70:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 57))
private noncomputable def fg73r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (3) (.k 128))
private noncomputable def fg73r72:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fg73r73:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fg73r74:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 2))
private noncomputable def fg73r75:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fg73r76:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 2)
private noncomputable def fg73r77:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 2)) (.k 1)) (.v 8)) (.v 4)) (.sub (.add (.mul (3) (.v 8)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def fg73r78:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fg73r79:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 2))) (.mul (3) (.k 128))
private noncomputable def fg73r80:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.v 2)) (.v 3))) (.mul (15) (.v 3))) (.mul (42) (.v 4))) (.k 31)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.k 1)) (.v 3)) (.v 2)))) (.mul (2) (.v 6))
private noncomputable def fg73r81:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 5))
private noncomputable def fg73r82:FQ.R:=.le (.add (.v 4) (.v 8)) (.k 1)
private noncomputable def fg73r83:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 1)) (.v 3)) (.v 2))
private noncomputable def fg73r84:FQ.R:=.le (.v 6) (.k 1013)
private noncomputable def fg73r85:FQ.R:=.eq (.v 7) (.k 128)
private noncomputable def fg73r86:FQ.R:=.le (.sub (.v 5) (.v 3)) (.mul (2) (.k 42))
private noncomputable def fg73r87:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 0) (.v 5)) (.v 1)))
private noncomputable def fg73r88:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40109760000) (.sub (.v 0) (.v 1))) (.mul (37345379200) (.v 1))) (.mul (-38132419200) (.v 2))) (.mul (8121678212) (.v 3))) (.mul (22840241788) (.sub (.v 4) (.v 5)))) (.mul (-30961920000) (.v 6))) (.mul (-5072569980) (.sub (.v 7) (.v 5)))) (.mul (27449541882) (.v 8))) (.mul (565477248) (.v 9))) (.mul (7321790400) (.v 10))) (.mul (1086136200) (.v 11))) (.mul (44544581) (.v 12))) (.mul (1134508752) (.v 13))) (.k 0)
private noncomputable def fg73r89:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fg73r90:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fg73r91:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fg73r92:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def fg73r93:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fg73r94:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fg73r95:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fg73r96:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fg73r97:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fg73r98:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fg73r99:FQ.R:=.le (.mul (0) (.k 128)) (.v 13)
private noncomputable def fg73r100:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fg73r101:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fg73r102:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def fg73r103:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def fg73r104:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fg73r105:FQ.R:=.le (.mul (-4) (.k 128)) (.v 12)
private noncomputable def fg73r106:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fg73r107:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fg73r108:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fg73r109:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fg73r110:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fg73r111:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fg73r112:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fg73r113:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fg73r114:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r115:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fg73r116:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r117:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 14)
private noncomputable def fg73r118:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fg73r119:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fg73r120:FQ.R:=.le (.mul (-3) (.k 128)) (.v 13)
private noncomputable def fg73r121:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def fg73r122:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def fg73r123:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fg73r124:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def fg73r125:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r126:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fg73r127:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def fg73r128:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def fg73r129:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def fg73r130:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fg73r131:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fg73r132:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fg73r133:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def fg73r134:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def fg73r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r136:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def fg73r137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def fg73r138:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def fg73r139:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fg73r140:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r141:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def fg73r142:FQ.R:=.le (.mul (-8) (.k 128)) (.v 12)
private noncomputable def fg73r143:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def fg73r144:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def fg73r145:FQ.R:=.le (.mul (-12) (.k 128)) (.v 12)
private noncomputable def fg73r146:FQ.R:=.le (.mul (3) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r147:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40109760000) (.sub (.v 0) (.v 1))) (.mul (37345379200) (.v 1))) (.mul (-38132419200) (.v 2))) (.mul (8121678212) (.v 3))) (.mul (22840241788) (.sub (.v 4) (.v 5)))) (.mul (-30961920000) (.v 6))) (.mul (-5072569980) (.sub (.v 7) (.v 5)))) (.mul (27449541882) (.v 8))) (.mul (38132419200) (.v 6))) (.mul (565477248) (.v 9))) (.mul (7321790400) (.v 10))) (.mul (-13724770941) (.v 11))) (.mul (1086136200) (.v 12))) (.mul (44544581) (.v 13))) (.mul (1134508752) (.v 14))) (.k 0)
private noncomputable def fg73r148:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def fg73r149:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r150:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fg73r151:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def fg73r152:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fg73r153:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fg73r154:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fg73r155:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fg73r156:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fg73r157:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fg73r158:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fg73r159:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def fg73r160:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fg73r161:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 13)
private noncomputable def fg73r162:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fg73r164:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r165:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fg73r166:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def fg73r167:FQ.R:=.le (.mul (2) (.k 128)) (.v 12)
private noncomputable def fg73r168:FQ.R:=.le (.mul (0) (.k 128)) (.v 14)
private noncomputable def fg73r169:FQ.R:=.le (.mul (9) (.k 128)) (.v 13)
private noncomputable def fg73r170:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fg73r171:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def fg73r172:FQ.R:=.le (.mul (6) (.k 128)) (.v 14)
private noncomputable def fg73r173:FQ.R:=.le (.mul (6) (.k 128)) (.v 12)
private noncomputable def fg73r174:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def fg73r175:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r176:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fg73r177:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fg73r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def fg73r179:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fg73r180:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fg73r181:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def fg73r182:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def fg73r183:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def fg73r184:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fg73r185:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fg73r186:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fg73r187:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fg73r188:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fg73r189:FQ.R:=.le (.mul (5) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r190:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r191:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fg73r192:FQ.R:=.le (.v 15) (.k 128)
private noncomputable def fg73r193:FQ.R:=.le (.mul (-5) (.k 128)) (.v 13)
private noncomputable def fg73r194:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 12)
private noncomputable def fg73r195:FQ.R:=.le (.mul (4) (.v 11)) (.v 12)
private noncomputable def fg73r196:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def fg73r197:FQ.R:=.le (.v 15) (.mul (2) (.k 128))
private noncomputable def fg73r198:FQ.R:=.le (.v 15) (.mul (3) (.k 128))
private noncomputable def fg73r199:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 31))
private noncomputable def fg73r200:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fg73r201:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fg73r202:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fg73r203:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fg73r204:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def fg73r205:FQ.R:=.le (.mul (-9) (.k 128)) (.v 13)
private noncomputable def fg73r206:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fg73r207:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fg73r208:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fg73r209:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fg73r210:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def fg73r211:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fg73r212:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fg73r213:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fg73r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def fg73r215:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fg73r216:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fg73r217:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fg73r218:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def fg73r219:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fg73r220:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def fg73r221:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def fg73r222:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fg73r223:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def fg73r224:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def fg73r225:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def fg73r226:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def fg73r227:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def fg73r228:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fg73r229:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fg73r230:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fg73r231:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def fg73r232:FQ.R:=.le (.add (.k 1013) (.k 1)) (.v 9)
private noncomputable def fg73r233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fg73r234:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fg73r235:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fg73r236:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fg73r237:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def fg73r238:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def fg73r239:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def fg73r240:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def fg73r241:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def fg73r242:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fg73r243:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fg73r244:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def fg73r245:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def fg73r246:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def fg73r247:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fg73r248:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def fg73r249:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 16))) (.v 13)
private noncomputable def fg73r250:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def fg73r251:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def fg73r252:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def fg73r253:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 17))) (.v 13)
private noncomputable def fg73r254:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fg73r255:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fg73r256:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fg73r257:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def fg73r258:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r259:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def fg73r260:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 15))) (.v 13)
private noncomputable def fg73r261:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def fg73r262:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul (3) (.v 18))) (.v 13)
private noncomputable def fg73r263:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r264:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fg73r265:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul (2) (.v 18))) (.v 14)
private noncomputable def fg73r266:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fg73r267:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
@[reducible] private noncomputable def fg73c0:List FQ.C:=[⟨[fg73r0,fg73r1],[1,1]⟩,⟨[fg73r2,fg73r3],[1,1]⟩,⟨[fg73r4,fg73r3],[1,1]⟩,⟨[fg73r2,fg73r5],[1,1]⟩]
private theorem fg73k0:WidePrice73.allOkay73 1 fg73c0=true:=by decide +kernel
@[reducible] private noncomputable def fg73c1:List FQ.C:=[⟨[fg73r6,fg73r7],[1,1]⟩,⟨[fg73r8,fg73r9],[1,1]⟩,⟨[fg73r10,fg73r11],[1,-1]⟩,⟨[fg73r10,fg73r12],[1,1]⟩,⟨[fg73r13,fg73r10],[-1,1]⟩,⟨[fg73r13,fg73r11],[1,-1]⟩,⟨[fg73r13,fg73r12],[1,1]⟩,⟨[fg73r10,fg73r14],[1,1]⟩,⟨[fg73r15,fg73r14],[1,1]⟩,⟨[fg73r10,fg73r16],[1,1]⟩,⟨[fg73r15,fg73r16],[1,1]⟩,⟨[fg73r11,fg73r16],[1,1]⟩,⟨[fg73r10,fg73r17],[1,1]⟩,⟨[fg73r15,fg73r17],[1,1]⟩,⟨[fg73r11,fg73r17],[1,1]⟩]
private theorem fg73k1:WidePrice73.allOkay73 3 fg73c1=true:=by decide +kernel
@[reducible] private noncomputable def fg73c2:List FQ.C:=[⟨[fg73r5,fg73r18,fg73r19,fg73r20,fg73r21,fg73r22],[1,1,1,2,-3,1]⟩,⟨[fg73r23,fg73r24,fg73r25,fg73r26,fg73r27,fg73r28,fg73r29],[8,2,3,19,3,6,12]⟩,⟨[fg73r30,fg73r31,fg73r28,fg73r26,fg73r32,fg73r21],[1,1,1,2,-3,1]⟩]
private theorem fg73k2:WidePrice73.allOkay73 6 fg73c2=true:=by decide +kernel
@[reducible] private noncomputable def fg73c3:List FQ.C:=[⟨[fg73r33,fg73r34,fg73r35,fg73r36,fg73r37,fg73r38,fg73r39,fg73r40,fg73r41],[4,1,1,1,2,51,43,2,-1]⟩,⟨[fg73r42,fg73r43,fg73r37,fg73r44,fg73r45,fg73r28,fg73r5,fg73r46,fg73r47],[2,4,1,1,1,2,51,43,-1]⟩,⟨[fg73r42,fg73r43,fg73r37,fg73r44,fg73r45,fg73r28,fg73r5,fg73r46,fg73r48],[2,4,1,1,1,2,51,43,1]⟩,⟨[fg73r49,fg73r50,fg73r51,fg73r52,fg73r37,fg73r53,fg73r34,fg73r54,fg73r55],[5,-1,2,6,14,2,1,1,2]⟩,⟨[fg73r5,fg73r56,fg73r57,fg73r58,fg73r37,fg73r59,fg73r60,fg73r61,fg73r62],[14,1,6,1,2,5,2,-1,2]⟩,⟨[fg73r63,fg73r64,fg73r52,fg73r37,fg73r34,fg73r65,fg73r38,fg73r55,fg73r66],[20,-4,24,56,4,8,8,8,-1]⟩]
private theorem fg73k3:WidePrice73.allOkay73 8 fg73c3=true:=by decide +kernel
@[reducible] private noncomputable def fg73c4:List FQ.C:=[⟨[fg73r1,fg73r64,fg73r67,fg73r68,fg73r34,fg73r37,fg73r69,fg73r55,fg73r70,fg73r71],[8,-6,2,8,4,4,8,12,10,1]⟩,⟨[fg73r72,fg73r73,fg73r74,fg73r75,fg73r76,fg73r37,fg73r77,fg73r78,fg73r56,fg73r79],[2,-2,2,4,2,2,2,4,8,1]⟩,⟨[fg73r80,fg73r81,fg73r82,fg73r83,fg73r84,fg73r68,fg73r85,fg73r20,fg73r86,fg73r87],[1,25,42,15,2,42,50,20,5,10]⟩]
private theorem fg73k4:WidePrice73.allOkay73 9 fg73c4=true:=by decide +kernel
@[reducible] private noncomputable def fg73c5:List FQ.C:=[⟨[fg73r88,fg73r89,fg73r90,fg73r91,fg73r92,fg73r68,fg73r93,fg73r5,fg73r94,fg73r95,fg73r28,fg73r96,fg73r97,fg73r98],[1,-8121678212,8883835904,13194248192,8883835904,27449541882,2764380800,24151131008,565477248,7321790400,6023748992,1086136200,44544581,1134508752]⟩,⟨[fg73r88,fg73r89,fg73r90,fg73r91,fg73r92,fg73r68,fg73r93,fg73r5,fg73r94,fg73r95,fg73r28,fg73r96,fg73r97,fg73r99],[1,-8121678212,8883835904,13194248192,8883835904,27449541882,2764380800,24151131008,565477248,7321790400,6023748992,1086136200,44544581,1134508752]⟩,⟨[fg73r88,fg73r100,fg73r101,fg73r92,fg73r68,fg73r93,fg73r91,fg73r28,fg73r69,fg73r102,fg73r103,fg73r104,fg73r105,fg73r99,fg73r106],[1,16374738432,16374738432,6458126848,27449541882,2764380800,8129054720,7416682368,1517382272,2797972416,188492416,1086136200,44544581,1134508752,-3915343713]⟩,⟨[fg73r88,fg73r107,fg73r101,fg73r108,fg73r68,fg73r93,fg73r5,fg73r109,fg73r94,fg73r110,fg73r102,fg73r104,fg73r111,fg73r112,fg73r113],[1,12969815168,17992104832,17767671808,27449541882,2764380800,24375564032,10070157184,565477248,3124091008,7321790400,1086136200,44544581,1134508752,5576426704]⟩,⟨[fg73r88,fg73r101,fg73r108,fg73r68,fg73r93,fg73r5,fg73r109,fg73r94,fg73r110,fg73r102,fg73r107,fg73r104,fg73r111,fg73r99,fg73r113],[1,17992104832,17767671808,27449541882,2764380800,24375564032,10070157184,565477248,3124091008,7321790400,12969815168,1086136200,44544581,1134508752,5576426704]⟩,⟨[fg73r88,fg73r107,fg73r101,fg73r108,fg73r68,fg73r93,fg73r5,fg73r109,fg73r94,fg73r110,fg73r102,fg73r104,fg73r111,fg73r114,fg73r115],[1,12969815168,17992104832,17767671808,27449541882,2764380800,24375564032,10070157184,565477248,3124091008,7321790400,1086136200,44544581,1134508752,4441917952]⟩]
private theorem fg73k5:WidePrice73.allOkay73 14 fg73c5=true:=by decide +kernel
@[reducible] private noncomputable def fg73c6:List FQ.C:=[⟨[fg73r88,fg73r116,fg73r100,fg73r28,fg73r117,fg73r51,fg73r68,fg73r93,fg73r91,fg73r118,fg73r119,fg73r92,fg73r104,fg73r105,fg73r120,fg73r106],[3,1220298400,39600879072,79457256480,6577625344,19597749024,82348625646,8293142400,65758118944,21238244768,476133344,20550015712,3258408600,133633743,3403526256,-19246509347]⟩,⟨[fg73r88,fg73r116,fg73r100,fg73r101,fg73r117,fg73r51,fg73r68,fg73r93,fg73r91,fg73r28,fg73r121,fg73r104,fg73r105,fg73r120,fg73r92,fg73r106],[9,3660895200,194896838464,75141934560,25446476160,47366046816,247045876938,24879427200,121180155584,97610567200,476133344,9775225800,400901229,10210578768,61650047136,-59644061417]⟩,⟨[fg73r88,fg73r121,fg73r122,fg73r101,fg73r92,fg73r123,fg73r68,fg73r93,fg73r124,fg73r95,fg73r90,fg73r104,fg73r105,fg73r120,fg73r5,fg73r106],[1,188492416,21676406912,17906558592,10112930304,2458188800,27449541882,2764380800,24503793152,7321790400,1999969024,1086136200,44544581,1134508752,16045736192,-10041292001]⟩,⟨[fg73r88,fg73r125,fg73r91,fg73r28,fg73r51,fg73r68,fg73r93,fg73r100,fg73r5,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r122,fg73r106],[1,282738624,29548226880,15309262080,6458126848,27449541882,2764380800,610338752,3793950080,1562045504,8883835904,1086136200,44544581,1134508752,2827386240,-4857805793]⟩,⟨[fg73r88,fg73r122,fg73r126,fg73r51,fg73r37,fg73r68,fg73r93,fg73r5,fg73r127,fg73r91,fg73r28,fg73r102,fg73r104,fg73r105,fg73r120,fg73r106],[1,2827386240,1562045504,6458126848,13333576832,27449541882,2764380800,3793950080,282738624,30158565632,16529939584,8883835904,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r122,fg73r128,fg73r51,fg73r91,fg73r5,fg73r68,fg73r93,fg73r126,fg73r90,fg73r92,fg73r102,fg73r104,fg73r105,fg73r120,fg73r106],[1,2827386240,282738624,8482158720,18849020672,3793950080,27449541882,2764380800,1344856576,3413551680,217188928,8666646976,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r129,fg73r130,fg73r131,fg73r5,fg73r68,fg73r93,fg73r92,fg73r91,fg73r28,fg73r102,fg73r104,fg73r105,fg73r120,fg73r51,fg73r106],[125,14895622336,20446705664,166532499840,605623706880,3431192735250,345547600000,195255688000,2578170917120,780300810240,915223800000,135767025000,5568072625,141813594000,1283704175040,-607225724125]⟩,⟨[fg73r88,fg73r132,fg73r91,fg73r126,fg73r90,fg73r5,fg73r68,fg73r93,fg73r122,fg73r92,fg73r102,fg73r104,fg73r105,fg73r120,fg73r51,fg73r106],[1,47123104,18849020672,1344856576,2471089600,3793950080,27449541882,2764380800,1884924160,217188928,8666646976,1086136200,44544581,1134508752,9424620800,-4857805793]⟩,⟨[fg73r88,fg73r133,fg73r91,fg73r5,fg73r122,fg73r37,fg73r68,fg73r93,fg73r28,fg73r92,fg73r102,fg73r104,fg73r105,fg73r120,fg73r51,fg73r106],[1,23561552,20733944832,3793950080,942462080,758691136,27449541882,2764380800,6459561472,1562045504,7321790400,1086136200,44544581,1134508752,10550853824,-4857805793]⟩,⟨[fg73r88,fg73r134,fg73r91,fg73r126,fg73r28,fg73r5,fg73r68,fg73r93,fg73r51,fg73r127,fg73r102,fg73r104,fg73r105,fg73r120,fg73r37,fg73r106],[1,2827386240,30158565632,1562045504,16529939584,6621336320,27449541882,2764380800,6458126848,282738624,8883835904,1086136200,44544581,1134508752,13333576832,-4857805793]⟩,⟨[fg73r88,fg73r134,fg73r128,fg73r5,fg73r28,fg73r51,fg73r68,fg73r93,fg73r95,fg73r92,fg73r102,fg73r104,fg73r105,fg73r120,fg73r91,fg73r106],[1,2827386240,282738624,6621336320,6827103360,8482158720,27449541882,2764380800,2068695104,3630740608,5253095296,1086136200,44544581,1134508752,18849020672,-4857805793]⟩,⟨[fg73r88,fg73r129,fg73r130,fg73r5,fg73r51,fg73r68,fg73r93,fg73r92,fg73r131,fg73r28,fg73r102,fg73r104,fg73r105,fg73r120,fg73r91,fg73r106],[125,14895622336,20446705664,605623706880,1283704175040,3431192735250,345547600000,195255688000,166532499840,780300810240,915223800000,135767025000,5568072625,141813594000,2578170917120,-607225724125]⟩,⟨[fg73r88,fg73r132,fg73r5,fg73r95,fg73r28,fg73r68,fg73r93,fg73r134,fg73r37,fg73r92,fg73r51,fg73r104,fg73r105,fg73r120,fg73r91,fg73r106],[1,47123104,5678874240,7321790400,17333293952,27449541882,2764380800,1884924160,6195557376,8883835904,3229063424,1086136200,44544581,1134508752,18849020672,-4857805793]⟩,⟨[fg73r88,fg73r133,fg73r134,fg73r5,fg73r28,fg73r51,fg73r68,fg73r93,fg73r90,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r91,fg73r106],[1,23561552,942462080,4736412160,3335470464,11309544960,27449541882,2764380800,803354368,1562045504,8883835904,1086136200,44544581,1134508752,20733944832,-4857805793]⟩,⟨[fg73r88,fg73r135,fg73r126,fg73r5,fg73r90,fg73r136,fg73r68,fg73r93,fg73r91,fg73r28,fg73r102,fg73r104,fg73r105,fg73r120,fg73r106],[1,282738624,1562045504,3793950080,7871819968,4241079360,27449541882,2764380800,21676406912,5220394624,8883835904,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r122,fg73r5,fg73r51,fg73r126,fg73r68,fg73r93,fg73r127,fg73r91,fg73r28,fg73r102,fg73r104,fg73r105,fg73r120,fg73r37,fg73r106],[1,2827386240,3793950080,6458126848,1562045504,27449541882,2764380800,282738624,30158565632,16529939584,8883835904,1086136200,44544581,1134508752,13333576832,-4857805793]⟩,⟨[fg73r88,fg73r122,fg73r128,fg73r91,fg73r5,fg73r37,fg73r68,fg73r93,fg73r51,fg73r92,fg73r95,fg73r28,fg73r104,fg73r105,fg73r120,fg73r106],[1,2827386240,282738624,18849020672,3793950080,5253095296,27449541882,2764380800,3229063424,8883835904,7321790400,17333293952,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r137,fg73r130,fg73r28,fg73r100,fg73r51,fg73r68,fg73r93,fg73r91,fg73r5,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r106],[11,848215872,2261908992,27032570880,6713726272,133241892608,301944960702,30408188800,223244591040,50215609600,17182500544,97722194944,11947498200,489990391,12479596272,-53435863723]⟩,⟨[fg73r88,fg73r132,fg73r90,fg73r5,fg73r51,fg73r68,fg73r93,fg73r91,fg73r122,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r92,fg73r106],[1,47123104,2471089600,3793950080,9424620800,27449541882,2764380800,18849020672,1884924160,1344856576,8666646976,1086136200,44544581,1134508752,217188928,-4857805793]⟩,⟨[fg73r88,fg73r133,fg73r90,fg73r5,fg73r51,fg73r68,fg73r93,fg73r91,fg73r122,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r28,fg73r106],[1,23561552,803354368,3793950080,11309544960,27449541882,2764380800,20733944832,942462080,1562045504,8883835904,1086136200,44544581,1134508752,3335470464,-4857805793]⟩,⟨[fg73r88,fg73r122,fg73r128,fg73r51,fg73r37,fg73r68,fg73r93,fg73r92,fg73r91,fg73r5,fg73r95,fg73r28,fg73r104,fg73r105,fg73r120,fg73r106],[1,2827386240,282738624,3229063424,5253095296,27449541882,2764380800,8883835904,18849020672,3793950080,7321790400,17333293952,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r138,fg73r130,fg73r28,fg73r100,fg73r51,fg73r68,fg73r93,fg73r91,fg73r5,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r106],[5,424107936,989585184,15757506240,5172233440,60564496640,137247709410,13821904000,103209801120,18969750400,7810227520,44419179520,5430681000,222722905,5672543760,-24289028965]⟩,⟨[fg73r88,fg73r132,fg73r5,fg73r92,fg73r90,fg73r51,fg73r68,fg73r93,fg73r91,fg73r122,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r106],[1,47123104,3793950080,217188928,2471089600,9424620800,27449541882,2764380800,18849020672,1884924160,1344856576,8666646976,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r133,fg73r5,fg73r90,fg73r51,fg73r68,fg73r93,fg73r91,fg73r122,fg73r126,fg73r102,fg73r104,fg73r105,fg73r120,fg73r28,fg73r106],[1,23561552,3793950080,803354368,11309544960,27449541882,2764380800,20733944832,942462080,1562045504,8883835904,1086136200,44544581,1134508752,3335470464,-4857805793]⟩,⟨[fg73r88,fg73r116,fg73r100,fg73r51,fg73r139,fg73r92,fg73r68,fg73r93,fg73r91,fg73r140,fg73r28,fg73r141,fg73r104,fg73r142,fg73r143,fg73r144],[7,2529940704,145505362880,32499295808,120674432,12586917696,192146793174,19350665600,184354818624,1428400032,146748241920,19791703680,7602953400,311812067,7941561264,-53796344231]⟩,⟨[fg73r88,fg73r116,fg73r100,fg73r139,fg73r141,fg73r68,fg73r93,fg73r140,fg73r91,fg73r92,fg73r51,fg73r104,fg73r142,fg73r143,fg73r28,fg73r144],[7,2529940704,145505362880,120674432,19791703680,192146793174,19350665600,1428400032,184354818624,12586917696,32499295808,7602953400,311812067,7941561264,146748241920,-53796344231]⟩,⟨[fg73r88,fg73r121,fg73r122,fg73r101,fg73r92,fg73r123,fg73r68,fg73r93,fg73r124,fg73r95,fg73r90,fg73r104,fg73r142,fg73r143,fg73r5,fg73r144],[1,188492416,21676406912,17906558592,10112930304,2458188800,27449541882,2764380800,24503793152,7321790400,1999969024,1086136200,44544581,1134508752,16045736192,-10041292001]⟩,⟨[fg73r88,fg73r125,fg73r91,fg73r28,fg73r51,fg73r68,fg73r93,fg73r100,fg73r5,fg73r126,fg73r102,fg73r104,fg73r142,fg73r143,fg73r122,fg73r144],[1,282738624,29548226880,15309262080,6458126848,27449541882,2764380800,610338752,3793950080,1562045504,8883835904,1086136200,44544581,1134508752,2827386240,-4857805793]⟩,⟨[fg73r88,fg73r129,fg73r92,fg73r101,fg73r91,fg73r68,fg73r93,fg73r5,fg73r123,fg73r95,fg73r90,fg73r104,fg73r142,fg73r143,fg73r122,fg73r144],[1,282738624,9406194208,4241079360,7539475712,27449541882,2764380800,13689801920,1044716608,7321790400,8361477600,1086136200,44544581,1134508752,8482158720,-4857805793]⟩,⟨[fg73r88,fg73r135,fg73r126,fg73r5,fg73r90,fg73r136,fg73r68,fg73r93,fg73r91,fg73r28,fg73r102,fg73r104,fg73r142,fg73r143,fg73r144],[1,282738624,1562045504,3793950080,7871819968,4241079360,27449541882,2764380800,21676406912,5220394624,8883835904,1086136200,44544581,1134508752,-4857805793]⟩,⟨[fg73r88,fg73r137,fg73r121,fg73r101,fg73r5,fg73r68,fg73r93,fg73r92,fg73r123,fg73r95,fg73r90,fg73r104,fg73r142,fg73r143,fg73r122,fg73r144],[75,18377844864,1885034624,1312362152960,1724135818880,2058715641150,207328560000,773784643520,214993901440,549134280000,134682806080,81460215000,3340843575,85088156400,1441952069760,-354910261355]⟩,⟨[fg73r88,fg73r138,fg73r91,fg73r101,fg73r5,fg73r68,fg73r93,fg73r92,fg73r123,fg73r95,fg73r90,fg73r104,fg73r142,fg73r143,fg73r122,fg73r144],[1,282738624,1884703232,15550624320,19344574400,27449541882,2764380800,9406194208,1044716608,7321790400,2706705120,1086136200,44544581,1134508752,19791703680,-4857805793]⟩]
private theorem fg73k6:WidePrice73.allOkay73 15 fg73c6=true:=by decide +kernel
@[reducible] private noncomputable def fg73c7:List FQ.C:=[⟨[fg73r88,fg73r116,fg73r100,fg73r51,fg73r139,fg73r92,fg73r68,fg73r93,fg73r91,fg73r140,fg73r28,fg73r141,fg73r104,fg73r145,fg73r143,fg73r146],[7,2529940704,145505362880,32499295808,120674432,12586917696,192146793174,19350665600,184354818624,1428400032,146748241920,19791703680,7602953400,311812067,7941561264,53796344231]⟩,⟨[fg73r88,fg73r116,fg73r100,fg73r92,fg73r139,fg73r28,fg73r68,fg73r93,fg73r140,fg73r91,fg73r51,fg73r141,fg73r104,fg73r145,fg73r143,fg73r146],[7,2529940704,145505362880,12586917696,120674432,146748241920,192146793174,19350665600,1428400032,184354818624,32499295808,19791703680,7602953400,311812067,7941561264,53796344231]⟩,⟨[fg73r88,fg73r121,fg73r122,fg73r101,fg73r92,fg73r123,fg73r68,fg73r93,fg73r124,fg73r95,fg73r90,fg73r104,fg73r145,fg73r143,fg73r5,fg73r146],[1,188492416,21676406912,17906558592,10112930304,2458188800,27449541882,2764380800,24503793152,7321790400,1999969024,1086136200,44544581,1134508752,16045736192,10041292001]⟩,⟨[fg73r88,fg73r125,fg73r91,fg73r28,fg73r51,fg73r68,fg73r93,fg73r100,fg73r5,fg73r126,fg73r102,fg73r104,fg73r145,fg73r143,fg73r122,fg73r146],[1,282738624,29548226880,15309262080,6458126848,27449541882,2764380800,610338752,3793950080,1562045504,8883835904,1086136200,44544581,1134508752,2827386240,4857805793]⟩,⟨[fg73r88,fg73r129,fg73r92,fg73r101,fg73r91,fg73r68,fg73r93,fg73r5,fg73r123,fg73r95,fg73r90,fg73r104,fg73r145,fg73r143,fg73r122,fg73r146],[1,282738624,9406194208,4241079360,7539475712,27449541882,2764380800,13689801920,1044716608,7321790400,8361477600,1086136200,44544581,1134508752,8482158720,4857805793]⟩,⟨[fg73r88,fg73r135,fg73r126,fg73r5,fg73r90,fg73r136,fg73r68,fg73r93,fg73r91,fg73r28,fg73r102,fg73r104,fg73r145,fg73r143,fg73r146],[1,282738624,1562045504,3793950080,7871819968,4241079360,27449541882,2764380800,21676406912,5220394624,8883835904,1086136200,44544581,1134508752,4857805793]⟩,⟨[fg73r88,fg73r137,fg73r121,fg73r101,fg73r5,fg73r68,fg73r93,fg73r92,fg73r123,fg73r95,fg73r90,fg73r104,fg73r145,fg73r143,fg73r122,fg73r146],[75,18377844864,1885034624,1312362152960,1724135818880,2058715641150,207328560000,773784643520,214993901440,549134280000,134682806080,81460215000,3340843575,85088156400,1441952069760,354910261355]⟩,⟨[fg73r88,fg73r138,fg73r91,fg73r101,fg73r5,fg73r68,fg73r93,fg73r92,fg73r123,fg73r95,fg73r90,fg73r104,fg73r145,fg73r143,fg73r122,fg73r146],[1,282738624,1884703232,15550624320,19344574400,27449541882,2764380800,9406194208,1044716608,7321790400,2706705120,1086136200,44544581,1134508752,19791703680,4857805793]⟩,⟨[fg73r147,fg73r148,fg73r149,fg73r150,fg73r5,fg73r118,fg73r68,fg73r56,fg73r151,fg73r94,fg73r152,fg73r102,fg73r153,fg73r154,fg73r155,fg73r156],[3,13194248192,3298562048,21511497600,66497263616,30736494208,82348625646,4901105792,66497263616,1696431744,9372273024,21965371200,3258408600,133633743,3403526256,91820214409]⟩,⟨[fg73r147,fg73r148,fg73r157,fg73r150,fg73r5,fg73r118,fg73r68,fg73r56,fg73r151,fg73r94,fg73r152,fg73r102,fg73r153,fg73r154,fg73r158,fg73r156],[3,13194248192,104964208,21511497600,66497263616,30736494208,82348625646,4901105792,66497263616,1696431744,9372273024,21965371200,3258408600,133633743,3403526256,91820214409]⟩,⟨[fg73r147,fg73r148,fg73r157,fg73r150,fg73r151,fg73r5,fg73r118,fg73r68,fg73r56,fg73r94,fg73r152,fg73r102,fg73r153,fg73r154,fg73r158,fg73r156],[3,13194248192,104964208,21511497600,66497263616,66497263616,30736494208,82348625646,4901105792,1696431744,9372273024,21965371200,3258408600,133633743,3403526256,91820214409]⟩,⟨[fg73r147,fg73r148,fg73r159,fg73r150,fg73r5,fg73r118,fg73r68,fg73r56,fg73r151,fg73r94,fg73r152,fg73r102,fg73r153,fg73r154,fg73r155,fg73r156],[3,13194248192,6597124096,21511497600,66497263616,30736494208,82348625646,4901105792,59900139520,1696431744,9372273024,21965371200,3258408600,133633743,3403526256,91820214409]⟩,⟨[fg73r147,fg73r148,fg73r157,fg73r150,fg73r5,fg73r118,fg73r68,fg73r56,fg73r159,fg73r94,fg73r152,fg73r102,fg73r153,fg73r154,fg73r158,fg73r156],[3,13194248192,33353596016,21511497600,66497263616,30736494208,82348625646,4901105792,66497263616,1696431744,9372273024,21965371200,3258408600,133633743,3403526256,91820214409]⟩,⟨[fg73r147,fg73r148,fg73r106,fg73r118,fg73r5,fg73r68,fg73r56,fg73r150,fg73r151,fg73r94,fg73r152,fg73r102,fg73r153,fg73r160,fg73r158,fg73r156],[3,13194248192,505865437,30736494208,66497263616,82348625646,4901105792,21511497600,66497263616,1696431744,9372273024,21965371200,3258408600,133633743,3403526256,91820214409]⟩,⟨[fg73r147,fg73r94,fg73r148,fg73r151,fg73r150,fg73r5,fg73r68,fg73r56,fg73r156,fg73r118,fg73r152,fg73r102,fg73r97,fg73r161,fg73r158,fg73r144],[3,1696431744,13194248192,66497263616,21511497600,66497263616,82348625646,4901105792,91820214409,30736494208,9372273024,21965371200,3258408600,133633743,3403526256,104964208]⟩,⟨[fg73r147,fg73r94,fg73r148,fg73r151,fg73r150,fg73r5,fg73r68,fg73r56,fg73r156,fg73r118,fg73r152,fg73r102,fg73r153,fg73r161,fg73r158,fg73r162],[3,1696431744,13194248192,66497263616,21511497600,66497263616,82348625646,4901105792,91820214409,30736494208,9372273024,21965371200,3258408600,133633743,3403526256,104964208]⟩,⟨[fg73r147,fg73r163,fg73r164,fg73r148,fg73r68,fg73r56,fg73r165,fg73r94,fg73r69,fg73r102,fg73r166,fg73r150,fg73r167,fg73r168,fg73r28,fg73r169],[1,-27451395524,50291637312,32523965504,13724770941,29759584704,84377648320,565477248,3124091008,7321790400,13724770941,57462136512,1086136200,1134508752,149425579328,44544581]⟩,⟨[fg73r147,fg73r148,fg73r163,fg73r152,fg73r68,fg73r56,fg73r5,fg73r150,fg73r94,fg73r170,fg73r102,fg73r166,fg73r167,fg73r168,fg73r164,fg73r169],[3,13194248192,2023461748,9372273024,41174312823,4901105792,168755296640,88008761216,1696431744,-35760769408,21965371200,41174312823,3258408600,3403526256,66497263616,133633743]⟩,⟨[fg73r147,fg73r163,fg73r171,fg73r37,fg73r5,fg73r68,fg73r93,fg73r150,fg73r94,fg73r139,fg73r102,fg73r166,fg73r172,fg73r173,fg73r174,fg73r169],[3,2023461748,6597124096,17542246016,71736508096,41174312823,8293142400,3969251584,1696431744,4686136512,21965371200,41174312823,3403526256,3258408600,55214003008,133633743]⟩,⟨[fg73r147,fg73r37,fg73r175,fg73r56,fg73r25,fg73r68,fg73r176,fg73r5,fg73r94,fg73r166,fg73r148,fg73r153,fg73r143,fg73r177,fg73r150,fg73r178],[3,26388496384,66497263616,4901105792,53303015424,41174312823,21965371200,142366800256,1696431744,41174312823,13194248192,3258408600,133633743,3403526256,61620264832,505865437]⟩,⟨[fg73r147,fg73r150,fg73r94,fg73r28,fg73r179,fg73r68,fg73r56,fg73r166,fg73r180,fg73r148,fg73r25,fg73r102,fg73r153,fg73r99,fg73r168,fg73r181],[1,7170499200,565477248,32078425600,34086011008,13724770941,12995705600,13724770941,33527758208,15760086400,3124091008,7321790400,1086136200,44544581,1134508752,-2671879105]⟩]
private theorem fg73k7:WidePrice73.allOkay73 15 fg73c7=true:=by decide +kernel
@[reducible] private noncomputable def fg73c8:List FQ.C:=[⟨[fg73r147,fg73r182,fg73r148,fg73r151,fg73r5,fg73r183,fg73r68,fg73r56,fg73r150,fg73r118,fg73r94,fg73r95,fg73r102,fg73r153,fg73r154,fg73r155,fg73r156],[5,13194248192,26388496384,88838359040,104458814080,13194248192,137247709410,12566592384,35852496000,36061366272,2827386240,11981144768,24627807232,5430681000,222722905,5672543760,135441359759]⟩,⟨[fg73r147,fg73r157,fg73r184,fg73r37,fg73r148,fg73r28,fg73r68,fg73r56,fg73r5,fg73r183,fg73r94,fg73r95,fg73r123,fg73r153,fg73r154,fg73r155,fg73r156],[5,5585273856,66497263616,35852496000,44156168192,52459840384,137247709410,30334264192,68080295424,66497263616,2827386240,36608952000,110653431808,5430681000,222722905,5672543760,64370672527]⟩,⟨[fg73r147,fg73r148,fg73r157,fg73r28,fg73r37,fg73r5,fg73r68,fg73r56,fg73r183,fg73r184,fg73r94,fg73r95,fg73r123,fg73r153,fg73r154,fg73r158,fg73r156],[5,44156168192,11257817616,52459840384,35852496000,68080295424,137247709410,30334264192,66497263616,66497263616,2827386240,36608952000,110653431808,5430681000,222722905,5672543760,64370672527]⟩,⟨[fg73r147,fg73r148,fg73r106,fg73r28,fg73r37,fg73r5,fg73r68,fg73r56,fg73r183,fg73r184,fg73r94,fg73r95,fg73r123,fg73r153,fg73r160,fg73r158,fg73r156],[5,44156168192,11925986331,52459840384,35852496000,68080295424,137247709410,30334264192,66497263616,66497263616,2827386240,36608952000,110653431808,5430681000,222722905,5672543760,64370672527]⟩,⟨[fg73r147,fg73r94,fg73r148,fg73r184,fg73r183,fg73r28,fg73r5,fg73r68,fg73r56,fg73r37,fg73r156,fg73r95,fg73r123,fg73r97,fg73r161,fg73r158,fg73r144],[5,2827386240,44156168192,66497263616,66497263616,52459840384,68080295424,137247709410,30334264192,35852496000,64370672527,36608952000,110653431808,5430681000,222722905,5672543760,11257817616]⟩,⟨[fg73r147,fg73r185,fg73r107,fg73r183,fg73r150,fg73r5,fg73r68,fg73r93,fg73r186,fg73r166,fg73r187,fg73r102,fg73r153,fg73r161,fg73r158,fg73r152,fg73r146],[1,565477248,12897543424,565477248,36139282688,55954867200,13724770941,2764380800,15505762816,13724770941,19979975168,7321790400,1086136200,44544581,1134508752,1427659264,3295007792]⟩,⟨[fg73r147,fg73r187,fg73r185,fg73r150,fg73r183,fg73r5,fg73r68,fg73r93,fg73r151,fg73r156,fg73r118,fg73r152,fg73r102,fg73r153,fg73r188,fg73r158,fg73r189],[1,19979975168,565477248,7735976448,565477248,40449104384,27449541882,2764380800,15505762816,17286754691,28403306240,1427659264,7321790400,1086136200,44544581,1134508752,3161374049]⟩,⟨[fg73r147,fg73r185,fg73r187,fg73r183,fg73r150,fg73r186,fg73r68,fg73r93,fg73r107,fg73r166,fg73r5,fg73r152,fg73r102,fg73r153,fg73r188,fg73r158,fg73r189],[1,565477248,19979975168,565477248,36139282688,15505762816,13724770941,2764380800,12897543424,13724770941,55954867200,1427659264,7321790400,1086136200,44544581,1134508752,3161374049]⟩,⟨[fg73r147,fg73r187,fg73r185,fg73r150,fg73r183,fg73r5,fg73r68,fg73r93,fg73r151,fg73r156,fg73r118,fg73r152,fg73r102,fg73r153,fg73r160,fg73r158,fg73r190],[1,19979975168,565477248,7735976448,565477248,40449104384,27449541882,2764380800,15505762816,17286754691,28403306240,1427659264,7321790400,1086136200,44544581,1134508752,3161374049]⟩,⟨[fg73r147,fg73r190,fg73r185,fg73r150,fg73r152,fg73r107,fg73r186,fg73r68,fg73r93,fg73r183,fg73r166,fg73r187,fg73r5,fg73r102,fg73r153,fg73r160,fg73r158],[1,3161374049,565477248,36139282688,1427659264,12897543424,15505762816,13724770941,2764380800,565477248,13724770941,19979975168,55954867200,7321790400,1086136200,44544581,1134508752]⟩,⟨[fg73r147,fg73r148,fg73r163,fg73r118,fg73r5,fg73r191,fg73r68,fg73r56,fg73r150,fg73r94,fg73r152,fg73r102,fg73r192,fg73r193,fg73r177,fg73r194,fg73r156],[3,13194248192,2023461748,30736494208,66497263616,33248631808,82348625646,4901105792,21511497600,1696431744,9372273024,21965371200,29990223208,133633743,3403526256,3258408600,91820214409]⟩,⟨[fg73r147,fg73r148,fg73r195,fg73r118,fg73r5,fg73r163,fg73r68,fg73r56,fg73r94,fg73r152,fg73r102,fg73r150,fg73r193,fg73r177,fg73r192,fg73r191,fg73r156],[3,13194248192,3258408600,30736494208,66497263616,2023461748,82348625646,4901105792,1696431744,9372273024,21965371200,21511497600,133633743,3403526256,33248631808,33248631808,104853848809]⟩,⟨[fg73r147,fg73r148,fg73r163,fg73r118,fg73r5,fg73r68,fg73r56,fg73r150,fg73r94,fg73r152,fg73r102,fg73r196,fg73r197,fg73r156,fg73r168,fg73r191,fg73r167],[3,13194248192,2023461748,30736494208,66497263616,82348625646,4901105792,21511497600,1696431744,9372273024,21965371200,133633743,33248631808,91820214409,3403526256,33248631808,3258408600]⟩,⟨[fg73r147,fg73r148,fg73r118,fg73r5,fg73r163,fg73r68,fg73r56,fg73r150,fg73r94,fg73r152,fg73r102,fg73r196,fg73r197,fg73r156,fg73r168,fg73r195,fg73r191],[3,13194248192,30736494208,66497263616,2023461748,82348625646,4901105792,21511497600,1696431744,9372273024,21965371200,133633743,33248631808,104853848809,3403526256,3258408600,33248631808]⟩,⟨[fg73r147,fg73r148,fg73r163,fg73r107,fg73r194,fg73r198,fg73r68,fg73r56,fg73r199,fg73r94,fg73r102,fg73r156,fg73r191,fg73r168,fg73r118,fg73r69,fg73r169],[3,13194248192,2023461748,54358039040,3258408600,67924991528,82348625646,4901105792,75869536640,1696431744,21965371200,243559287689,71183400128,3403526256,61620264832,9372273024,133633743]⟩,⟨[fg73r147,fg73r200,fg73r163,fg73r37,fg73r201,fg73r198,fg73r68,fg73r93,fg73r5,fg73r94,fg73r126,fg73r102,fg73r156,fg73r191,fg73r168,fg73r194,fg73r169],[1,13194248192,5072569980,7170499200,38132419200,7797699704,27449541882,2764380800,19577707392,565477248,1562045504,8883835904,21810572675,8883835904,1134508752,1086136200,44544581]⟩,⟨[fg73r147,fg73r148,fg73r118,fg73r5,fg73r198,fg73r68,fg73r56,fg73r150,fg73r94,fg73r152,fg73r102,fg73r156,fg73r163,fg73r168,fg73r195,fg73r191,fg73r169],[3,13194248192,30736494208,66497263616,33248631808,82348625646,4901105792,21511497600,1696431744,9372273024,21965371200,104853848809,2023461748,3403526256,3258408600,33248631808,133633743]⟩,⟨[fg73r147,fg73r202,fg73r28,fg73r102,fg73r183,fg73r150,fg73r148,fg73r68,fg73r56,fg73r203,fg73r156,fg73r204,fg73r94,fg73r97,fg73r205,fg73r158,fg73r144],[3,51966395712,99359367808,21965371200,3124091008,21511497600,47280259200,82348625646,38987116800,47167546304,59408961801,-50291637312,1696431744,3258408600,133633743,3403526256,17548870941]⟩,⟨[fg73r147,fg73r150,fg73r204,fg73r206,fg73r203,fg73r207,fg73r68,fg73r208,fg73r118,fg73r156,fg73r94,fg73r183,fg73r102,fg73r153,fg73r143,fg73r177,fg73r178],[3,25658068800,-28724793312,4146571200,21454131104,198429876992,82348625646,55867824288,69028812992,16275273801,1696431744,3124091008,21965371200,3258408600,133633743,3403526256,9948983013]⟩,⟨[fg73r147,fg73r175,fg73r204,fg73r5,fg73r209,fg73r210,fg73r93,fg73r178,fg73r94,fg73r150,fg73r37,fg73r102,fg73r153,fg73r143,fg73r177,fg73r25,fg73r166],[1,44156168192,13194248192,75477798400,13194248192,12663725443,2764380800,-2030419553,565477248,38132419200,13194248192,7321790400,1086136200,44544581,1134508752,3124091008,27449541882]⟩,⟨[fg73r147,fg73r178,fg73r211,fg73r148,fg73r150,fg73r68,fg73r56,fg73r204,fg73r156,fg73r94,fg73r5,fg73r102,fg73r153,fg73r143,fg73r177,fg73r37,fg73r25],[5,11925986331,66497263616,44156168192,14037423232,137247709410,30334264192,-66497263616,64370672527,2827386240,82117718656,36608952000,5430681000,222722905,5672543760,21815072768,15620455040]⟩,⟨[fg73r147,fg73r156,fg73r148,fg73r204,fg73r212,fg73r152,fg73r68,fg73r56,fg73r178,fg73r37,fg73r5,fg73r176,fg73r28,fg73r153,fg73r143,fg73r177,fg73r94],[5,64370672527,44156168192,-66497263616,66497263616,88838359040,137247709410,30334264192,11925986331,35852496000,68080295424,36608952000,74800935808,5430681000,222722905,5672543760,2827386240]⟩,⟨[fg73r147,fg73r56,fg73r204,fg73r148,fg73r37,fg73r5,fg73r68,fg73r28,fg73r94,fg73r156,fg73r183,fg73r95,fg73r123,fg73r97,fg73r120,fg73r213,fg73r214],[5,30334264192,-66497263616,44156168192,35852496000,68080295424,137247709410,52459840384,2827386240,64370672527,66497263616,36608952000,110653431808,5430681000,222722905,5672543760,11925986331]⟩,⟨[fg73r147,fg73r28,fg73r148,fg73r215,fg73r203,fg73r204,fg73r68,fg73r56,fg73r94,fg73r156,fg73r150,fg73r183,fg73r102,fg73r153,fg73r99,fg73r168,fg73r181],[3,99359367808,47280259200,103932791424,99133942016,-102258033024,82348625646,38987116800,1696431744,163341753225,21511497600,3124091008,21965371200,3258408600,133633743,3403526256,17548870941]⟩,⟨[fg73r147,fg73r37,fg73r204,fg73r5,fg73r180,fg73r216,fg73r68,fg73r93,fg73r201,fg73r166,fg73r94,fg73r183,fg73r102,fg73r153,fg73r99,fg73r168,fg73r181],[3,21511497600,-3124091008,112036137600,47054833408,42706835584,47422494839,8293142400,111273166592,34926130807,1696431744,3124091008,21965371200,3258408600,133633743,3403526256,4585450237]⟩,⟨[fg73r147,fg73r5,fg73r204,fg73r148,fg73r212,fg73r56,fg73r68,fg73r201,fg73r156,fg73r94,fg73r176,fg73r69,fg73r153,fg73r99,fg73r168,fg73r37,fg73r181],[5,68080295424,-66497263616,44156168192,66497263616,30334264192,137247709410,14037423232,64370672527,2827386240,36608952000,88838359040,5430681000,222722905,5672543760,35852496000,11925986331]⟩,⟨[fg73r147,fg73r150,fg73r204,fg73r5,fg73r148,fg73r217,fg73r94,fg73r68,fg73r170,fg73r56,fg73r156,fg73r152,fg73r102,fg73r153,fg73r99,fg73r168,fg73r181],[5,35852496000,-66497263616,103932791424,44156168192,-66497263616,2827386240,137247709410,-37435527808,30334264192,64370672527,15620455040,36608952000,5430681000,222722905,5672543760,11925986331]⟩,⟨[fg73r147,fg73r218,fg73r166,fg73r204,fg73r150,fg73r5,fg73r210,fg73r93,fg73r219,fg73r220,fg73r221,fg73r37,fg73r183,fg73r97,fg73r188,fg73r222,fg73r223],[21,7589822112,576440379522,904790249216,376829326720,351776165760,281086397375,58051996800,310068477824,4285200096,84790295296,143194745344,84790295296,22808860200,935436201,23824683792,-161389032693]⟩,⟨[fg73r147,fg73r224,fg73r37,fg73r5,fg73r28,fg73r219,fg73r204,fg73r68,fg73r93,fg73r166,fg73r167,fg73r183,fg73r102,fg73r188,fg73r222,fg73r221,fg73r223],[3,848215872,34199096192,8257759232,9088897280,12687598592,43420863488,5082980215,8293142400,77265645431,3258408600,3124091008,21965371200,133633743,3403526256,30090515968,-14573417379]⟩,⟨[fg73r147,fg73r173,fg73r37,fg73r5,fg73r28,fg73r219,fg73r204,fg73r68,fg73r93,fg73r166,fg73r183,fg73r102,fg73r224,fg73r188,fg73r222,fg73r221,fg73r223],[3,3258408600,34199096192,8257759232,9088897280,12687598592,43420863488,5082980215,8293142400,77265645431,3124091008,21965371200,848215872,133633743,3403526256,30090515968,-14573417379]⟩,⟨[fg73r147,fg73r225,fg73r166,fg73r203,fg73r219,fg73r68,fg73r93,fg73r5,fg73r167,fg73r201,fg73r126,fg73r102,fg73r226,fg73r188,fg73r222,fg73r204,fg73r223],[9,2544647616,231796936293,29061570816,108645045888,15248940645,24879427200,52679735936,9775225800,417882603136,14058409536,79954523136,23797878016,400901229,10210578768,271427090688,-43720252137]⟩,⟨[fg73r147,fg73r173,fg73r166,fg73r203,fg73r219,fg73r68,fg73r93,fg73r5,fg73r226,fg73r201,fg73r126,fg73r102,fg73r225,fg73r188,fg73r222,fg73r204,fg73r223],[9,9775225800,231796936293,29061570816,108645045888,15248940645,24879427200,52679735936,23797878016,417882603136,14058409536,79954523136,2544647616,400901229,10210578768,271427090688,-43720252137]⟩]
private theorem fg73k8:WidePrice73.allOkay73 16 fg73c8=true:=by decide +kernel
@[reducible] private noncomputable def fg73c9:List FQ.C:=[⟨[fg73r147,fg73r227,fg73r28,fg73r166,fg73r204,fg73r219,fg73r228,fg73r210,fg73r93,fg73r37,fg73r126,fg73r102,fg73r97,fg73r188,fg73r222,fg73r150,fg73r223],[3,1696431744,14755557888,82348625646,177707347200,68521295488,36338697984,40155199625,8293142400,65075945344,4686136512,26651507712,3258408600,133633743,3403526256,129152815488,-23055576099]⟩,⟨[fg73r147,fg73r227,fg73r37,fg73r28,fg73r228,fg73r204,fg73r210,fg73r93,fg73r166,fg73r219,fg73r126,fg73r102,fg73r97,fg73r188,fg73r222,fg73r150,fg73r223],[3,1696431744,65075945344,14755557888,36338697984,177707347200,40155199625,8293142400,82348625646,68521295488,4686136512,26651507712,3258408600,133633743,3403526256,129152815488,-23055576099]⟩,⟨[fg73r147,fg73r218,fg73r166,fg73r204,fg73r150,fg73r5,fg73r210,fg73r93,fg73r219,fg73r220,fg73r221,fg73r37,fg73r183,fg73r153,fg73r229,fg73r158,fg73r190],[21,7589822112,576440379522,904790249216,376829326720,351776165760,281086397375,58051996800,310068477824,4285200096,84790295296,143194745344,84790295296,22808860200,935436201,23824683792,161389032693]⟩,⟨[fg73r147,fg73r183,fg73r230,fg73r231,fg73r203,fg73r204,fg73r68,fg73r93,fg73r156,fg73r118,fg73r190,fg73r95,fg73r28,fg73r153,fg73r229,fg73r158,fg73r232],[3,17767671808,153980002176,329471501952,250609587968,-114397257600,82348625646,8293142400,187620202377,195923866752,6091258659,21965371200,253274283136,3258408600,133633743,3403526256,1696431744]⟩,⟨[fg73r147,fg73r224,fg73r233,fg73r201,fg73r166,fg73r37,fg73r210,fg73r93,fg73r5,fg73r204,fg73r126,fg73r102,fg73r153,fg73r229,fg73r158,fg73r234,fg73r190],[1,282738624,10838203456,38132419200,27449541882,19283398528,13606408451,2764380800,25470356992,13665589696,1562045504,8883835904,1086136200,44544581,1134508752,22951102784,4857805793]⟩,⟨[fg73r147,fg73r224,fg73r150,fg73r221,fg73r166,fg73r170,fg73r68,fg73r93,fg73r5,fg73r204,fg73r152,fg73r102,fg73r153,fg73r229,fg73r158,fg73r217,fg73r190],[3,848215872,21511497600,55465713152,77265645431,-138349365632,5082980215,8293142400,42456855424,18045666304,9372273024,21965371200,3258408600,133633743,3403526256,9563507584,14573417379]⟩,⟨[fg73r147,fg73r225,fg73r204,fg73r234,fg73r166,fg73r210,fg73r93,fg73r5,fg73r226,fg73r201,fg73r126,fg73r102,fg73r153,fg73r229,fg73r158,fg73r219,fg73r190],[9,2544647616,271427090688,58123141632,247045876938,23499820443,24879427200,114031940992,39943195136,434027920256,14058409536,79954523136,9775225800,400901229,10210578768,98957855616,43720252137]⟩,⟨[fg73r147,fg73r227,fg73r28,fg73r37,fg73r204,fg73r219,fg73r210,fg73r93,fg73r228,fg73r166,fg73r126,fg73r102,fg73r153,fg73r229,fg73r158,fg73r150,fg73r190],[3,1696431744,14755557888,65075945344,177707347200,68521295488,40155199625,8293142400,36338697984,82348625646,4686136512,26651507712,3258408600,133633743,3403526256,129152815488,23055576099]⟩,⟨[fg73r147,fg73r227,fg73r28,fg73r166,fg73r228,fg73r37,fg73r210,fg73r93,fg73r204,fg73r219,fg73r126,fg73r102,fg73r153,fg73r229,fg73r158,fg73r150,fg73r190],[3,1696431744,14755557888,82348625646,36338697984,65075945344,40155199625,8293142400,177707347200,68521295488,4686136512,26651507712,3258408600,133633743,3403526256,129152815488,23055576099]⟩,⟨[fg73r147,fg73r218,fg73r166,fg73r37,fg73r150,fg73r204,fg73r210,fg73r93,fg73r5,fg73r220,fg73r221,fg73r219,fg73r183,fg73r153,fg73r160,fg73r158,fg73r235],[21,7589822112,576440379522,143194745344,376829326720,904790249216,281086397375,58051996800,351776165760,4285200096,84790295296,310068477824,84790295296,22808860200,935436201,23824683792,161389032693]⟩,⟨[fg73r147,fg73r224,fg73r204,fg73r221,fg73r28,fg73r219,fg73r37,fg73r68,fg73r93,fg73r166,fg73r5,fg73r183,fg73r102,fg73r153,fg73r160,fg73r158,fg73r235],[3,848215872,43420863488,30090515968,9088897280,12687598592,34199096192,5082980215,8293142400,77265645431,8257759232,3124091008,21965371200,3258408600,133633743,3403526256,14573417379]⟩,⟨[fg73r147,fg73r225,fg73r5,fg73r166,fg73r203,fg73r68,fg73r93,fg73r219,fg73r226,fg73r201,fg73r126,fg73r102,fg73r153,fg73r160,fg73r158,fg73r204,fg73r235],[9,2544647616,52679735936,231796936293,29061570816,15248940645,24879427200,108645045888,23797878016,417882603136,14058409536,79954523136,9775225800,400901229,10210578768,271427090688,43720252137]⟩,⟨[fg73r147,fg73r227,fg73r219,fg73r37,fg73r204,fg73r228,fg73r210,fg73r93,fg73r28,fg73r166,fg73r126,fg73r102,fg73r153,fg73r160,fg73r158,fg73r150,fg73r235],[3,1696431744,68521295488,65075945344,177707347200,36338697984,40155199625,8293142400,14755557888,82348625646,4686136512,26651507712,3258408600,133633743,3403526256,129152815488,23055576099]⟩,⟨[fg73r147,fg73r227,fg73r28,fg73r166,fg73r228,fg73r37,fg73r210,fg73r93,fg73r204,fg73r219,fg73r126,fg73r102,fg73r153,fg73r160,fg73r158,fg73r150,fg73r235],[3,1696431744,14755557888,82348625646,36338697984,65075945344,40155199625,8293142400,177707347200,68521295488,4686136512,26651507712,3258408600,133633743,3403526256,129152815488,23055576099]⟩,⟨[fg73r147,fg73r183,fg73r204,fg73r37,fg73r236,fg73r5,fg73r219,fg73r56,fg73r150,fg73r148,fg73r94,fg73r95,fg73r123,fg73r153,fg73r120,fg73r213,fg73r237],[1,10914255457,1011730874,171020658,-27449541882,26976063670,3975328777,1296458306,10974807319,4060839106,565477248,7321790400,14975094563,1086136200,44544581,1134508752,-27602624301]⟩,⟨[fg73r147,fg73r183,fg73r238,fg73r37,fg73r5,fg73r219,fg73r204,fg73r56,fg73r150,fg73r148,fg73r94,fg73r95,fg73r123,fg73r153,fg73r120,fg73r213,fg73r239],[1,10914255457,9149847294,171020658,26976063670,3975328777,1011730874,1296458306,10974807319,4060839106,565477248,7321790400,14975094563,1086136200,44544581,1134508752,-18452777007]⟩,⟨[fg73r147,fg73r183,fg73r204,fg73r37,fg73r5,fg73r240,fg73r219,fg73r56,fg73r150,fg73r148,fg73r94,fg73r95,fg73r123,fg73r153,fg73r120,fg73r213,fg73r241],[1,10914255457,1011730874,171020658,26976063670,27449541882,3975328777,1296458306,10974807319,4060839106,565477248,7321790400,14975094563,1086136200,44544581,1134508752,153082419]⟩]
private theorem fg73k9:WidePrice73.allOkay73 16 fg73c9=true:=by decide +kernel
@[reducible] private noncomputable def fg73c10:List FQ.C:=[⟨[fg73r147,fg73r163,fg73r37,fg73r148,fg73r203,fg73r242,fg73r68,fg73r56,fg73r150,fg73r5,fg73r94,fg73r183,fg73r102,fg73r243,fg73r193,fg73r177,fg73r244,fg73r156],[15,143111835972,81065673344,132468504576,183871335808,49872947712,411743128230,91002792576,26491814656,230732700928,8482158720,15620455040,109826856000,33580904712,668168715,17017631280,16292043000,193112017581]⟩,⟨[fg73r147,fg73r163,fg73r37,fg73r148,fg73r203,fg73r68,fg73r56,fg73r150,fg73r5,fg73r94,fg73r183,fg73r102,fg73r196,fg73r245,fg73r156,fg73r168,fg73r242,fg73r167],[15,143111835972,81065673344,132468504576,183871335808,411743128230,91002792576,26491814656,230732700928,8482158720,15620455040,109826856000,668168715,49872947712,193112017581,17017631280,49872947712,16292043000]⟩,⟨[fg73r147,fg73r163,fg73r37,fg73r148,fg73r203,fg73r246,fg73r68,fg73r56,fg73r150,fg73r5,fg73r94,fg73r183,fg73r102,fg73r156,fg73r242,fg73r168,fg73r244,fg73r169],[15,143111835972,81065673344,132468504576,183871335808,33580904712,411743128230,91002792576,26491814656,230732700928,8482158720,15620455040,109826856000,193112017581,49872947712,17017631280,16292043000,668168715]⟩,⟨[fg73r147,fg73r218,fg73r163,fg73r201,fg73r244,fg73r150,fg73r246,fg73r68,fg73r93,fg73r183,fg73r5,fg73r94,fg73r156,fg73r247,fg73r168,fg73r200,fg73r69,fg73r169],[3,1220298400,39623677940,80682776000,3258408600,27612989600,11190115112,82348625646,8293142400,6101492000,110752079776,476133344,16619782025,14448523712,3403526256,112800648576,22795555424,133633743]⟩,⟨[fg73r147,fg73r163,fg73r90,fg73r148,fg73r203,fg73r242,fg73r68,fg73r56,fg73r150,fg73r5,fg73r94,fg73r183,fg73r102,fg73r51,fg73r166,fg73r172,fg73r244,fg73r169],[3,10712551348,19606497024,17538792992,9909543392,3258408600,67241581623,9245650592,41117994624,108830895648,1696431744,3124091008,21965371200,25168042592,15107044023,3403526256,3258408600,133633743]⟩,⟨[fg73r147,fg73r148,fg73r195,fg73r5,fg73r28,fg73r163,fg73r37,fg73r166,fg73r94,fg73r139,fg73r102,fg73r171,fg73r248,fg73r174,fg73r249,fg73r247,fg73r191,fg73r250],[3,8293142400,3258408600,61644491430,8664645452,2023461748,21511497600,82348625646,1696431744,4686136512,21965371200,2450552896,3403526256,44944666726,133633743,400901229,6807052512,83039762187]⟩]
private theorem fg73k10:WidePrice73.allOkay73 17 fg73c10=true:=by decide +kernel
@[reducible] private noncomputable def fg73c11:List FQ.C:=[⟨[fg73r147,fg73r148,fg73r163,fg73r118,fg73r5,fg73r191,fg73r150,fg73r56,fg73r166,fg73r94,fg73r152,fg73r102,fg73r251,fg73r252,fg73r253,fg73r194,fg73r254,fg73r247,fg73r250],[3,13194248192,2023461748,30736494208,66497263616,26040678067,21511497600,4901105792,82348625646,1696431744,9372273024,21965371200,3403526256,22782269467,133633743,3258408600,400901229,6807052512,83039762187]⟩,⟨[fg73r147,fg73r195,fg73r37,fg73r194,fg73r255,fg73r256,fg73r5,fg73r56,fg73r150,fg73r166,fg73r94,fg73r257,fg73r102,fg73r148,fg73r253,fg73r248,fg73r258,fg73r163,fg73r250],[15,2458863993,81065673344,13833179007,183871335808,47868441567,230732700928,91002792576,26491814656,411743128230,8482158720,15620455040,109826856000,132468504576,668168715,17017631280,2004506145,143111835972,614690601783]⟩,⟨[fg73r147,fg73r166,fg73r195,fg73r191,fg73r37,fg73r258,fg73r148,fg73r56,fg73r5,fg73r259,fg73r95,fg73r255,fg73r28,fg73r94,fg73r260,fg73r261,fg73r257,fg73r163,fg73r250],[30,823486256460,2111419383,4009012290,215114976000,98543191737,263333404236,180401980236,405274562712,30472666617,219653712000,216496048868,87037759024,16964317440,1336337430,34035262560,177676718080,283016462112,1224570388818]⟩,⟨[fg73r147,fg73r166,fg73r51,fg73r191,fg73r90,fg73r258,fg73r148,fg73r56,fg73r5,fg73r259,fg73r95,fg73r102,fg73r150,fg73r94,fg73r253,fg73r248,fg73r257,fg73r163,fg73r250],[3,82348625646,22532550904,6807052512,5955208828,3659309829,18073327964,9780185564,79961897512,3258408600,17269722462,4695648738,27466706428,1696431744,133633743,3403526256,14637239316,11781621292,97677001503]⟩]
private theorem fg73k11:WidePrice73.allOkay73 18 fg73c11=true:=by decide +kernel
@[reducible] private noncomputable def fg73c12:List FQ.C:=[⟨[fg73r147,fg73r163,fg73r37,fg73r148,fg73r203,fg73r242,fg73r5,fg73r56,fg73r150,fg73r166,fg73r94,fg73r183,fg73r102,fg73r261,fg73r262,fg73r97,fg73r244,fg73r263,fg73r264,fg73r250],[15,143111835972,81065673344,132468504576,183871335808,13833179007,230732700928,91002792576,26491814656,411743128230,8482158720,15620455040,109826856000,17017631280,668168715,2458863993,13833179007,2004506145,34035262560,604855145811]⟩,⟨[fg73r147,fg73r166,fg73r163,fg73r191,fg73r37,fg73r258,fg73r148,fg73r56,fg73r5,fg73r28,fg73r95,fg73r255,fg73r260,fg73r94,fg73r259,fg73r194,fg73r265,fg73r257,fg73r266,fg73r250],[21,576440379522,196422387972,4917727986,150580483200,20697440817,183488815212,125436818412,282003058392,57548160304,153757598400,149013530948,935436201,11875022208,20697440817,2111419383,23824683792,124373702656,47649367584,854665568913]⟩,⟨[fg73r147,fg73r166,fg73r163,fg73r191,fg73r90,fg73r258,fg73r148,fg73r56,fg73r5,fg73r102,fg73r95,fg73r150,fg73r248,fg73r94,fg73r259,fg73r51,fg73r262,fg73r257,fg73r266,fg73r250],[3,82348625646,11781621292,6807052512,5955208828,3258408600,18073327964,9780185564,79961897512,4695648738,17269722462,27466706428,3403526256,1696431744,3258408600,22532550904,133633743,14637239316,400901229,97677001503]⟩,⟨[fg73r147,fg73r166,fg73r163,fg73r191,fg73r90,fg73r258,fg73r148,fg73r56,fg73r5,fg73r102,fg73r95,fg73r150,fg73r248,fg73r94,fg73r51,fg73r262,fg73r267,fg73r257,fg73r259,fg73r250],[3,82348625646,10712551348,6807052512,9696953632,3258408600,17538792992,9245650592,84505444774,7101056112,14864315088,31208451232,3403526256,1696431744,20661678502,133633743,400901229,13033634400,3258408600,96073396587]⟩,⟨[fg73r147,fg73r166,fg73r163,fg73r191,fg73r37,fg73r258,fg73r148,fg73r56,fg73r5,fg73r28,fg73r95,fg73r255,fg73r94,fg73r259,fg73r262,fg73r261,fg73r266,fg73r257,fg73r194,fg73r250],[21,576440379522,196422387972,4917727986,150580483200,65540499798,183488815212,125436818412,282003058392,57548160304,153757598400,149013530948,11875022208,17891132214,935436201,23824683792,2806308603,124373702656,4917727986,854665568913]⟩,⟨[fg73r147,fg73r166,fg73r163,fg73r191,fg73r37,fg73r258,fg73r148,fg73r56,fg73r5,fg73r28,fg73r95,fg73r255,fg73r262,fg73r94,fg73r259,fg73r194,fg73r261,fg73r257,fg73r267,fg73r250],[21,576440379522,196422387972,2111419383,150580483200,68346808401,183488815212,125436818412,282003058392,57548160304,153757598400,149013530948,935436201,11875022208,20697440817,2111419383,23824683792,124373702656,2806308603,854665568913]⟩,⟨[fg73r147,fg73r166,fg73r163,fg73r191,fg73r107,fg73r258,fg73r148,fg73r56,fg73r5,fg73r102,fg73r95,fg73r150,fg73r265,fg73r94,fg73r259,fg73r252,fg73r253,fg73r257,fg73r267,fg73r250],[3,82348625646,11781621292,14243879866,5955208828,3659309829,18073327964,9780185564,51474137780,4695648738,17269722462,27466706428,3403526256,1696431744,3258408600,14243879866,133633743,14637239316,6807052512,97677001503]⟩]
private theorem fg73k12:WidePrice73.allOkay73 19 fg73c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem geFarG128Jet73psizx149a0n0L {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem G128Jet73psizx149a0n0L:JRules72 .z .psi 128 ⟨40109760000,37345379200,-38132419200,8121678212,22840241788,-30961920000,-5072569980,0,27449541882,38132419200,565477248,7321790400,-13724770941,0,1086136200,0,44544581⟩ 1134508752 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have mixZ:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k5 0 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k5 1 ζ z0x0 re erz ezr h.q.hc h.bi h.q.hi h.pay.pos h.pay.pole.1 h.q.hv.1 z0x1 z0x3 d0x4
  ·have mixZ:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact False.elim (WidePrice73.f8 fg73k3 0 hz.hw h.q.he.1 az d1x0 h.b0 h.q.hv.1 h.q.hv.2 h.so z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 0 ζ d1x1 hz.hw h.q.hv.1 az h.q.hr h.q.hc h.bi erz h.q.hv.2 h.pay.floor ezr h.q.hL z0x1 d0x1 z0x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 1 ζ d2x1 hz.hw ez az h.q.hr h.q.hc h.bi erz h.q.hv.1 d1x0 h.q.hL z0x1 d0x1 ezr z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 2 ζ d1x0 h.limit ez ezr un h.q.hc h.bi d2x1 h.pay.pole.1 re h.q.hL z0x1 d0x1 h.q.hi z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 3 ζ d2x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d2x0 ut h.q.hL z0x1 d0x1 h.limit z0x0
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 0 d2x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k1 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 4 ζ h.limit d2x0 h.q.hr h.q.he.1 h.q.hc h.bi h.q.hi d4x0 erz h.q.hv.1 ut h.q.hL z0x1 d0x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 5 ζ h.limit d4x1 h.q.hr erz h.q.hi h.q.hc h.bi d2x0 re ezr ut h.q.hL z0x1 d0x1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 6 ζ d2x3 d4x0 h.q.ha h.q.hi h.q.hc h.bi ezr erz h.q.hv.1 ut h.q.hL z0x1 d0x1 h.q.hr z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 7 ζ d4x0 erz d2x0 re h.q.hi h.q.hc h.bi h.limit ezr ut h.q.hL z0x1 d0x1 h.q.hr z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 8 ζ d4x0 erz h.q.hi h.limit h.q.he.1 h.q.hc h.bi h.q.hv.1 ezr ut h.q.hL z0x1 d0x1 h.q.hr z0x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (WidePrice73.f1 fg73k0 0 d4x0 d2x0)
       ·exact False.elim (WidePrice73.f3 fg73k1 0 d2x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 9 ζ d3x0 erz d2x0 h.q.hv.1 h.q.hi h.q.hc h.bi h.q.hr d4x0 ut h.q.hL z0x1 d0x1 h.q.he.1 z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 10 ζ d3x0 d4x1 h.q.hi h.q.hv.1 h.q.hr h.q.hc h.bi h.pay.pole.1 ezr ut h.q.hL z0x1 d0x1 erz z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 11 ζ d2x3 d4x0 h.q.hi h.q.hr h.q.hc h.bi ezr h.q.ha h.q.hv.1 ut h.q.hL z0x1 d0x1 erz z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 12 ζ d4x0 h.q.hi h.pay.pole.1 h.q.hv.1 h.q.hc h.bi d3x0 h.q.he.1 ezr h.q.hr h.q.hL z0x1 d0x1 erz z0x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 13 ζ d4x0 d3x0 h.q.hi h.q.hv.1 h.q.hr h.q.hc h.bi re d2x0 ut h.q.hL z0x1 d0x1 erz z0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 14 ζ d2x3 d2x0 h.q.hi re d2x2 h.q.hc h.bi erz h.q.hv.1 ut h.q.hL z0x1 d0x1 z0x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 1 d3x0 d2x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 15 ζ h.limit h.q.hi h.q.hr d2x0 h.q.hc h.bi d3x0 erz h.q.hv.1 ut h.q.hL z0x1 d0x1 h.q.he.1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 16 ζ h.limit d3x1 erz h.q.hi h.q.he.1 h.q.hc h.bi h.q.hr ezr h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d0x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 17 ζ d2x3 d3x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d2x0 ut h.q.hL z0x1 d0x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 18 ζ d3x0 re h.q.hi h.q.hr h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d0x1 ezr z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 19 ζ d3x0 re h.q.hi h.q.hr h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d0x1 h.q.hv.1 z0x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d3x0 d2x0)
      ·exact False.elim (WidePrice73.f3 fg73k1 1 d3x0 d2x1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 15 ζ h.limit h.q.hi h.q.hr d2x0 h.q.hc h.bi d3x0 erz h.q.hv.1 ut h.q.hL z0x1 d0x1 h.q.he.1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 20 ζ h.limit d3x1 h.q.hr h.q.he.1 h.q.hc h.bi ezr erz h.q.hi h.pay.pole.1 h.q.hv.1 h.q.hL z0x1 d0x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 21 ζ d2x3 d3x0 h.q.hv.1 hz.hw h.q.hr h.q.hc h.bi erz h.q.hi d2x0 ut h.q.hL z0x1 d0x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 22 ζ d3x0 h.q.hi ezr re h.q.hr h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d0x1 z0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 23 ζ d3x0 h.q.hi re h.q.hr h.q.hc h.bi erz h.limit d2x0 ut h.q.hL z0x1 d0x1 h.q.hv.1 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k5 2 ζ hz.hw ez ezr h.q.hc h.bi erz h.q.hv.1 um ut rb h.q.hL z0x1 d0x2 z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k3 1 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 24 ζ d0x1 hz.hw h.q.hr ur ezr h.q.hc h.bi erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 25 ζ d1x1 hz.hw ur av h.q.hc h.bi d2x1 erz ezr h.q.hr h.q.hL z0x1 d3x1 h.q.hv.1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 26 ζ d0x0 h.limit ez ezr un h.q.hc h.bi d1x1 h.pay.pole.1 re h.q.hL z0x1 d2x1 h.q.hi z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 27 ζ d1x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d1x0 ut h.q.hL z0x1 d2x1 h.limit z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 28 ζ d1x3 ezr ez erz h.q.hc h.bi h.q.hi un h.pay.pole.1 re h.q.hL z0x1 d2x1 h.limit z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 29 ζ d1x3 d1x0 h.q.hi re d1x2 h.q.hc h.bi erz h.q.hv.1 ut h.q.hL z0x1 d2x1 z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 30 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr un h.pay.pole.1 re h.q.hL z0x1 d2x1 h.limit z0x0
    ·have mixZ:=pickZero73_2 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k6 31 ζ d1x3 erz ez h.q.hi h.q.hc h.bi ezr un h.pay.pole.1 re h.q.hL z0x1 d2x1 h.limit z0x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (WidePrice73.f8 fg73k3 2 h.so hz.hw h.q.he.1 az d0x0 h.b0 h.q.hv.1 h.q.hv.2 z0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 0 ζ d0x1 hz.hw h.q.hr ur ezr h.q.hc h.bi erz d1x1 h.q.hv.1 av h.q.hL z0x1 d2x1 z0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d1x0 d2x0)
     ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
      try simp only[TSpec62,psiSpec] at mixZ
      rcases mixZ with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 1 ζ d1x1 hz.hw ezr ur h.q.hv.1 h.q.hc h.bi d2x1 erz h.q.hr av h.q.hL z0x1 d3x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 2 ζ d0x0 h.limit ez ezr un h.q.hc h.bi d1x1 h.pay.pole.1 re h.q.hL z0x1 d2x1 h.q.hi z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 3 ζ d1x3 erz h.q.hv.1 h.q.hr h.q.hc h.bi hz.hw h.q.hi d1x0 ut h.q.hL z0x1 d2x1 h.limit z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 4 ζ d1x3 ezr ez erz h.q.hc h.bi h.q.hi un h.pay.pole.1 re h.q.hL z0x1 d2x1 h.limit z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 5 ζ d1x3 d1x0 h.q.hi re d1x2 h.q.hc h.bi erz h.q.hv.1 ut h.q.hL z0x1 d2x1 z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 6 ζ d1x3 d0x0 ez h.q.hi h.q.hc h.bi ezr un h.pay.pole.1 re h.q.hL z0x1 d2x1 h.limit z0x0
    ·have mixZ:=pickZero73_3 (by decide) z0x0 mix
     try simp only[TSpec62,psiSpec] at mixZ
     rcases mixZ with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 7 ζ d1x3 erz ez h.q.hi h.q.hc h.bi ezr un h.pay.pole.1 re h.q.hL z0x1 d2x1 h.limit z0x0
  ·have mixZ:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at mixZ
   rcases mixZ with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k5 3 ζ h.q.he.2 ez kwz h.q.hc h.bi h.q.hi kz h.pay.pos uk ut h.q.hL z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k5 4 ζ ez kwz h.q.hc h.bi h.q.hi kz h.pay.pos uk ut h.q.he.2 h.q.hL z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>WidePrice73.f14 fg73k5 5 ζ h.q.he.2 ez kwz h.q.hc h.bi h.q.hi kz h.pay.pos uk ut h.q.hL z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases geFarG128Jet73psizx149a0n0L more with d1x0|d1x0|d1x0
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 8 ζ h.so d1x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 h.pay.pos uv ut h.q.hL z0x1 d2x1 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 9 ζ h.so z0x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 h.pay.pos uv ut h.q.hL z0x1 d2x2 hg
     ·exact False.elim (WidePrice73.f3 fg73k1 2 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k1 3 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 0 ζ d1x0 h.so d0x0 h.q.hi av h.q.hc h.b0 ie h.q.hv.2 h.pay.pos h.pay.pole.1 ut h.q.hL z0x1 d2x1 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 10 ζ h.so z0x0 ie d0x0 h.q.hi h.q.hv.2 h.q.hc h.b0 h.pay.pos uv ut h.q.hL z0x1 d2x2 hg
     ·exact False.elim (WidePrice73.f3 fg73k1 2 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k1 3 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 11 ζ h.so d1x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d0x0 h.pay.pos uv ut h.q.hL z0x1 d2x1 hg
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 12 ζ h.so z0x0 ie h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 h.pay.pos uv ut h.q.hL z0x1 d2x2 hg
     ·exact False.elim (WidePrice73.f3 fg73k1 2 z0x0 d2x0)
     ·exact False.elim (WidePrice73.f3 fg73k1 3 z0x0 d2x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 1 ζ z0x0 d0x0 h.q.he.1 h.so h.q.hv.1 h.q.hc h.b0 h.q.hi av h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x1 hg
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 2 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x2 hg
    ·exact False.elim (WidePrice73.f3 fg73k1 2 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 3 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 4 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 13 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 ie d0x0 h.pay.pos uv ut h.q.hL z0x1 d1x2 hg
    ·exact False.elim (WidePrice73.f3 fg73k1 5 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 6 z0x0 d1x0)
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 4 z0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 3 ζ h.so z0x0 h.q.hv.1 h.q.he.1 h.q.hi h.q.hc h.b0 av d0x0 h.pay.pos h.pay.pole.1 un h.q.hL z0x1 d1x2 hg
    ·exact False.elim (WidePrice73.f3 fg73k1 5 z0x0 d1x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 6 z0x0 d1x0)
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 7 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 8 d1x1 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 14 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv ut d1x1 z0x2 d1x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 15 ζ h.pay.pos h.so d0x0 ie h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv ut h.q.hL z0x2 d1x1 z0x1
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 7 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 8 d1x1 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 4 ζ h.pay.pos h.so d0x0 av h.q.hv.1 h.q.hi h.q.hc h.b0 h.q.he.1 hg h.pay.pole.1 un d1x1 z0x2 d1x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 5 ζ h.pay.floor h.q.he.2 av ie h.q.hi h.q.hc h.bi her cm hw ut h.q.hL z0x2 d1x1 uv d1x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 9 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 10 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 11 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 6 ζ hw h.pay.floor ie av h.q.hi h.q.hc h.bi d0x0 hg h.q.hv.2 uv ut h.q.hL z0x2 d1x1 z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 9 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 10 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 11 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 7 ζ h.pay.floor hw av ie her h.q.hc h.bi h.q.he.2 cm h.q.hi uv ut h.q.hL z0x2 d1x1 z0x0
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 12 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 13 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 14 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 8 ζ hw h.pay.floor ie av h.q.hi h.q.hc h.bi d0x0 hg h.q.hv.2 uv ut h.q.hL z0x1 d1x1 z0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (WidePrice73.f3 fg73k1 12 d1x0 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 13 d1x1 z0x0)
    ·exact False.elim (WidePrice73.f3 fg73k1 14 d1x0 z0x0)
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 9 ζ z0x0 h.pay.floor ie uv h.q.he.2 her h.q.hc h.bi av cm hw h.q.hi ut h.q.hL z0x1 d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix jetCost (by decide) (by decide) (by decide)
   have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   simp only[TSpec62,psiSpec,JSpec72,zSpec72,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av ut wax0 wax1 d3x1 lmu hg
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 10 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 ie h.pay.pos uv ut wax0 wax1 d4x1 lmu hg
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 11 ζ h.so d1x0 h.q.hv.2 h.q.hi hk h.q.hc h.b0 h.pay.pos uv ut ie wax1 d4x1 wax0 d3x0 hg
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 1 ζ hk h.q.he.1 h.so h.q.ha h.q.hc h.b0 ie h.q.hi h.pay.pos av ut wax3 wax0 hg d3x3 d2x0 wax1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 12 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 ie h.pay.pos uv ut wax3 wax0 hg d4x3 d3x0 wax1
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 13 ζ h.so h.q.hv.2 h.q.hi hk h.q.hc h.b0 ie h.pay.pos uv ut wax3 wax0 hg d4x3 d1x0 d3x0
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 2 ζ hk h.q.he.1 h.so h.q.ha wax0 h.q.hc h.b0 ie h.q.hi h.pay.pos av ut hg d0x0 d3x3 lmu wax3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 14 ζ h.so hk h.q.he.2 lmu wax0 h.q.hc h.b0 d5x0 h.pay.pos ut hg d0x0 d4x3 h.q.hv.2 um wax3
      ·rcases step53 k (21) with d6x0|d6x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 16 ζ hk d5x0 h.so h.q.hc h.b0 d6x0 h.pay.pos um ut cm ie wax1 d4x3 h.q.hv.1 wax3
       ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
        ·rcases h.fix with d8x0|⟨d8x0,d8x1,d8x2⟩
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 15 ζ d6x0 hk h.q.he.1 d7x0 wax0 h.q.hc h.bi h.q.hi h.pay.pos d8x0 ut hg d0x0 d4x3 lmu wax3
         ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 3 ζ d8x2 hk d7x0 lmu ie wax0 h.q.hc h.bi av h.q.hi h.pay.pos hg d0x0 d4x3 d6x0 um wax3
        ·have vr:=hv d7x0
         exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 17 ζ h.so hk uv h.q.hc h.b0 h.q.hi ie h.pay.pos d7x0 ut cm wax1 d4x3 d5x0 wax3
     ·have d2x0:=d0x0
      have d3x0:=d0x0
      obtain ⟨d4x0,d4x1,d4x2,d4x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 16 ζ h.so h.q.hv.2 h.q.hi wax0 h.q.hc h.b0 ie h.pay.pos uv ut hg hk d4x3 d1x0 d3x0 wax3
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 4 ζ hk re h.so h.q.ha d0x0 h.q.hc h.b0 ie h.q.hi h.pay.pos av ut h.q.hr cm d3x2 lmu wax2
    ·have d1x0:=d0x0
     have d2x0:=d0x0
     obtain ⟨d3x0,d3x1,d3x2⟩:=mixCell
     rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
     ·exact False.elim (WidePrice73.f1 fg73k0 1 d4x0 wax0)
     ·exact False.elim (WidePrice73.f1 fg73k0 2 d4x1 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 18 ζ hk h.q.hs h.q.he.1 h.q.hi h.q.hc h.bi ie h.pay.pos ur ut cm d3x2 d4x0 rv wax2
  ·obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
   obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 0 ζ hk h.q.he.1 h.so h.q.ha d0x0 h.q.hi h.b0 ie cm h.pay.pos av ut y2 y hL lmu3 d2x0 d1x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 1 ζ cm hk d2x0 h.q.he.1 d0x0 h.so h.b0 h.q.hi h.q.hv.1 h.pay.pole.1 h.q.ha y h.pay.pos lmu3 lmu y2 av d1x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 2 ζ cm hk d1x0 re d0x0 h.so h.b0 h.q.hi ut h.pay.pole.1 ie y2 h.pay.pos lmu3 h.q.hr y av d2x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 3 ζ cm hk d1x0 re d0x0 h.so h.b0 h.q.hi ut h.pay.pole.1 ie y2 h.pay.pos h.q.hr y d2x0 av lmu3 g0x0
   ·rcases nearDiv53 nuq3 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 4 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi h.q.hv.1 h.pay.pole.1 h.q.ha h.pay.pos lmu2 y y2 d3x0 av lmu3 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 5 ζ cm hk d0x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi h.q.hv.1 h.pay.pole.1 h.q.ha y h.pay.pos lmu2 lmu3 y2 av d3x0 g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f19 fg73k12 6 ζ cm hk d0x0 h.q.he.2 d3x0 h.so h.b0 h.q.hi ut h.pay.pole.1 ie y2 h.pay.pos lmu d1x0 y av d2x0 g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 0 ζ h.so hk h.q.hv.2 h.q.hi d0x0 ie h.b0 cm h.pay.pos uv ut y2 d1x0 y lmu3 d3x0 d2x0 g0x0
    ·rcases nu2 with d2x0|d2x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 1 ζ d1x0 h.q.he.1 lmu2 h.q.ha d2x0 h.q.hi h.b0 ie cm h.pay.pos av ut h.so y y2 d3x0 hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 2 ζ cm d1x0 d3x0 h.q.he.1 d2x0 h.so h.b0 h.q.hi lmu2 h.pay.pole.1 h.q.ha h.q.hv.1 h.pay.pos y y2 av hk g0x0
     ·rcases nu with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f18 fg73k11 3 ζ cm h.q.hr d2x0 re d3x0 h.so h.b0 h.q.hi lmu h.pay.pole.1 ut ie h.pay.pos y y2 av hk g0x0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f17 fg73k10 5 ζ h.so d1x0 h.q.hi h.q.hv.1 hk h.q.he.1 cm h.pay.pos ur ut h.q.hs y2 rv y d3x0 d2x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*128≤L ∧ L<4*128) ∨ 6*128≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have oneAll:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainJ g0x0)
   simp only[JSpec72,zSpec72,TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at oneAll
   rcases oneAll with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,jetCell⟩|⟨⟨wax0,wax1⟩,mixCell,jetCell⟩
   ·exact False.elim (WidePrice73.f8 fg73k3 3 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (WidePrice73.f8 fg73k3 4 h.q.hv.1 h.q.ha h.q.hv.2 wax0 h.b0 hw h.so high.eq hg)
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 17 ζ hw h.q.hv.1 ut av ie h.so h.q.hc h.b0 h.q.ha hg high.eq h.pay.pos wax1 wax2 d0x2 wax0
   ·obtain ⟨d0x0,d0x1⟩:=mixCell
    rcases splitGap53 h.q.hp (by decide) (57) with d1x0|d1x0
    ·rcases step53 k (69) with d2x0|d2x0
     ·exact False.elim (WidePrice73.f8 fg73k3 5 d2x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 hg wax0)
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact False.elim (WidePrice73.f9 fg73k4 0 d3x0 high.eq la h.q.hv.1 h.q.ha h.b0 h.q.he.2 hg d1x0 wax0)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 18 ζ ie high.eq la h.q.ha d3x0 h.q.hc d2x0 h.q.hv.2 hg h.pay.pos av ut h.q.hL wax1 d0x1 wax0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 19 ζ h.q.he.1 d1x0 h.b0 d2x0 h.q.hc d3x0 h.q.hi h.pay.pos cm h.so h.q.hL wax1 d0x1 ie wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 19 ζ d1x0 high.eq h.q.hi d3x0 g0x0 h.bi wax0 h.pay.pos ie h.q.he.1 ut h.q.hL wax1 d0x1 d2x0 cm
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 20 ζ wax0 d3x1 h.so ie h.q.hc h.b0 high.eq hg h.pay.pos h.q.hi ut h.q.hL wax1 d0x1 h.q.he.1 d2x0
      ·exact False.elim (WidePrice73.f9 fg73k4 1 h.q.hv.2 high.eq h.so h.q.he.2 hw h.b0 d3x2 hg h.q.hv.1 wax0)
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 21 ζ hg h.so high.eq d2x2 uv h.q.hc h.b0 wax0 h.q.he.1 h.q.hi d2x1 h.q.hv.1 h.q.hL wax1 d0x1 h.pay.pos
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=mixCell
    exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 22 ζ h.b0 high.eq h.so h.q.he.1 h.q.hi h.q.hc h.q.hv.1 h.pay.pos hg av h.pay.pole.1 un wax1 wax3 d0x3 wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=mixCell
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 23 ζ h.q.hv.1 h.so d1x0 h.q.ha high.eq h.q.hc h.b0 h.pay.pos hg ie av ut h.q.hL wax2 d0x2 wax0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (83) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f15 fg73k7 20 ζ ie h.pay.pos h.q.hv.1 d4x0 h.q.hc h.b0 cm d1x0 h.so d3x0 ut h.q.hL wax2 d0x2 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 24 ζ h.q.he.1 high.eq h.q.hi d1x0 d4x0 h.q.hc h.bi d2x0 cm h.pay.pos av ut h.q.hL wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 25 ζ h.q.hi high.eq h.so d3x2 h.b0 h.q.hc d2x0 hg h.pay.pos d3x1 um h.q.hL wax2 d0x2 h.q.he.1 wax0
     ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 26 ζ ie high.eq h.q.hi h.so d2x1 h.pay.pos h.q.hc d2x0 h.b0 hg uv ut h.q.hL wax2 d0x2 wax0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 27 ζ d0x1 cm high.eq ie h.q.hi g0x0 h.bi lm d1x1 high.w2 h.q.he.1 av wax1 wax2 d2x2 wax0
    ·rcases jlz with d1x0|⟨d1x0,d1x1⟩|d1x0
     ·exact False.elim (WidePrice73.f1 fg73k0 3 d1x0 wax1)
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 28 ζ d0x3 h.q.he.1 h.q.hi h.q.hv.1 lm high.eq h.q.hc h.bi cm d1x0 av ut wax2 d2x2 high.w2 wax0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 29 ζ d1x0 h.q.he.1 h.q.hi h.q.hv.1 lm high.eq h.q.hc h.bi cm av ut d0x3 wax2 d2x2 high.w2 wax0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=mixCell
      rcases jlz with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (WidePrice73.f1 fg73k0 3 d3x0 wax1)
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 30 ζ d0x3 cm h.q.ha lm h.q.hc h.bi h.q.hi d3x0 d1x0 d0x0 ut d0x1 wax2 d2x2 high.eq wax0
      ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k8 31 ζ d3x0 cm h.q.ha lm h.q.hc h.bi h.q.hi d0x1 d1x0 d0x0 ut d0x3 wax2 d2x2 high.eq wax0
     ·exact False.elim (WidePrice73.f6 fg73k2 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 0 ζ d0x3 h.q.hv.1 cm high.eq lm d0x1 g0x0 h.bi h.q.he.1 d0x0 ut wax1 wax2 d1x2 ie wax0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 1 ζ d0x3 h.q.he.1 h.q.hv.1 d0x1 high.eq g0x0 h.bi cm lm d0x0 ut wax1 wax2 d1x2 ie wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 2 ζ d0x1 cm high.eq ie h.q.hi g0x0 h.bi lm d1x1 high.w2 h.q.he.1 av h.q.hL y7 d2x1 wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·rcases step53 p (1013) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f9 fg73k4 2 d0x3 high.eq h.q.hv.2 d0x1 d3x0 h.q.hv.1 g0x0 h.q.he.2 d2x0 wax0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 3 ζ av d0x2 d2x0 h.q.ha high.eq h.q.hc h.bi hg h.q.hv.2 wax0 h.pay.pole.1 h.q.hv.1 h.q.hL y7 d1x1 d3x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 4 ζ d0x3 d0x1 d3x0 cm h.q.he.1 g0x0 h.bi h.q.hi high.eq d0x0 ut h.q.hL y7 d1x1 d2x0 wax0
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 5 ζ d0x3 ie high.w2 cm d3x0 h.q.hc h.bi h.q.hi high.eq uv ut h.q.hL y7 d1x1 d3x1 wax0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact False.elim (WidePrice73.f6 fg73k2 1 hg lm d1x0 h.q.he.2 d0x1 h.q.ha d3x0)
       ·exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 6 ζ d0x3 high.eq d3x0 cm g0x0 h.bi h.q.hi d0x1 d1x0 d0x0 ut h.q.hL y7 d2x1 lm wax0
      ·exact False.elim (WidePrice73.f6 fg73k2 0 h.q.hi d0x2 high.w2 h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 7 ζ d0x3 h.q.hv.1 h.q.he.1 high.eq lm g0x0 h.bi d0x1 cm d0x0 ut h.q.hL y7 d1x1 ie wax0
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 8 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 h.bi high.eq lm d0x0 ut h.q.hL y7 d1x1 ie wax0
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (WidePrice73.f1 fg73k0 0 d0x0 d1x0)
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 9 ζ d0x1 cm h.q.he.1 ie high.eq g0x0 h.bi h.q.hi d1x1 high.w2 lm av h.q.hL wax1 d2x1 ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 10 ζ d0x3 high.eq high.w2 h.q.hv.1 lm h.q.he.1 h.q.hc h.bi cm h.q.hi av ut h.q.hL wax1 d1x1 ge8
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=mixCell
       exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 11 ζ d0x3 h.q.hi cm h.q.ha h.q.hc h.bi lm d0x1 d1x0 d0x0 ut h.q.hL wax1 d2x1 high.eq ge8
      ·exact False.elim (WidePrice73.f6 fg73k2 2 high.w2 d0x2 h.q.hi h.q.he.2 d1x0 d1x1)
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 12 ζ d0x3 lm h.q.he.1 high.eq d0x1 g0x0 h.bi h.q.hv.1 cm d0x0 ut h.q.hL wax1 d1x1 ie ge8
     ·obtain ⟨d1x0,d1x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 13 ζ d0x3 h.q.hv.1 cm d0x1 h.q.he.1 g0x0 h.bi high.eq lm d0x0 ut h.q.hL wax1 d1x1 ie ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 14 ζ av high.eq h.q.he.1 g0x1 h.q.hi lm h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 15 ζ av g0x1 h.q.he.1 h.q.hi lm high.eq h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>WidePrice73.f16 fg73k9 16 ζ av high.eq h.q.he.1 h.q.hi g0x1 lm h.b0 ie h.so h.pay.pos h.pay.pole.1 un h.q.hL y y2 g0x0
