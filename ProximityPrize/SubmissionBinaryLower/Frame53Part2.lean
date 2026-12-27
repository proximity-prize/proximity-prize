import ProximityPrize.SubmissionBinaryLower.FarkasCore
-- certificate form after dadon's public ticket f742c3a6
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
noncomputable section
private noncomputable def r0:FQ.R:=FQ.R.le (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 13 (.v 0)) (.mul 20 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 4 (.v 6))) (.mul 52 (.v 7))) (.mul 8 (.v 8))) (.mul 16 (.v 9))) (.mul 8 (.v 13))) (.k (-1))
private noncomputable def r1:FQ.R:=FQ.R.le (.k 0) (.v 7)
private noncomputable def r2:FQ.R:=FQ.R.le (.k 0) (.v 8)
private noncomputable def r3:FQ.R:=FQ.R.le (.k 0) (.sub (.v 7) (.v 8))
private noncomputable def r4:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 7)) (.v 15))
private noncomputable def r5:FQ.R:=FQ.R.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def r6:FQ.R:=FQ.R.le (.k 0) (.v 11)
private noncomputable def r7:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 11))
private noncomputable def r8:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def r9:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r10:FQ.R:=FQ.R.le (.k 0) (.v 14)
private noncomputable def r11:FQ.R:=FQ.R.le (.k 0) (.v 3)
private noncomputable def r12:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 7))
private noncomputable def r13:FQ.R:=FQ.R.le (.k 0) (.v 6)
private noncomputable def r14:FQ.R:=FQ.R.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def r15:FQ.R:=FQ.R.le (.k 0) (.sub (.v 3) (.v 6))
private noncomputable def r16:FQ.R:=FQ.R.le (.k 0) (.v 16)
private noncomputable def r17:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.v 16))
private noncomputable def r18:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 16))
private noncomputable def r19:FQ.R:=FQ.R.le (.k 0) (.v 2)
private noncomputable def r20:FQ.R:=FQ.R.le (.k 0) (.v 9)
private noncomputable def r21:FQ.R:=FQ.R.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 12))
private noncomputable def r22:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 17))
private noncomputable def r23:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 5))
private noncomputable def r24:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.v 16))
private noncomputable def r25:FQ.R:=FQ.R.le (.k 0) (.add (.v 0) (.mul 2 (.v 7)))
private noncomputable def r26:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 4))) (.v 7))
private noncomputable def r27:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 5))) (.v 7))
private noncomputable def r28:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 10))) (.v 16))
private noncomputable def r29:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.neg (.v 4)) (.v 5)) (.v 6)) (.v 7))
private noncomputable def r30:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 2))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 6)) (.mul 50 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def r31:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def r32:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def r33:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.neg (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 19)))
private noncomputable def r34:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 19)))
private noncomputable def r35:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 0)) (.mul 2 (.v 1))) (.mul 10 (.v 2))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 6)) (.mul 34 (.v 7))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def r36:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 0)) (.mul 7 (.v 1))) (.v 2)) (.mul 4 (.v 3))) (.mul 9 (.v 4))) (.mul 7 (.v 5))) (.mul 2 (.v 6))) (.mul 39 (.v 7))) (.mul 6 (.v 8))) (.mul 10 (.v 9))) (.mul 5 (.v 13)))
private noncomputable def r37:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 0)) (.v 1)) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 3 (.v 6))) (.mul 13 (.v 7))) (.v 8)) (.mul 6 (.v 9))) (.mul 3 (.v 13)))
private noncomputable def r38:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 11 (.v 0)) (.mul 16 (.v 2))) (.mul 4 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.v 6))) (.mul 40 (.v 7))) (.mul 4 (.v 8))) (.mul 8 (.v 9))) (.mul 4 (.v 13)))
private noncomputable def r39:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k 2) (.v 9)) (.v 13)) (.v 14))
private noncomputable def r40:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r41:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.v 1) (.mul 2 (.v 2))) (.v 5))
private noncomputable def r42:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 7))) (.v 17))
private noncomputable def r43:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 15)) (.mul 4 (.v 16))) (.v 17))
private noncomputable def r44:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 7))) (.mul 2 (.v 16))) (.v 17))
private noncomputable def r45:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 7)))
private noncomputable def r46:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 1)) (.v 5)) (.mul 2 (.v 7))) (.mul 2 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def r47:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.mul 3 (.v 16)))
private noncomputable def r48:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 14))) (.v 16))
private noncomputable def r49:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 5)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 14))) (.v 16))
private noncomputable def r50:FQ.R:=FQ.R.le (.k 0) (.neg (.v 15))
private noncomputable def r51:FQ.R:=FQ.R.le (.k 0) (.neg (.v 14))
private noncomputable def r52:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def r53:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 14))
private noncomputable def r54:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r55:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r56:FQ.R:=FQ.R.le (.k 0) (.neg (.v 16))
private noncomputable def r57:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-1)) (.v 0)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def r58:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 3) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r59:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-2)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r60:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r61:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 10))
private noncomputable def r62:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 12)) (.v 14))
private noncomputable def r63:FQ.R:=FQ.R.le (.k 0) (.neg (.v 2))
private noncomputable def r64:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul (-4) (.v 2)) (.mul 4 (.v 9))) (.v 17))
private noncomputable def r65:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 2)) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 12)))
private noncomputable def r66:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 2 (.v 14)))
private noncomputable def r67:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 7))) (.mul 4 (.v 10))) (.mul 8 (.v 14))) (.mul 2 (.v 15))) (.v 16))
private noncomputable def r68:FQ.R:=FQ.R.le (.k 0) (.neg (.v 14))
private noncomputable def r69:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 7)) (.mul 4 (.v 14))) (.v 15)) (.v 16))
private noncomputable def r70:FQ.R:=FQ.R.le (.k 0) (.neg (.v 8))
private noncomputable def r71:FQ.R:=FQ.R.le (.k 0) (.sub (.v 3) (.v 16))
private noncomputable def r72:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 0) (.v 6)) (.v 16))
private noncomputable def r73:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.v 3) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r74:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.sub (.v 0) (.v 6)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r75:FQ.R:=FQ.R.le (.k 0) (.sub (.v 9) (.v 14))
private noncomputable def r76:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-2)) (.v 9)) (.v 14))
private noncomputable def r77:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 10)) (.v 12))
private noncomputable def r78:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.v 10)) (.v 12))
private noncomputable def r79:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-4)) (.v 13))
private noncomputable def r80:FQ.R:=FQ.R.le (.k 0) (.v 13)
private noncomputable def r81:FQ.R:=FQ.R.le (.k 0) (.neg (.v 19))
private noncomputable def r82:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 19))
private noncomputable def r83:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 0)) (.mul 2 (.v 6)))
private noncomputable def r84:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-4)) (.v 0)) (.mul 2 (.v 6)))
private noncomputable def r85:FQ.R:=FQ.R.le (.k 0) (.neg (.v 0))
private noncomputable def r86:FQ.R:=FQ.R.le (.k 0) (.add (.k (-2)) (.v 0))
private noncomputable def r87:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 4))
private noncomputable def r88:FQ.R:=FQ.R.le (.k 0) (.v 4)
private noncomputable def r89:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 3)) (.v 6))
private noncomputable def r90:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.v 3)) (.v 6))
private noncomputable def r91:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-4)) (.v 10)) (.v 12)) (.mul 2 (.v 19)))
private noncomputable def r92:FQ.R:=FQ.R.le (.k 0) (.add (.add (.neg (.v 10)) (.v 12)) (.mul 2 (.v 19)))
private noncomputable def r93:FQ.R:=FQ.R.le (.k 0) (.neg (.v 11))
private noncomputable def r94:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 11))
private noncomputable def r95:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-1)) (.v 10))
private noncomputable def r96:FQ.R:=FQ.R.le (.k 0) (.v 10)
private noncomputable def r97:FQ.R:=FQ.R.le (.k 0) (.neg (.v 6))
private noncomputable def r98:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 6))
private noncomputable def r99:FQ.R:=FQ.R.le (.k 0) (.neg (.v 3))
private noncomputable def r100:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 3))
private noncomputable def r101:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.k (-4)) (.mul 4 (.v 4))) (.v 10)) (.v 12))
private noncomputable def r102:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul 4 (.v 4)) (.v 10)) (.v 12))
private noncomputable def r103:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def r104:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def r105:FQ.R:=FQ.R.le (.k 0) (.neg (.v 7))
private noncomputable def r106:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 7))
private noncomputable def r107:FQ.R:=FQ.R.le (.k 0) (.neg (.v 15))
private noncomputable def r108:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 15))
private noncomputable def r109:FQ.R:=FQ.R.le (.k 0) (.neg (.v 4))
private noncomputable def r110:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 4))
private noncomputable def r111:FQ.R:=FQ.R.le (.k 0) (.sub (.k (-2)) (.v 10))
private noncomputable def r112:FQ.R:=FQ.R.le (.k 0) (.add (.k 1) (.v 10))
private noncomputable def r113:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k 2) (.v 3)) (.v 6))
private noncomputable def r114:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.v 3)) (.v 6))
private noncomputable def r115:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 2) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r116:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-4)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r117:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 2 (.v 14)) (.v 19))
private noncomputable def r118:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-2)) (.mul 2 (.v 14))) (.v 19))
private noncomputable def r119:FQ.R:=FQ.R.le (.k 0) (.sub (.mul (-2) (.v 4)) (.v 19))
private noncomputable def r120:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-2)) (.mul 2 (.v 4))) (.v 19))
private noncomputable def r121:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul (-4) (.v 4)) (.v 10)) (.v 12))
private noncomputable def r122:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k (-4)) (.mul 4 (.v 4))) (.v 10)) (.v 12))
private noncomputable def r123:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.k (-4)) (.mul 2 (.v 9))) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def r124:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def r125:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-2)) (.v 0)) (.mul 2 (.v 18)))
private noncomputable def r126:FQ.R:=FQ.R.le (.k 0) (.add (.v 0) (.mul 2 (.v 18)))
private noncomputable def r127:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.neg (.v 0)) (.v 1)) (.v 5))
private noncomputable def r128:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.k (-2)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def r129:FQ.R:=FQ.R.le (.k 0) (.neg (.v 13))
private noncomputable def r130:FQ.R:=FQ.R.le (.k 0) (.add (.k (-4)) (.v 13))
private noncomputable def r131:FQ.R:=FQ.R.le (.k 0) (.neg (.v 9))
private noncomputable def r132:FQ.R:=FQ.R.le (.k 0) (.add (.k (-1)) (.v 9))
private noncomputable def r133:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.v 10)) (.v 12))
private noncomputable def r134:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.add (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.v 10)) (.v 12))
private noncomputable def r135:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 19)))
private noncomputable def r136:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 19)))
private noncomputable def r137:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 4) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r138:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-6)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r139:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 14)))
private noncomputable def r140:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 14)))
private noncomputable def r141:FQ.R:=FQ.R.le (.k 0) (.add (.add (.neg (.v 10)) (.v 12)) (.mul 4 (.v 14)))
private noncomputable def r142:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-4)) (.v 10)) (.v 12)) (.mul 4 (.v 14)))
private noncomputable def r143:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 6) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r144:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-8)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r145:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-4)) (.mul 4 (.v 4))) (.mul 2 (.v 19)))
private noncomputable def r146:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 4 (.v 4)) (.mul 2 (.v 19)))
private noncomputable def r147:FQ.R:=FQ.R.le (.k 0) (.sub (.mul (-4) (.v 4)) (.v 13))
private noncomputable def r148:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-4)) (.mul 4 (.v 4))) (.v 13))
private noncomputable def r149:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.neg (.v 10)) (.v 12)) (.v 13)) (.mul 2 (.v 19)))
private noncomputable def r150:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k (-4)) (.v 10)) (.v 12)) (.v 13)) (.mul 2 (.v 19)))
private noncomputable def r151:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 4)) (.v 11))
private noncomputable def r152:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-1)) (.v 4)) (.v 11))
private noncomputable def r153:FQ.R:=FQ.R.le (.k 0) (.add (.add (.neg (.v 3)) (.v 6)) (.mul 2 (.v 11)))
private noncomputable def r154:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-2)) (.v 3)) (.v 6)) (.mul 2 (.v 11)))
private noncomputable def r155:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.v 0) (.mul 2 (.v 4))) (.mul 2 (.v 18)))
private noncomputable def r156:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.k (-2)) (.v 0)) (.mul 2 (.v 4))) (.mul 2 (.v 18)))
private noncomputable def r157:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 10) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r158:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-12)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r159:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-2)) (.v 3)) (.v 6))
private noncomputable def r160:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 3)) (.v 6))
private noncomputable def r161:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.v 10) (.v 12)) (.mul 4 (.v 14)))
private noncomputable def r162:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.k (-4)) (.v 10)) (.v 12)) (.mul 4 (.v 14)))
private noncomputable def r163:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 14)))
private noncomputable def r164:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.mul 4 (.v 14)))
private noncomputable def r165:FQ.R:=FQ.R.le (.k 0) (.sub (.v 7) (.v 9))
private noncomputable def r166:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.v 7)) (.v 9))
private noncomputable def r167:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 9)) (.v 15))
private noncomputable def r168:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 9)) (.v 15))
private noncomputable def r169:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 14) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r170:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-16)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r171:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 4)) (.v 10))
private noncomputable def r172:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-1)) (.v 4)) (.v 10))
private noncomputable def r173:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 8) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r174:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-10)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r175:FQ.R:=FQ.R.le (.k 0) (.sub (.v 3) (.v 4))
private noncomputable def r176:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.v 3)) (.v 4))
private noncomputable def r177:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-1)) (.v 3)) (.v 10))
private noncomputable def r178:FQ.R:=FQ.R.le (.k 0) (.add (.v 3) (.v 10))
private noncomputable def r179:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 4)) (.v 6))
private noncomputable def r180:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 4)) (.v 6))
private noncomputable def r181:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 10)))
private noncomputable def r182:FQ.R:=FQ.R.le (.k 0) (.add (.add (.v 0) (.mul 2 (.v 6))) (.mul 4 (.v 10)))
private noncomputable def r183:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 12) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r184:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-14)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r185:FQ.R:=FQ.R.le (.k 0) (.sub (.mul (-4) (.v 7)) (.v 13))
private noncomputable def r186:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-4)) (.mul 4 (.v 7))) (.v 13))
private noncomputable def r187:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 19))
private noncomputable def r188:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.mul 2 (.v 4))) (.v 19))
private noncomputable def r189:FQ.R:=FQ.R.le (.k 0) (.sub (.k 2) (.v 4))
private noncomputable def r190:FQ.R:=FQ.R.le (.k 0) (.add (.k (-3)) (.v 4))
private noncomputable def r191:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 10)))
private noncomputable def r192:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 10)))
private noncomputable def r193:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-1)) (.v 7)) (.v 10))
private noncomputable def r194:FQ.R:=FQ.R.le (.k 0) (.add (.v 7) (.v 10))
private noncomputable def r195:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.add (.k (-2)) (.v 0)) (.mul 2 (.v 4))) (.mul 2 (.v 10))) (.mul 2 (.v 18)))
private noncomputable def r196:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.neg (.v 0)) (.mul 2 (.v 4))) (.mul 2 (.v 10))) (.mul 2 (.v 18)))
private noncomputable def r197:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-2)) (.v 0)) (.mul 2 (.v 18)))
private noncomputable def r198:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 0)) (.mul 2 (.v 18)))
private noncomputable def r199:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 4)) (.v 9))
private noncomputable def r200:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 4)) (.v 9))
private noncomputable def r201:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-4)) (.mul 4 (.v 4))) (.mul 4 (.v 14)))
private noncomputable def r202:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 4 (.v 4)) (.mul 4 (.v 14)))
private noncomputable def r203:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.add (.k 16) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r204:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-18)) (.v 3)) (.v 7)) (.v 15)) (.v 16))
private noncomputable def r205:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 14)))
private noncomputable def r206:FQ.R:=FQ.R.le (.k 0) (.add (.add (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 14)))
private noncomputable def r207:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.mul 4 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def r208:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-4) (.v 14)) (.mul 2 (.v 19)))
private noncomputable def r209:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 0)) (.mul 4 (.v 6))) (.mul 4 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def r210:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.add (.k (-4)) (.mul 2 (.v 0))) (.mul 4 (.v 6))) (.mul 4 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def r211:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.v 3)) (.v 7))
private noncomputable def r212:FQ.R:=FQ.R.le (.k 0) (.add (.neg (.v 3)) (.v 7))
private noncomputable def r213:FQ.R:=FQ.R.le (.k 0) (.add (.add (.mul (-4) (.v 4)) (.mul 4 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def r214:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.add (.k (-4)) (.mul 4 (.v 4))) (.mul 4 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def r215:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-3) (.v 4)) (.v 5))
private noncomputable def r216:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-1)) (.mul 3 (.v 4))) (.v 5))
private noncomputable def r217:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-4)) (.mul 4 (.v 4))) (.mul 4 (.v 10))) (.mul 4 (.v 14))) (.mul 4 (.v 19)))
private noncomputable def r218:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 4 (.v 10))) (.mul 4 (.v 14))) (.mul 4 (.v 19)))
private noncomputable def r219:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 5 (.v 10))) (.v 12)) (.v 13))
private noncomputable def r220:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.add (.sub (.k (-4)) (.mul 4 (.v 4))) (.mul 5 (.v 10))) (.v 12)) (.v 13))
private noncomputable def r221:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-4)) (.mul 4 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def r222:FQ.R:=FQ.R.le (.k 0) (.add (.mul 4 (.v 10)) (.mul 2 (.v 19)))
private noncomputable def r223:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.v 3)) (.mul 3 (.v 6)))
private noncomputable def r224:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k 2) (.v 3)) (.mul 3 (.v 6)))
private noncomputable def r225:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.mul (-4) (.v 4)) (.mul 2 (.v 9))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def r226:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.add (.k (-4)) (.mul 4 (.v 4))) (.mul 2 (.v 9))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def r227:FQ.R:=FQ.R.le (.k 0) (.sub (.k 4) (.mul 4 (.v 4)))
private noncomputable def r228:FQ.R:=FQ.R.le (.k 0) (.add (.k (-8)) (.mul 4 (.v 4)))
private noncomputable def r229:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-4) (.v 4)) (.mul 4 (.v 11)))
private noncomputable def r230:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.mul 4 (.v 4))) (.mul 4 (.v 11)))
private noncomputable def r231:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.mul 2 (.v 3)) (.mul 8 (.v 4))) (.mul 2 (.v 6)))
private noncomputable def r232:FQ.R:=FQ.R.le (.k 0) (.add (.add (.sub (.k (-4)) (.mul 2 (.v 3))) (.mul 8 (.v 4))) (.mul 2 (.v 6)))
private noncomputable def r233:FQ.R:=FQ.R.le (.k 0) (.sub (.mul 4 (.v 13)) (.mul 2 (.v 19)))
private noncomputable def r234:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-4)) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def r235:FQ.R:=FQ.R.le (.k 0) (.add (.add (.mul 4 (.v 3)) (.mul 4 (.v 10))) (.mul 4 (.v 13)))
private noncomputable def r236:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.k (-4)) (.mul 4 (.v 3))) (.mul 4 (.v 10))) (.mul 4 (.v 13)))
private noncomputable def r237:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.k (-4)) (.mul 2 (.v 9))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def r238:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def r239:FQ.R:=FQ.R.le (.k 0) (.add (.mul (-5) (.v 10)) (.v 12))
private noncomputable def r240:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-4)) (.mul 5 (.v 10))) (.v 12))
private noncomputable def r241:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-4)) (.mul 4 (.v 4))) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def r242:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul (-4) (.v 4)) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def r243:FQ.R:=FQ.R.le (.k 0) (.sub (.v 7) (.mul 2 (.v 9)))
private noncomputable def r244:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k (-1)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def r245:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul (-4) (.v 4)) (.v 13)) (.mul 4 (.v 14)))
private noncomputable def r246:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-4)) (.mul 4 (.v 4))) (.v 13)) (.mul 4 (.v 14)))
private noncomputable def r247:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.k (-4)) (.mul 6 (.v 9))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def r248:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 6 (.v 9)) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def r249:FQ.R:=FQ.R.le (.k 0) (.add (.add (.mul 4 (.v 9)) (.mul 4 (.v 10))) (.mul 4 (.v 13)))
private noncomputable def r250:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.k (-4)) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 4 (.v 13)))
private noncomputable def r251:FQ.R:=FQ.R.le (.k 0) (.sub (.mul (-4) (.v 10)) (.mul 4 (.v 14)))
private noncomputable def r252:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-4)) (.mul 4 (.v 10))) (.mul 4 (.v 14)))
private noncomputable def r253:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-1)) (.v 4)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def r254:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.neg (.v 4)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def r255:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.sub (.k (-4)) (.mul 4 (.v 4))) (.mul 3 (.v 10))) (.v 12))
private noncomputable def r256:FQ.R:=FQ.R.le (.k 0) (.add (.add (.mul 4 (.v 4)) (.mul 3 (.v 10))) (.v 12))
private noncomputable def r257:FQ.R:=FQ.R.le (.k 0) (.sub (.mul (-2) (.v 3)) (.v 10))
private noncomputable def r258:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-1)) (.mul 2 (.v 3))) (.v 10))
private noncomputable def r259:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.sub (.k (-4)) (.mul 4 (.v 4))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def r260:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def r261:FQ.R:=FQ.R.le (.k 0) (.sub (.neg (.v 3)) (.v 10))
private noncomputable def r262:FQ.R:=FQ.R.le (.k 0) (.add (.add (.k (-1)) (.v 3)) (.v 10))
private noncomputable def r263:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-4)) (.mul 4 (.v 5))) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def r264:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul (-4) (.v 5)) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def r265:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.k (-2)) (.mul 3 (.v 4))) (.v 5))
private noncomputable def r266:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.k 1) (.mul 3 (.v 4))) (.v 5))
private noncomputable def r267:FQ.R:=FQ.R.le (.k 0) (.add (.sub (.mul (-4) (.v 10)) (.mul 8 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def r268:FQ.R:=FQ.R.le (.k 0) (.sub (.add (.add (.k (-4)) (.mul 4 (.v 10))) (.mul 8 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def r269:FQ.R:=FQ.R.le (.k 0) (.add (.mul 4 (.v 10)) (.mul 4 (.v 13)))
private noncomputable def r270:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.k (-4)) (.mul 4 (.v 10))) (.mul 4 (.v 13)))
private noncomputable def r271:FQ.R:=FQ.R.le (.k 0) (.sub (.sub (.mul (-3) (.v 10)) (.v 12)) (.mul 8 (.v 14)))
private noncomputable def r272:FQ.R:=FQ.R.le (.k 0) (.add (.add (.add (.k (-4)) (.mul 3 (.v 10))) (.v 12)) (.mul 8 (.v 14)))
private noncomputable abbrev C0:List FQ.C:=[⟨[r0,r3,r4,r5,r6,r9,r12,r15,r16,r17,r33,r38,r39,r79,r81,r87],[4,12,12,12,12,36,8,6,6,6,3,5,24,12,6,48]⟩,⟨[r0,r1,r3,r10,r15,r16,r18,r38,r39,r60,r79,r88],[1,4,4,8,2,2,2,1,8,4,4,4]⟩,⟨[r0,r3,r9,r10,r18,r24,r25,r29,r38,r39,r61,r79,r88],[1,4,2,12,1,1,1,2,1,12,4,8,2]⟩,⟨[r0,r3,r9,r10,r15,r22,r29,r38,r39,r42,r62,r79,r88],[11,36,7,84,11,3,7,13,72,3,12,36,21]⟩,⟨[r0,r1,r3,r10,r15,r21,r38,r39,r62,r63,r79,r88],[1,2,4,10,2,2,1,8,2,2,4,4]⟩,⟨[r0,r3,r4,r5,r6,r9,r10,r14,r17,r18,r33,r38,r39,r43,r64,r79,r81],[1,4,2,1,4,2,8,2,1,3,1,1,12,1,1,8,2]⟩,⟨[r0,r1,r3,r10,r15,r21,r29,r38,r39,r40,r65,r79,r88],[19,28,68,136,30,16,4,21,136,28,4,68,56]⟩,⟨[r0,r3,r5,r9,r10,r15,r21,r22,r36,r37,r39,r41,r43,r58,r65,r79],[60,60,21,21,104,4,32,7,64,36,104,484,7,28,15,52]⟩,⟨[r59,r73],[1,1]⟩,⟨[r0,r6,r10,r33,r36,r39,r41,r79,r81,r97],[3,4,8,1,4,8,28,4,2,4]⟩,⟨[r0,r3,r5,r6,r9,r17,r22,r33,r37,r39,r41,r43,r59,r65,r74,r79,r81,r89,r98],[2,12,13,20,3,2,5,5,4,8,4,5,1,5,19,4,10,5,18]⟩,⟨[r0,r1,r3,r9,r17,r22,r37,r39,r41,r43,r50,r65,r74,r79,r98,r115],[2,10,12,3,2,5,4,8,4,5,13,5,14,4,18,4]⟩,⟨[r0,r3,r4,r6,r9,r10,r14,r17,r33,r38,r39,r50,r79,r81,r116],[4,12,6,12,4,16,6,2,3,5,24,4,12,6,2]⟩,⟨[r0,r3,r4,r6,r7,r10,r14,r17,r22,r33,r38,r39,r43,r52,r62,r79,r81,r90],[14,44,2,22,2,64,16,8,2,5,17,88,2,16,8,44,10,6]⟩,⟨[r0,r6,r14,r33,r36,r39,r41,r53,r79,r81],[3,4,4,1,4,8,28,8,4,2]⟩,⟨[r0,r3,r10,r15,r17,r18,r22,r29,r38,r39,r44,r62,r79,r88],[12,44,108,4,3,13,8,18,13,88,8,32,44,42]⟩,⟨[r0,r3,r4,r7,r10,r15,r19,r34,r38,r39,r50,r79,r82,r85],[2,4,16,4,8,2,8,1,3,8,16,4,2,8]⟩,⟨[r0,r1,r3,r9,r10,r11,r12,r15,r39,r60,r79,r86],[1,41,8,9,16,5,3,4,16,20,8,13]⟩,⟨[r0,r3,r7,r10,r11,r16,r17,r29,r34,r38,r39,r52,r60,r79,r82],[39,128,4,220,52,9,9,64,1,46,256,82,44,128,2]⟩,⟨[r0,r2,r3,r9,r11,r15,r26,r30,r39,r53,r60,r79],[15,11,105,26,4,47,25,13,240,240,40,120]⟩,⟨[r0,r2,r3,r7,r9,r10,r12,r18,r19,r28,r29,r34,r39,r61,r79,r82],[3,32,56,20,30,116,6,34,8,34,12,5,116,68,92,10]⟩,⟨[r0,r3,r7,r10,r11,r15,r19,r34,r38,r39,r79,r82,r85],[2,4,20,8,8,2,8,5,3,8,4,10,12]⟩,⟨[r0,r2,r3,r9,r10,r11,r15,r27,r39,r40,r79,r86],[1,41,49,6,16,2,4,3,16,20,8,13]⟩,⟨[r0,r2,r3,r7,r9,r10,r15,r22,r34,r36,r37,r39,r41,r42,r62,r79,r82],[157,136,216,68,48,424,108,20,17,188,48,344,1364,20,80,172,34]⟩,⟨[r0,r3,r5,r9,r10,r15,r22,r36,r37,r38,r39,r41,r43,r58,r62,r79],[36,44,9,20,84,4,3,32,20,8,72,244,3,12,12,36]⟩,⟨[r0,r2,r3,r4,r9,r10,r11,r15,r22,r38,r39,r43,r47,r59,r62,r79],[11,7,43,12,14,56,5,18,3,13,72,3,7,9,12,36]⟩,⟨[r0,r2,r3,r4,r11,r21,r22,r36,r37,r38,r39,r41,r43,r49,r59,r62,r66,r79],[52,13,77,17,4,12,5,48,32,8,96,368,5,32,12,32,32,48]⟩,⟨[r0,r2,r3,r4,r11,r15,r22,r38,r39,r43,r49,r59,r62,r67,r79],[11,21,57,26,5,18,3,13,72,3,14,9,12,7,36]⟩,⟨[r0,r3,r7,r9,r10,r11,r17,r18,r22,r34,r36,r37,r39,r41,r44,r62,r79,r82],[259,212,24,85,440,48,17,53,35,6,284,156,368,2144,35,140,184,12]⟩,⟨[r0,r3,r9,r15,r19,r20,r29,r38,r80,r85,r105],[5,12,4,2,12,24,4,7,12,12,36]⟩,⟨[r0,r2,r3,r9,r11,r12,r15,r20,r40,r80,r86],[1,41,49,9,5,3,4,16,20,8,13]⟩,⟨[r0,r3,r9,r11,r12,r15,r16,r18,r20,r40,r80,r106],[1,8,9,5,3,4,13,13,16,20,8,15]⟩]
private theorem H0:FQ.allOkB 262144 20 C0=true:=by decide +kernel
private noncomputable abbrev C1:List FQ.C:=[⟨[r0,r2,r3,r9,r15,r20,r36,r37,r38,r41,r60,r80],[11,4,12,4,6,24,12,4,1,88,4,12]⟩,⟨[r0,r3,r9,r15,r18,r20,r24,r36,r37,r38,r41,r61,r80],[8,8,4,2,1,20,1,8,4,1,60,4,8]⟩,⟨[r0,r3,r9,r10,r15,r20,r22,r36,r37,r38,r41,r42,r62,r80],[135,116,56,48,58,288,12,140,56,17,1036,12,48,144]⟩,⟨[r0,r3,r5,r9,r10,r15,r20,r22,r36,r37,r38,r41,r43,r58,r62,r80],[36,44,9,20,12,4,72,3,32,20,8,244,3,12,12,36]⟩,⟨[r0,r15,r20,r36,r41,r80,r83],[3,2,8,4,28,4,1]⟩,⟨[r0,r2,r3,r4,r9,r15,r20,r21,r22,r38,r43,r47,r59,r62,r80,r84],[12,15,63,15,24,32,96,20,7,12,7,12,8,48,48,4]⟩,⟨[r0,r2,r3,r4,r9,r15,r18,r20,r38,r41,r45,r59,r80,r84],[3,4,16,4,6,10,4,24,3,6,6,4,12,2]⟩,⟨[r0,r1,r3,r4,r9,r10,r11,r15,r17,r18,r20,r24,r59,r62,r77,r80],[1,8,8,11,6,8,3,4,3,13,16,5,11,20,20,8]⟩,⟨[r0,r1,r5,r9,r14,r18,r20,r22,r38,r41,r43,r46,r49,r70,r78,r80,r115],[1,6,3,2,2,2,8,1,1,2,1,2,2,4,4,4,4]⟩,⟨[r0,r1,r4,r11,r15,r36,r37,r38,r41,r46,r49,r66,r70,r75,r80,r116],[97,144,24,4,6,84,56,23,660,16,56,56,124,192,96,24]⟩,⟨[r0,r1,r4,r11,r15,r38,r41,r46,r49,r67,r70,r75,r80,r116],[11,54,23,5,18,13,6,6,14,7,36,72,36,9]⟩,⟨[r0,r1,r5,r9,r12,r13,r18,r20,r37,r41,r46,r70,r76,r80,r137],[1,4,3,5,1,2,7,14,2,7,5,6,10,2,3]⟩,⟨[r0,r6,r9,r20,r33,r36,r37,r41,r70,r80,r119],[7,4,4,8,1,8,4,60,4,4,2]⟩,⟨[r0,r4,r5,r6,r9,r21,r22,r33,r35,r37,r39,r41,r43,r49,r70,r91,r109,r113,r120,r129],[6,12,10,35,18,8,2,10,5,10,16,20,2,8,28,16,38,11,12,8]⟩,⟨[r0,r4,r7,r9,r13,r18,r34,r37,r41,r48,r62,r70,r76,r92,r109,r113,r129,r131,r138],[69,51,80,262,491,61,20,272,272,10,20,280,40,20,240,49,264,488,51]⟩,⟨[r0,r1,r9,r17,r36,r37,r39,r41,r46,r70,r109,r132,r159],[64,16,64,10,70,44,30,539,5,48,78,30,16]⟩,⟨[r0,r9,r13,r31,r36,r37,r39,r41,r70,r105,r125,r129,r139,r160],[33,8,56,10,36,28,20,270,20,52,10,20,5,22]⟩,⟨[r0,r1,r9,r11,r17,r37,r41,r46,r70,r109,r140,r160],[3,32,48,20,20,8,18,10,16,76,15,18]⟩,⟨[r0,r9,r13,r37,r38,r41,r70,r106,r109,r160],[7,12,20,12,5,12,24,8,4,2]⟩,⟨[r0,r1,r9,r11,r15,r18,r32,r41,r46,r70,r76,r80,r109,r126,r132],[1,34,14,16,4,6,7,10,3,8,6,8,16,7,8]⟩,⟨[r0,r7,r9,r12,r13,r17,r34,r36,r39,r41,r46,r70,r109,r114,r120,r129],[35,60,452,124,136,40,15,44,120,328,20,16,692,188,30,60]⟩,⟨[r22,r43,r50,r101,r110,r173,r177],[1,1,3,4,16,4,4]⟩,⟨[r1,r4,r17,r22,r39,r43,r49,r66,r97,r101,r129,r131,r159,r174],[7,10,3,1,48,1,10,8,3,4,48,48,3,9]⟩,⟨[r0,r4,r13,r17,r22,r37,r39,r41,r43,r49,r50,r67,r70,r101,r127,r129,r131,r174],[11,352,154,18,4,66,280,11,4,40,258,16,22,16,55,390,500,58]⟩,⟨[r0,r1,r8,r21,r36,r39,r41,r46,r49,r62,r66,r70,r97,r110,r132],[1,4,2,3,1,3,8,1,2,3,2,2,2,3,3]⟩,⟨[r0,r1,r4,r21,r36,r39,r41,r46,r49,r62,r67,r70,r97,r132,r159],[14,32,12,22,16,32,121,9,12,22,6,16,44,32,20]⟩,⟨[r20,r51,r76],[1,1,1]⟩,⟨[r39,r54,r66,r110,r129,r131,r177],[2,2,1,2,2,2,2]⟩,⟨[r0,r4,r21,r39,r41,r46,r49,r54,r67,r70,r97,r101,r110,r129,r131,r159,r177],[1,26,13,98,10,10,7,19,13,8,42,13,50,90,82,38,51]⟩,⟨[r0,r1,r21,r36,r39,r41,r46,r49,r54,r62,r66,r70,r97,r110,r129,r177],[2,8,6,2,12,16,2,4,10,6,7,4,4,12,6,6]⟩,⟨[r0,r1,r9,r21,r39,r41,r66,r70,r97,r101,r128,r129,r159,r177],[1,43,4,3,16,10,8,8,13,3,10,8,9,19]⟩,⟨[r0,r1,r4,r9,r21,r39,r41,r46,r49,r67,r70,r97,r101,r128,r129,r159,r177],[5,159,16,76,31,80,50,16,24,8,40,73,31,34,40,53,15]⟩]
private theorem H1:FQ.allOkB 131072 20 C1=true:=by decide +kernel
private noncomputable abbrev C2:List FQ.C:=[⟨[r0,r1,r9,r20,r21,r36,r39,r41,r46,r49,r70,r97,r101,r110,r129,r178],[2,8,10,2,6,2,10,19,5,10,4,4,6,10,4,14]⟩,⟨[r73,r116],[1,1]⟩,⟨[r0,r1,r5,r9,r14,r21,r22,r36,r39,r41,r43,r46,r49,r70,r101,r110,r129,r143],[2,8,11,11,4,6,4,2,12,19,4,5,11,4,22,72,6,15]⟩,⟨[r0,r4,r9,r17,r21,r22,r37,r39,r41,r43,r49,r66,r70,r98,r101,r129,r131,r144],[12,48,53,12,12,5,48,220,48,5,51,35,48,96,32,268,316,43]⟩,⟨[r0,r1,r18,r36,r37,r39,r41,r46,r49,r66,r70,r110,r132],[6,8,6,6,4,6,51,5,4,4,8,2,6]⟩,⟨[r0,r1,r9,r15,r21,r37,r39,r41,r46,r49,r62,r67,r70,r74,r98,r101,r129],[66,168,168,84,278,160,96,289,129,108,262,50,368,100,400,16,48]⟩,⟨[r0,r5,r13,r18,r37,r41,r48,r70,r76,r95,r105,r110,r129,r160,r173],[1,3,17,1,4,4,4,4,8,8,3,4,4,9,3]⟩,⟨[r0,r5,r11,r20,r38,r41,r46,r70,r76,r80,r106,r110,r160,r173],[11,12,20,84,13,6,6,36,12,36,52,28,18,12]⟩,⟨[r0,r1,r4,r9,r11,r18,r32,r41,r48,r70,r76,r80,r155,r160,r171,r174],[1,44,1,18,29,3,10,10,2,8,4,8,10,4,4,1]⟩,⟨[r0,r4,r9,r13,r21,r22,r31,r37,r39,r41,r43,r49,r70,r101,r105,r129,r131,r156,r160],[8,1,4,156,4,1,20,40,8,20,1,4,24,8,115,64,80,20,68]⟩,⟨[r0,r11,r13,r21,r39,r62,r70,r105,r110,r132,r139],[1,6,10,20,8,20,8,8,12,8,7]⟩,⟨[r0,r1,r8,r37,r41,r46,r49,r66,r70,r110,r140,r160],[3,52,12,8,18,10,20,20,16,4,15,18]⟩,⟨[r0,r1,r4,r11,r38,r39,r41,r46,r49,r67,r70,r129,r140,r160,r201],[7,144,40,112,5,72,30,30,40,20,36,36,36,90,9]⟩,⟨[r4,r8,r13,r22,r43,r67,r76,r101,r105,r132,r160,r171,r202],[9,8,8,1,1,4,4,4,3,4,8,20,9]⟩,⟨[r4,r50,r106],[1,1,1]⟩,⟨[r0,r4,r6,r7,r11,r13,r18,r22,r39,r43,r62,r70,r110,r129,r163,r174],[1,7,7,7,8,14,22,5,16,5,20,8,12,8,9,2]⟩,⟨[r0,r11,r39,r41,r46,r49,r53,r54,r66,r70,r106,r110,r129,r160,r164],[1,16,16,10,10,20,8,20,20,8,52,12,8,30,13]⟩,⟨[r0,r4,r7,r11,r35,r39,r41,r46,r49,r54,r67,r70,r106,r129,r160,r164,r193],[1,6,1,9,1,12,5,3,3,3,3,6,22,6,9,3,6]⟩,⟨[r0,r4,r5,r9,r11,r39,r41,r46,r49,r70,r129,r160,r164,r171,r174,r194],[1,112,88,44,104,16,10,10,44,8,8,30,13,76,24,164]⟩,⟨[r0,r1,r4,r9,r11,r21,r22,r38,r39,r41,r43,r46,r49,r70,r101,r129,r160,r172],[2,13,1,12,20,4,1,2,16,4,1,4,12,8,8,8,4,16]⟩,⟨[r0,r1,r9,r11,r15,r18,r21,r39,r41,r46,r49,r70,r96,r101,r110,r129],[1,13,18,20,4,2,11,16,10,10,18,8,25,11,20,8]⟩,⟨[r0,r1,r5,r9,r15,r20,r36,r37,r38,r41,r46,r70,r123,r130,r203],[18,22,6,10,2,42,16,10,4,125,3,22,3,21,6]⟩,⟨[r20,r68,r76],[1,1,1]⟩,⟨[r73,r204],[1,1]⟩,⟨[r0,r9,r13,r18,r36,r37,r41,r48,r70,r99,r105,r139,r191],[4,2,8,2,4,4,32,2,4,2,6,1,1]⟩,⟨[r0,r1,r9,r11,r13,r18,r37,r41,r46,r49,r70,r109,r192],[3,22,18,12,2,10,8,18,10,10,16,16,5]⟩,⟨[r89,r97,r100],[1,1,1]⟩,⟨[r0,r9,r12,r13,r18,r20,r39,r41,r46,r48,r70,r105,r139,r181],[1,18,12,46,38,8,8,10,10,18,8,74,16,9]⟩,⟨[r0,r1,r9,r13,r18,r20,r39,r41,r46,r49,r70,r90,r109,r182],[1,34,14,2,6,8,8,10,10,14,8,20,16,7]⟩,⟨[r0,r18,r20,r36,r37,r39,r41,r46,r49,r66,r70,r97,r106,r211],[14,4,14,16,6,14,123,5,6,6,10,6,16,2]⟩,⟨[r0,r4,r20,r36,r38,r39,r41,r46,r49,r67,r70,r97,r106,r211],[37,16,72,36,11,72,264,12,16,8,36,54,106,34]⟩,⟨[r0,r9,r13,r37,r38,r41,r70,r106,r109,r212],[7,12,18,12,5,12,24,6,4,2]⟩]
private theorem H2:FQ.allOkB 65536 20 C2=true:=by decide +kernel
private noncomputable abbrev C3:List FQ.C:=[⟨[r0,r13,r18,r21,r37,r39,r41,r48,r62,r70,r99,r105,r110,r139,r219],[17,178,40,124,40,32,40,40,140,96,18,128,60,63,16]⟩,⟨[r0,r1,r9,r11,r13,r18,r20,r21,r37,r41,r46,r49,r70,r110,r220],[1,5,7,7,2,5,4,2,2,7,5,5,6,2,2]⟩,⟨[r0,r13,r18,r20,r39,r41,r46,r70,r100,r105,r110,r139],[1,10,20,8,8,10,10,8,6,8,12,7]⟩,⟨[r0,r5,r7,r11,r13,r34,r38,r39,r48,r54,r62,r69,r70,r106,r110,r139,r149],[1,2,16,6,2,4,1,8,2,2,4,2,4,28,4,2,4]⟩,⟨[r0,r5,r6,r9,r20,r22,r33,r35,r41,r43,r49,r62,r70,r74,r89,r150],[1,6,23,3,12,3,6,1,2,3,3,6,6,9,6,6]⟩,⟨[r0,r13,r20,r38,r39,r70,r90,r106,r110,r139],[4,4,12,5,12,12,4,8,8,3]⟩,⟨[r0,r1,r5,r9,r17,r37,r41,r46,r69,r70,r97,r109,r140],[3,34,2,44,18,8,18,10,2,16,18,72,15]⟩,⟨[r0,r1,r18,r20,r36,r39,r41,r46,r49,r66,r70,r97,r140,r235],[10,28,8,32,12,8,94,10,12,6,8,20,2,3]⟩,⟨[r0,r4,r13,r18,r24,r37,r39,r41,r50,r66,r70,r131,r236],[1,4,8,1,1,4,4,4,4,2,4,12,2]⟩,⟨[r0,r1,r20,r36,r39,r41,r46,r49,r54,r66,r70,r97,r110,r140],[11,26,18,14,18,103,5,10,10,10,4,22,6,3]⟩,⟨[r0,r1,r17,r36,r39,r41,r46,r49,r66,r70,r97,r110,r132,r231],[60,68,10,78,90,561,15,20,20,12,56,90,90,14]⟩,⟨[r0,r1,r8,r37,r41,r46,r49,r66,r70,r97,r140,r227,r232],[3,52,12,8,18,10,20,20,16,36,15,17,9]⟩,⟨[r0,r1,r8,r20,r21,r36,r39,r41,r46,r49,r62,r66,r70,r97,r228],[4,16,8,12,12,4,12,32,4,8,12,8,8,8,3]⟩,⟨[r0,r9,r13,r37,r41,r70,r89,r105,r140,r165,r189,r237],[1,4,4,4,4,4,2,4,1,4,4,2]⟩,⟨[r0,r1,r20,r21,r38,r41,r46,r49,r62,r70,r97,r103,r235],[1,6,8,2,1,1,1,2,2,4,2,2,1]⟩,⟨[r0,r1,r4,r11,r18,r32,r39,r41,r48,r67,r70,r97,r103,r140,r165,r195],[1,34,6,16,1,10,8,10,4,3,8,8,10,2,12,10]⟩,⟨[r2,r8,r23,r31,r37,r39,r46,r49,r89,r105,r165,r196,r236],[2,8,3,6,2,2,1,2,6,28,2,6,2]⟩,⟨[r0,r1,r9,r11,r18,r32,r41,r48,r67,r70,r74,r97,r165,r195,r235],[1,38,14,12,1,10,10,4,1,8,2,2,4,10,2]⟩,⟨[r20,r21,r23,r31,r46,r49,r62,r89,r97,r104,r105,r196],[4,2,1,2,1,2,2,2,2,2,6,2]⟩,⟨[r4,r11,r39,r48,r67,r104,r105,r165,r190,r236],[4,6,12,2,2,6,14,12,4,3]⟩,⟨[r0,r4,r7,r11,r20,r35,r39,r41,r46,r49,r67,r70,r97,r106,r140],[19,48,22,48,108,22,108,80,36,48,24,108,108,238,27]⟩,⟨[r0,r1,r4,r20,r39,r41,r46,r49,r67,r70,r74,r97,r140,r175],[2,56,5,16,16,20,20,18,9,16,13,21,13,12]⟩,⟨[r0,r1,r13,r18,r20,r39,r41,r46,r49,r67,r70,r74,r90,r176],[3,32,28,25,24,24,30,30,14,7,24,14,26,8]⟩,⟨[r0,r1,r4,r8,r38,r39,r41,r46,r49,r67,r70,r97,r140,r166,r251],[1,14,4,2,1,4,2,2,2,2,4,6,2,4,1]⟩,⟨[r0,r1,r4,r11,r38,r39,r41,r46,r49,r67,r70,r97,r166,r253],[11,96,8,14,13,36,6,6,8,4,36,18,60,12]⟩,⟨[r0,r1,r9,r11,r38,r39,r41,r46,r49,r70,r97,r140,r252,r254],[11,112,28,46,12,40,14,14,28,40,42,11,14,20]⟩,⟨[r0,r1,r11,r20,r38,r41,r46,r49,r67,r69,r70,r97,r140,r238],[22,120,16,76,25,20,20,16,8,16,76,60,11,38]⟩,⟨[r0,r1,r9,r17,r20,r37,r39,r41,r46,r49,r66,r70,r74,r98,r107],[1,11,2,1,2,2,2,7,5,2,2,6,7,9,7]⟩,⟨[r50,r108],[1,1]⟩,⟨[r0,r9,r12,r17,r37,r39,r41,r46,r70,r98,r205,r225,r243],[23,254,30,40,84,102,104,20,100,254,47,85,34]⟩,⟨[r0,r5,r9,r12,r20,r21,r39,r41,r46,r62,r70,r74,r98,r206,r223],[2,22,18,6,16,18,16,11,11,18,16,22,40,14,18]⟩,⟨[r0,r1,r12,r14,r36,r39,r41,r46,r49,r54,r66,r70,r223,r244],[40,79,3,11,52,60,374,10,20,11,20,8,15,30]⟩]
private theorem H3:FQ.allOkB 65536 20 C3=true:=by decide +kernel
private noncomputable abbrev C4:List FQ.C:=[⟨[r0,r1,r14,r18,r20,r38,r39,r41,r46,r49,r54,r66,r70,r226],[1,6,2,2,4,1,2,2,2,2,2,2,4,1]⟩,⟨[r0,r1,r9,r18,r36,r37,r41,r46,r49,r66,r70,r98,r224],[7,7,7,15,4,12,50,10,5,5,20,7,3]⟩,⟨[r0,r1,r6,r9,r18,r20,r33,r37,r39,r41,r46,r49,r67,r70,r74,r98,r117],[4,4,8,10,20,2,2,10,2,25,15,4,2,22,4,18,4]⟩,⟨[r0,r1,r9,r15,r18,r20,r38,r41,r46,r49,r70,r98,r249],[1,6,2,4,2,4,1,2,2,2,4,2,1]⟩,⟨[r0,r1,r9,r18,r37,r39,r41,r46,r49,r67,r70,r74,r89,r98,r250],[3,4,4,9,8,8,18,10,2,3,16,6,2,16,2]⟩,⟨[r0,r1,r7,r18,r20,r34,r39,r41,r46,r49,r67,r70,r74,r90,r98,r118],[1,24,8,5,8,2,8,10,10,6,3,8,6,10,12,4]⟩,⟨[r0,r1,r8,r20,r21,r38,r41,r46,r49,r62,r66,r70,r80,r97,r102],[3,18,6,24,6,3,1,1,2,10,4,12,12,6,4]⟩,⟨[r0,r1,r5,r12,r14,r20,r21,r36,r41,r46,r48,r62,r70,r76,r80,r102,r143],[26,152,64,6,64,472,138,20,163,23,18,174,88,256,108,36,64]⟩,⟨[r73,r144],[1,1]⟩,⟨[r0,r1,r17,r20,r37,r39,r41,r46,r49,r50,r62,r66,r70,r74,r98,r102,r144],[12,174,12,42,18,42,89,71,34,96,8,38,78,102,108,8,6]⟩,⟨[r0,r1,r14,r18,r20,r38,r39,r41,r46,r49,r54,r62,r66,r70,r74,r102,r144],[3,21,3,3,12,3,12,4,4,5,9,4,7,12,3,4,3]⟩,⟨[r0,r1,r9,r18,r20,r21,r22,r37,r41,r43,r48,r62,r67,r70,r76,r80,r102,r173],[9,60,4,41,172,40,16,12,12,16,2,120,3,60,100,36,16,22]⟩,⟨[r0,r1,r8,r18,r20,r24,r37,r41,r48,r50,r62,r70,r76,r80,r102,r157,r177],[3,20,66,27,204,3,4,4,70,46,40,20,180,12,40,46,112]⟩,⟨[r0,r1,r5,r18,r20,r24,r37,r41,r48,r54,r62,r70,r76,r80,r102,r157,r177],[3,20,46,27,204,3,4,4,70,66,40,20,180,12,40,46,112]⟩,⟨[r0,r1,r4,r8,r14,r18,r20,r24,r39,r48,r62,r66,r70,r102,r158,r177],[1,14,2,58,4,13,8,1,8,10,20,24,8,20,2,52]⟩,⟨[r4,r8,r39,r67,r111,r129,r131,r158,r177],[3,2,8,1,3,8,8,1,1]⟩,⟨[r0,r1,r4,r14,r15,r37,r38,r39,r41,r46,r49,r62,r67,r70,r80,r102,r132],[31,126,16,8,28,6,35,54,15,9,10,12,8,102,36,12,126]⟩,⟨[r0,r1,r4,r14,r15,r20,r37,r38,r39,r41,r46,r49,r62,r67,r70,r102,r130],[31,126,16,8,28,126,6,35,54,15,9,10,12,8,102,12,36]⟩,⟨[r11,r13,r21,r105,r133,r177],[1,2,1,3,1,1]⟩,⟨[r0,r1,r9,r15,r20,r38,r41,r46,r49,r62,r70,r80,r112,r134,r177],[1,12,2,6,8,1,1,1,2,2,4,4,8,2,2]⟩,⟨[r0,r4,r7,r9,r11,r15,r20,r22,r35,r39,r41,r43,r49,r62,r70,r80,r102,r106,r112],[40,15,52,60,36,108,384,15,52,48,104,15,60,72,216,168,12,379,132]⟩,⟨[r73,r174],[1,1]⟩,⟨[r0,r1,r4,r7,r18,r34,r39,r62,r70,r97,r102,r117,r129,r131,r174,r178,r187],[1,32,12,4,12,1,44,20,8,4,20,32,36,28,12,20,34]⟩,⟨[r1,r4,r8,r39,r49,r66,r129,r131,r174],[1,1,1,4,1,1,4,4,1]⟩,⟨[r0,r1,r4,r6,r20,r21,r33,r39,r41,r46,r49,r62,r67,r70,r80,r97,r117,r188],[3,8,8,36,44,48,9,4,6,6,8,48,4,24,20,12,8,10]⟩,⟨[r0,r1,r9,r33,r35,r39,r41,r46,r49,r62,r70,r80,r97,r102,r117,r132,r178],[3,20,2,1,4,4,9,1,2,2,16,12,8,2,2,28,6]⟩,⟨[r0,r1,r7,r9,r18,r20,r35,r41,r46,r49,r70,r97,r130,r178],[1,10,1,3,3,12,1,5,3,3,6,3,6,6]⟩,⟨[r0,r1,r7,r9,r18,r20,r34,r41,r46,r49,r70,r80,r97,r123,r145,r178],[1,20,4,8,12,20,1,10,10,8,8,10,4,2,1,16]⟩,⟨[r0,r1,r9,r11,r20,r34,r35,r41,r46,r49,r70,r80,r93,r97,r178,r217],[2,36,12,18,24,6,2,10,6,12,12,12,26,6,12,3]⟩,⟨[r0,r6,r20,r21,r33,r35,r41,r62,r70,r80,r89,r97,r178,r218],[2,22,24,12,6,2,4,12,12,12,18,24,12,3]⟩,⟨[r0,r1,r20,r34,r35,r41,r46,r49,r66,r70,r80,r90,r93,r118,r178],[1,18,12,3,1,5,3,6,3,6,6,3,13,6,6]⟩,⟨[r0,r1,r4,r13,r20,r34,r35,r39,r41,r46,r49,r67,r70,r90,r93,r118],[19,216,48,48,108,27,22,108,80,36,48,24,108,102,130,54]⟩]
private theorem H4:FQ.allOkB 32768 20 C4=true:=by decide +kernel
private noncomputable abbrev C5:List FQ.C:=[⟨[r0,r1,r4,r7,r18,r20,r34,r41,r46,r49,r66,r70,r80,r97,r118,r146,r174,r178],[4,84,4,16,48,64,4,40,40,36,18,32,32,16,14,3,4,36]⟩,⟨[r0,r1,r5,r18,r20,r33,r41,r46,r70,r80,r89,r94,r97,r123,r146,r183],[1,4,4,16,36,3,10,10,8,18,4,12,8,10,3,4]⟩,⟨[r0,r1,r13,r20,r21,r33,r39,r41,r46,r49,r62,r67,r70,r74,r80,r90,r94,r146],[1,8,4,12,10,1,4,5,5,4,10,2,8,4,4,4,4,1]⟩,⟨[r0,r1,r7,r11,r13,r20,r21,r34,r39,r62,r70,r74,r146,r184,r209],[1,2,16,17,27,8,20,4,8,20,8,3,3,3,7]⟩,⟨[r0,r1,r7,r9,r20,r34,r41,r46,r49,r70,r76,r80,r89,r97,r178,r187,r210],[1,56,4,20,20,1,10,10,20,8,4,8,12,40,40,14,6]⟩,⟨[r0,r1,r4,r11,r20,r33,r38,r39,r41,r46,r49,r67,r70,r80,r94,r97,r188],[23,72,8,8,108,9,28,36,6,6,8,4,72,36,36,36,18]⟩,⟨[r0,r1,r9,r13,r20,r21,r39,r41,r46,r49,r62,r67,r70,r74,r90,r178,r184],[1,12,2,6,8,8,8,6,6,6,8,2,8,5,5,4,1]⟩,⟨[r0,r1,r14,r18,r20,r38,r39,r41,r46,r49,r62,r66,r70,r74,r102,r174,r178],[6,42,6,6,24,6,24,11,11,16,2,8,24,6,2,6,18]⟩,⟨[r0,r1,r9,r18,r20,r37,r41,r46,r49,r67,r70,r76,r98,r157],[3,4,8,15,8,8,18,10,2,1,16,8,12,2]⟩,⟨[r0,r1,r21,r37,r39,r41,r46,r49,r62,r67,r70,r74,r95,r98,r129,r131,r158],[14,40,22,32,128,81,49,20,22,26,80,64,64,104,112,96,12]⟩,⟨[r0,r1,r9,r14,r21,r38,r41,r46,r49,r62,r70,r80,r132,r178],[1,6,2,2,2,1,1,1,2,2,4,4,8,4]⟩,⟨[r0,r1,r9,r14,r20,r21,r38,r41,r46,r49,r62,r70,r130,r178],[1,6,2,2,8,2,1,1,1,2,2,4,4,4]⟩,⟨[r0,r1,r9,r15,r18,r20,r41,r46,r49,r67,r70,r74,r80,r96,r98],[1,12,4,10,11,16,10,10,6,1,8,2,8,8,8]⟩,⟨[r0,r1,r9,r11,r20,r26,r29,r30,r41,r46,r49,r66,r70,r76,r124],[30,163,66,22,240,3,94,26,40,40,80,80,188,240,240]⟩,⟨[r0,r1,r4,r7,r9,r11,r15,r20,r30,r35,r41,r46,r49,r67,r70,r76,r124],[35,275,60,5,54,6,108,270,27,5,55,45,60,30,216,270,270]⟩,⟨[r4,r59,r71],[1,1,1]⟩,⟨[r0,r1,r5,r9,r14,r20,r21,r22,r38,r41,r43,r46,r49,r55,r78,r80,r115],[2,12,7,4,4,16,4,1,2,4,1,4,4,8,8,8,8]⟩,⟨[r0,r1,r4,r11,r15,r36,r37,r38,r41,r46,r49,r55,r66,r75,r80,r116],[97,144,24,4,6,84,56,23,660,16,56,124,56,192,96,24]⟩,⟨[r0,r1,r4,r11,r15,r38,r41,r46,r49,r55,r67,r75,r80,r116],[11,54,23,5,18,13,6,6,14,36,7,72,36,9]⟩,⟨[r0,r1,r5,r9,r12,r13,r18,r20,r22,r37,r41,r43,r55,r62,r76,r80,r137],[2,8,1,10,2,4,14,28,5,4,4,5,12,20,20,4,6]⟩,⟨[r0,r1,r4,r11,r15,r36,r37,r38,r41,r46,r49,r55,r66,r75,r80,r138],[97,144,24,4,6,84,56,23,660,16,56,124,56,192,96,24]⟩,⟨[r0,r1,r4,r11,r15,r38,r41,r46,r49,r55,r67,r75,r80,r138],[11,54,23,5,18,13,6,6,14,36,7,72,36,9]⟩,⟨[r0,r9,r12,r13,r36,r37,r41,r46,r48,r55,r72,r76,r131,r147,r177],[86,138,10,134,76,114,651,5,6,118,16,22,46,34,12]⟩,⟨[r0,r1,r4,r9,r13,r21,r36,r37,r39,r41,r46,r49,r55,r62,r138,r147,r178],[10,15,7,19,4,6,10,8,12,80,2,11,12,6,7,6,22]⟩,⟨[r0,r1,r5,r9,r36,r37,r41,r46,r48,r55,r62,r76,r80,r132,r147,r157,r239],[384,208,98,194,432,224,3282,34,30,256,12,140,269,620,29,98,12]⟩,⟨[r0,r1,r9,r11,r21,r22,r37,r41,r43,r46,r49,r55,r62,r80,r132,r147,r157,r240],[6,46,48,58,54,2,8,25,2,17,40,40,46,34,48,10,2,16]⟩,⟨[r0,r1,r9,r17,r36,r37,r39,r41,r46,r55,r80,r132,r147,r159],[128,32,128,20,140,88,60,1078,10,96,39,60,39,32]⟩,⟨[r0,r5,r9,r13,r22,r31,r36,r37,r41,r43,r55,r62,r76,r105,r125,r147,r160,r183],[498,15,388,796,5,70,496,528,3930,5,480,20,20,312,70,80,212,20]⟩,⟨[r0,r5,r9,r11,r17,r41,r46,r55,r72,r76,r80,r106,r132,r160,r183],[1,4,6,19,3,10,10,8,13,8,8,36,24,17,4]⟩,⟨[r0,r4,r6,r9,r13,r18,r33,r36,r37,r39,r41,r55,r105,r117,r147,r160,r184],[19,1,8,16,13,1,2,20,16,8,156,16,2,4,4,1,1]⟩,⟨[r0,r1,r4,r7,r11,r13,r34,r36,r37,r39,r41,r46,r49,r55,r66,r118,r147,r184],[257,1656,8,868,180,336,217,220,308,64,1998,150,308,428,308,434,32,8]⟩,⟨[r0,r1,r9,r11,r13,r36,r37,r39,r41,r46,r49,r55,r67,r69,r147,r184],[230,40,190,24,134,242,190,120,1894,10,8,198,4,23,60,15]⟩]
private theorem H5:FQ.allOkB 524288 20 C5=true:=by decide +kernel
private noncomputable abbrev C6:List FQ.C:=[⟨[r0,r4,r9,r11,r17,r22,r39,r43,r55,r62,r72,r80,r106,r132,r147,r160],[1,5,14,23,7,5,8,5,8,20,13,4,37,8,4,17]⟩,⟨[r0,r1,r4,r9,r11,r15,r18,r21,r32,r41,r55,r62,r76,r80,r126,r147,r158],[1,42,2,18,22,4,2,2,9,9,8,2,2,14,9,6,2]⟩,⟨[r0,r6,r20,r33,r36,r41,r80,r81,r97],[3,4,8,1,4,28,4,2,4]⟩,⟨[r0,r1,r5,r20,r21,r34,r41,r46,r55,r62,r76,r80,r82,r93,r97,r143,r148],[1,16,8,36,12,1,4,4,8,12,20,5,2,4,4,8,3]⟩,⟨[r0,r1,r5,r20,r21,r33,r36,r41,r46,r55,r62,r80,r94,r97,r143,r148,r207],[19,16,8,64,12,5,24,172,4,8,12,29,20,28,8,3,5]⟩,⟨[r0,r1,r5,r7,r20,r21,r34,r41,r46,r55,r62,r76,r80,r97,r143,r148,r208],[1,20,8,4,40,12,1,4,4,8,12,24,5,4,8,3,1]⟩,⟨[r0,r5,r9,r12,r18,r37,r41,r48,r55,r76,r98,r105,r129,r143,r261],[1,3,3,1,1,4,4,4,4,8,8,4,4,3,8]⟩,⟨[r0,r1,r9,r14,r18,r20,r38,r41,r46,r49,r55,r80,r262],[1,6,2,2,2,8,1,2,2,2,4,4,4]⟩,⟨[r0,r5,r9,r14,r17,r20,r22,r43,r55,r62,r72,r76,r80,r106,r143,r148],[1,1,2,17,1,32,5,5,8,20,13,16,6,38,6,2]⟩,⟨[r0,r1,r5,r14,r15,r20,r36,r41,r46,r55,r76,r130,r143,r148],[40,52,20,44,12,140,52,374,10,8,20,57,20,3]⟩,⟨[r0,r5,r9,r13,r22,r37,r41,r43,r48,r55,r62,r72,r76,r95,r99,r129,r148,r173],[40,101,18,256,5,156,156,5,138,164,20,52,296,276,316,181,33,106]⟩,⟨[r0,r5,r9,r13,r22,r37,r41,r43,r48,r55,r62,r72,r76,r100,r129,r148,r173,r257],[40,101,18,256,5,156,156,5,138,164,20,52,296,236,181,33,106,276]⟩,⟨[r0,r1,r8,r17,r21,r36,r39,r41,r46,r49,r55,r66,r74,r129,r131,r144,r161],[6,76,40,4,38,2,80,59,45,86,36,67,20,42,4,20,38]⟩,⟨[r0,r6,r13,r21,r33,r39,r41,r46,r49,r55,r62,r67,r72,r74,r129,r131,r144,r207],[2,64,20,6,16,96,17,17,12,16,6,6,4,32,80,64,20,16]⟩,⟨[r0,r1,r12,r24,r39,r48,r55,r62,r72,r74,r129,r131,r144,r148,r162,r258],[32,844,6,126,1884,18,256,640,144,272,1727,1372,272,99,640,100]⟩,⟨[r0,r1,r5,r9,r12,r18,r41,r46,r55,r74,r76,r80,r132,r148,r173],[1,16,11,3,1,9,10,10,8,4,20,6,36,2,7]⟩,⟨[r0,r1,r5,r9,r20,r34,r41,r46,r49,r55,r76,r80,r93,r97,r173,r208,r258],[1,52,14,6,76,13,10,10,6,8,60,8,52,4,14,13,12]⟩,⟨[r0,r1,r5,r9,r20,r22,r34,r37,r41,r43,r48,r55,r62,r76,r93,r95,r98,r129,r173,r208],[7,52,21,18,76,5,19,24,24,5,6,32,20,108,76,12,44,16,26,19]⟩,⟨[r0,r1,r7,r13,r20,r34,r37,r41,r48,r50,r55,r76,r129,r148,r173,r177,r208],[1,4,4,8,4,1,4,4,4,4,4,12,5,1,4,8,1]⟩,⟨[r5,r48,r54,r66,r129,r148,r173,r177],[1,1,3,1,1,1,1,4]⟩,⟨[r0,r7,r18,r33,r37,r39,r41,r46,r48,r54,r55,r67,r94,r117,r129,r148,r173,r177],[6,68,81,27,8,48,48,40,34,48,40,11,176,54,51,27,22,112]⟩,⟨[r0,r1,r5,r7,r9,r13,r34,r37,r41,r48,r55,r76,r118,r129,r173,r177],[1,4,2,4,2,8,1,4,4,2,4,8,2,4,2,4]⟩,⟨[r0,r5,r7,r9,r21,r37,r41,r46,r48,r55,r62,r76,r89,r94,r95,r100,r129,r173],[14,14,10,36,38,48,49,1,12,64,38,64,88,10,24,50,32,14]⟩,⟨[r0,r1,r4,r7,r20,r21,r34,r39,r41,r46,r49,r55,r62,r66,r97,r129,r144,r178,r208],[1,24,4,4,4,12,1,12,4,4,12,8,12,6,4,4,4,12,1]⟩,⟨[r0,r1,r9,r20,r21,r41,r46,r49,r55,r62,r67,r76,r80,r97,r173,r178],[6,72,32,128,78,21,21,36,48,78,2,32,48,24,4,64]⟩,⟨[r0,r1,r7,r9,r18,r34,r37,r41,r46,r49,r55,r66,r74,r98,r144,r178,r208],[3,29,12,3,11,3,8,18,10,9,16,7,1,13,1,4,3]⟩,⟨[r0,r1,r18,r39,r41,r46,r49,r55,r67,r74,r90,r98,r129,r144],[1,12,5,16,10,10,6,8,3,8,8,12,8,2]⟩,⟨[r0,r1,r5,r9,r15,r20,r36,r37,r38,r41,r46,r55,r76,r130,r173],[18,22,6,10,2,42,16,10,4,125,3,22,6,18,6]⟩,⟨[r0,r1,r9,r11,r37,r41,r48,r55,r66,r72,r89,r95,r131,r185],[1,15,1,2,4,4,1,4,1,1,7,4,8,4]⟩,⟨[r0,r1,r9,r11,r37,r41,r48,r55,r67,r72,r76,r89,r95,r131,r157,r185],[3,42,4,5,12,12,6,12,1,3,4,21,16,20,2,12]⟩,⟨[r0,r1,r4,r9,r11,r18,r37,r39,r41,r55,r89,r131,r158,r185,r245],[1,26,1,4,7,1,4,4,4,4,8,12,1,7,1]⟩,⟨[r0,r1,r9,r18,r20,r37,r41,r48,r50,r55,r76,r89,r95,r183,r185,r246],[4,64,2,4,8,16,16,14,10,16,40,32,28,10,19,3]⟩]
private theorem H6:FQ.allOkB 131072 20 C6=true:=by decide +kernel
private noncomputable abbrev C7:List FQ.C:=[⟨[r0,r1,r18,r37,r41,r48,r54,r55,r66,r89,r95,r131,r185,r246],[4,64,4,16,16,4,8,16,10,32,28,32,19,3]⟩,⟨[r0,r1,r18,r37,r41,r48,r54,r55,r67,r76,r89,r95,r131,r183,r185,r246],[7,92,7,28,28,22,4,28,5,20,56,64,36,10,32,4]⟩,⟨[r0,r1,r4,r11,r18,r37,r39,r41,r55,r66,r89,r95,r131,r184,r185],[1,30,1,3,1,4,4,4,4,2,8,4,12,1,8]⟩,⟨[r0,r1,r4,r11,r21,r22,r37,r39,r41,r43,r49,r55,r67,r89,r131,r184,r185,r255],[12,1909,157,88,12,5,48,432,48,5,40,48,44,96,528,64,480,32]⟩,⟨[r0,r1,r4,r8,r18,r39,r48,r55,r62,r67,r89,r95,r97,r131,r185,r256],[1,280,42,76,13,80,34,8,20,21,70,212,74,64,72,20]⟩,⟨[r0,r1,r4,r18,r37,r39,r41,r48,r55,r67,r89,r95,r98,r131,r185],[1,28,2,1,4,4,4,2,4,1,6,8,2,12,8]⟩,⟨[r0,r6,r9,r18,r33,r37,r39,r41,r46,r55,r80,r89,r117,r132,r148,r185],[5,44,12,40,11,12,4,32,20,28,1,16,22,4,3,4]⟩,⟨[r50,r132,r167],[1,1,1]⟩,⟨[r0,r1,r5,r7,r15,r18,r34,r41,r46,r55,r76,r80,r118,r132,r148,r157],[1,48,12,20,4,8,5,10,10,8,40,5,10,56,3,12]⟩,⟨[r0,r1,r5,r9,r11,r15,r21,r32,r41,r46,r55,r62,r76,r80,r132,r183,r197],[1,22,4,6,4,4,10,3,5,2,8,10,14,8,24,4,3]⟩,⟨[r0,r1,r5,r18,r31,r37,r41,r54,r55,r89,r148,r158,r167,r185,r198],[9,172,84,2,35,50,15,20,22,114,12,2,86,90,35]⟩,⟨[r0,r1,r9,r21,r37,r41,r46,r55,r62,r76,r80,r89,r132,r148,r168,r183],[6,38,10,48,10,21,11,38,48,70,10,6,84,8,22,22]⟩,⟨[r0,r1,r38,r41,r46,r50,r55,r74,r76,r80,r132,r169,r199],[1,8,1,2,2,4,4,2,4,4,16,2,4]⟩,⟨[r0,r1,r38,r41,r46,r55,r74,r76,r80,r107,r132,r169,r199],[1,8,1,2,2,4,2,4,4,4,16,2,4]⟩,⟨[r0,r1,r38,r39,r41,r46,r49,r54,r55,r66,r74,r184,r185,r199],[1,40,1,12,2,2,4,4,4,4,2,2,8,4]⟩,⟨[r0,r1,r11,r15,r38,r39,r41,r46,r49,r55,r67,r108,r184,r185],[11,175,5,18,13,72,6,6,14,36,7,23,9,36]⟩,⟨[r0,r1,r8,r18,r37,r39,r41,r48,r55,r62,r72,r74,r89,r141,r170,r185,r199],[5,480,22,20,8,120,8,30,32,60,10,11,5,60,11,104,88]⟩,⟨[r0,r1,r11,r21,r37,r38,r41,r46,r49,r55,r66,r80,r89,r132,r142],[7,24,4,12,8,5,18,10,20,28,14,12,6,24,12]⟩,⟨[r0,r1,r4,r9,r11,r15,r21,r38,r39,r41,r46,r49,r55,r67,r80,r132,r142],[17,78,20,6,2,30,12,19,48,18,18,26,60,10,12,72,12]⟩,⟨[r1,r4,r22,r43,r49,r66,r76,r161,r200],[1,1,1,1,4,2,4,4,4]⟩,⟨[r1,r4,r9,r11,r22,r43,r49,r67,r76,r161,r200,r215],[1,7,14,6,3,3,10,2,12,12,12,8]⟩,⟨[r0,r1,r4,r11,r15,r22,r38,r41,r43,r46,r49,r55,r67,r76,r80,r161,r200,r216],[77,360,224,116,126,72,91,42,72,42,296,252,76,36,252,288,540,144]⟩,⟨[r0,r1,r11,r18,r37,r38,r39,r41,r48,r55,r62,r89,r148,r162,r185],[13,184,4,12,12,11,48,12,12,48,24,6,11,24,35]⟩,⟨[r1,r4,r8,r39,r49,r66,r131,r174,r185],[17,1,1,4,1,1,4,1,4]⟩,⟨[r0,r1,r21,r36,r37,r39,r41,r46,r49,r55,r62,r66,r132,r148,r185],[12,20,12,12,8,12,96,4,8,16,12,8,12,1,1]⟩,⟨[r0,r1,r4,r18,r39,r41,r46,r49,r55,r67,r90,r131,r174,r175,r185],[1,244,28,13,64,10,10,14,8,7,4,48,14,16,56]⟩,⟨[r0,r1,r4,r13,r18,r20,r39,r41,r46,r49,r55,r67,r90,r176],[3,32,14,14,39,24,24,30,30,14,24,7,26,8]⟩,⟨[r0,r1,r4,r13,r18,r39,r41,r46,r49,r55,r67,r90,r132,r148,r185],[3,40,14,6,39,24,30,30,14,24,7,18,24,2,2]⟩,⟨[r0,r6,r20,r33,r36,r41,r97,r233],[3,4,8,1,4,28,4,1]⟩,⟨[r0,r9,r13,r34,r37,r41,r55,r93,r109,r131,r234],[1,4,8,1,4,4,4,4,4,8,1]⟩,⟨[r0,r13,r34,r37,r41,r55,r93,r103,r131,r227,r234],[1,8,1,4,4,4,4,4,8,1,1]⟩,⟨[r0,r1,r8,r20,r21,r34,r39,r41,r46,r49,r55,r62,r66,r93,r97,r228,r234],[1,16,8,4,12,1,12,4,4,8,8,12,8,4,4,3,1]⟩]
private theorem H7:FQ.allOkB 131072 20 C7=true:=by decide +kernel
private noncomputable abbrev C8:List FQ.C:=[⟨[r0,r1,r20,r21,r34,r39,r41,r46,r49,r55,r62,r66,r93,r97,r104,r110,r234],[1,16,4,12,1,12,4,4,8,8,12,8,4,4,8,12,1]⟩,⟨[r0,r6,r33,r36,r39,r41,r97,r132,r207],[3,4,1,4,4,28,4,4,1]⟩,⟨[r0,r20,r33,r36,r39,r41,r94,r97,r207],[3,4,1,4,4,28,4,4,1]⟩,⟨[r0,r1,r9,r12,r20,r37,r39,r41,r46,r49,r55,r66,r74,r98,r107],[1,11,2,1,2,2,2,7,5,3,6,3,7,9,7]⟩,⟨[r0,r9,r12,r14,r20,r37,r41,r55,r105,r179,r205,r247],[1,10,2,2,4,4,4,4,2,12,1,2]⟩,⟨[r0,r1,r18,r20,r36,r39,r41,r46,r49,r54,r55,r66,r98,r180],[2,8,6,6,2,6,19,5,4,4,4,4,2,6]⟩,⟨[r0,r1,r14,r36,r37,r39,r41,r46,r49,r54,r55,r66,r205,r248],[34,52,8,40,12,18,302,10,20,8,20,20,6,9]⟩,⟨[r0,r1,r9,r18,r22,r37,r38,r41,r43,r55,r62,r74,r98,r206],[2,1,4,3,1,4,1,4,1,8,4,1,5,1]⟩,⟨[r0,r9,r14,r17,r20,r37,r39,r41,r46,r49,r55,r66,r72,r106],[1,2,5,1,2,2,2,7,5,2,6,2,7,18]⟩,⟨[r0,r1,r11,r13,r30,r34,r37,r41,r46,r49,r55,r66,r72,r93,r208],[15,144,18,46,2,29,40,70,30,44,76,44,16,116,29]⟩,⟨[r7,r9,r12,r13,r34,r48,r72,r94,r117,r135,r221],[6,2,2,6,1,4,4,2,4,5,2]⟩,⟨[r0,r9,r12,r17,r33,r37,r41,r46,r55,r94,r97,r109,r136,r208],[3,144,32,20,17,8,18,10,16,68,52,204,32,15]⟩,⟨[r0,r1,r7,r20,r33,r38,r41,r46,r49,r55,r66,r97,r103,r208,r229,r263],[5,36,16,32,1,6,2,2,4,16,4,8,12,3,5,4]⟩,⟨[r0,r1,r7,r12,r13,r34,r37,r41,r55,r103,r131,r136,r264],[2,2,4,2,14,1,8,8,8,6,16,1,2]⟩,⟨[r0,r1,r8,r20,r34,r39,r41,r46,r49,r55,r66,r72,r94,r97,r208,r230],[1,40,8,8,1,8,10,10,8,8,8,12,8,16,1,3]⟩,⟨[r0,r1,r7,r20,r34,r39,r41,r46,r49,r55,r66,r97,r104,r110,r136,r208],[1,80,28,8,7,8,10,10,20,8,20,16,20,12,6,13]⟩,⟨[r0,r1,r17,r38,r39,r41,r46,r49,r55,r66,r97,r132,r136,r208],[10,72,8,11,36,12,12,16,36,16,36,36,9,9]⟩,⟨[r0,r1,r7,r9,r18,r34,r36,r37,r41,r46,r49,r55,r66,r98,r208],[7,28,12,4,12,3,4,12,50,10,8,20,8,16,3]⟩,⟨[r0,r1,r9,r18,r20,r33,r37,r39,r41,r46,r49,r55,r72,r94,r117,r222],[4,28,14,12,2,4,10,2,25,15,4,22,14,16,12,2]⟩,⟨[r0,r1,r7,r11,r13,r21,r34,r36,r37,r41,r46,r49,r55,r62,r66,r118],[7,56,28,4,16,8,7,4,12,46,6,12,20,8,12,14]⟩,⟨[r0,r5,r9,r15,r20,r36,r37,r38,r41,r46,r49,r55,r67,r105,r186,r203],[387,84,200,82,864,332,200,101,2596,72,24,500,12,1228,432,108]⟩,⟨[r0,r36,r37,r38,r41,r48,r55,r67,r69,r89,r97,r251],[25,4,40,15,68,24,76,8,16,62,4,20]⟩,⟨[r0,r9,r13,r34,r37,r41,r55,r131,r151,r234],[1,4,8,1,4,4,4,8,4,1]⟩,⟨[r7,r12,r18,r33,r48,r67,r74,r97,r105,r153,r221],[8,2,1,3,4,1,2,8,4,10,3]⟩,⟨[r9,r12,r13,r105,r109,r152,r154],[3,1,1,1,6,2,1]⟩,⟨[r0,r1,r7,r9,r13,r18,r34,r37,r41,r46,r49,r55,r90,r109,r222],[3,42,20,18,34,10,5,8,18,10,10,16,22,16,5]⟩,⟨[r0,r13,r20,r21,r39,r55,r62,r90,r105,r110,r139],[1,16,8,20,8,8,20,6,8,12,7]⟩,⟨[r0,r1,r4,r20,r21,r39,r41,r46,r49,r55,r62,r67,r97,r140,r175],[4,112,36,32,26,32,27,27,36,32,26,18,68,26,24]⟩,⟨[r0,r1,r4,r13,r20,r21,r39,r41,r46,r49,r55,r62,r67,r90,r176],[6,64,28,28,48,78,48,21,21,28,48,78,14,52,16]⟩,⟨[r0,r1,r4,r21,r36,r39,r41,r46,r49,r55,r62,r67,r90,r97,r132],[14,32,12,22,16,32,121,9,12,16,22,6,20,4,32]⟩,⟨[r0,r6,r13,r20,r21,r33,r37,r39,r41,r46,r49,r55,r62,r103,r117,r252],[2,8,7,1,13,2,5,1,6,1,2,11,13,7,4,1]⟩,⟨[r0,r1,r20,r21,r38,r41,r46,r49,r55,r62,r97,r103,r235],[1,6,8,2,1,1,1,2,4,2,2,2,1]⟩]
private theorem H8:FQ.allOkB 524288 20 C8=true:=by decide +kernel
private noncomputable abbrev C9:List FQ.C:=[⟨[r4,r6,r8,r11,r18,r33,r39,r48,r67,r105,r131,r236,r241],[2,4,4,2,1,1,4,2,1,4,4,2,1]⟩,⟨[r0,r13,r34,r37,r41,r55,r93,r103,r131,r242],[1,8,1,4,4,4,4,4,8,1]⟩,⟨[r0,r1,r11,r34,r35,r39,r41,r46,r49,r55,r93,r97,r103,r118,r132,r252],[11,96,54,3,14,60,40,12,24,60,26,30,24,6,60,12]⟩,⟨[r0,r1,r18,r20,r38,r41,r46,r49,r55,r97,r103,r235],[1,6,2,8,1,2,2,2,4,2,2,1]⟩,⟨[r0,r1,r7,r11,r13,r34,r37,r41,r55,r103,r131,r213,r236],[1,4,4,4,8,1,4,4,4,4,8,1,1]⟩,⟨[r4,r8,r18,r33,r39,r48,r67,r94,r105,r131,r214,r236,r252],[4,8,2,2,12,4,2,8,8,12,2,3,1]⟩,⟨[r0,r1,r11,r21,r38,r39,r41,r46,r49,r55,r62,r97,r103,r132,r252],[1,6,4,2,1,4,1,1,2,4,2,2,2,4,1]⟩,⟨[r0,r6,r9,r13,r20,r21,r33,r37,r39,r41,r46,r49,r55,r62,r207,r252],[2,8,7,7,1,13,2,5,1,6,1,2,11,13,2,1]⟩,⟨[r0,r1,r9,r11,r13,r34,r36,r37,r41,r46,r49,r55,r151,r208,r252],[27,52,52,52,36,15,24,32,210,10,20,40,60,15,10]⟩,⟨[r0,r1,r9,r11,r13,r18,r20,r41,r46,r49,r55,r93,r139,r152,r269],[1,4,4,10,2,16,16,10,10,4,8,4,3,4,2]⟩,⟨[r0,r11,r13,r18,r39,r41,r46,r48,r55,r93,r104,r105,r139,r152,r270],[1,2,18,24,16,10,10,4,8,20,4,20,11,20,2]⟩,⟨[r0,r9,r13,r20,r21,r33,r37,r39,r41,r46,r49,r55,r62,r94,r117,r252],[2,7,7,1,13,2,5,1,6,1,2,11,13,8,4,1]⟩,⟨[r0,r1,r7,r9,r11,r13,r34,r37,r41,r46,r49,r55,r109,r118,r252],[3,112,60,28,52,12,15,8,18,10,20,16,36,30,10]⟩,⟨[r0,r1,r9,r11,r13,r18,r20,r41,r46,r49,r55,r110,r139,r269],[1,4,4,10,2,16,16,10,10,4,8,4,3,2]⟩,⟨[r0,r11,r13,r18,r39,r41,r46,r48,r55,r104,r105,r110,r139,r270],[1,2,18,24,16,10,10,4,8,4,20,20,11,2]⟩,⟨[r0,r1,r9,r11,r32,r38,r41,r55,r97,r195,r249],[1,12,4,6,2,1,2,4,2,2,1]⟩,⟨[r4,r39,r48,r67,r89,r97,r104,r105,r250,r265],[4,12,2,2,6,6,10,2,3,4]⟩,⟨[r0,r1,r9,r11,r37,r41,r46,r49,r55,r97,r140,r252,r266],[3,52,64,22,8,18,10,20,16,18,15,10,36]⟩,⟨[r0,r1,r9,r13,r20,r21,r38,r39,r41,r46,r49,r55,r62,r90,r252],[1,6,2,2,4,2,1,4,1,1,2,4,2,4,1]⟩,⟨[r0,r1,r9,r15,r20,r21,r41,r46,r49,r55,r62,r67,r74,r98,r269],[2,24,8,20,32,22,9,9,12,16,22,2,4,16,4]⟩,⟨[r0,r9,r37,r39,r41,r46,r48,r55,r67,r74,r89,r98,r105,r131,r270],[6,2,22,22,27,5,8,26,6,12,28,26,16,58,10]⟩,⟨[r0,r1,r9,r15,r21,r37,r39,r41,r46,r49,r55,r62,r67,r74,r98,r132],[2,8,4,4,10,4,4,9,5,4,12,10,2,4,12,4]⟩,⟨[r0,r1,r9,r20,r21,r37,r39,r41,r46,r49,r55,r62,r67,r74,r90,r98],[2,8,4,4,10,4,4,9,5,4,12,10,2,4,4,12]⟩,⟨[r0,r4,r9,r14,r15,r20,r37,r39,r41,r46,r49,r55,r67,r72,r106],[1,2,2,3,2,2,2,2,7,5,2,6,1,7,18]⟩,⟨[r0,r1,r9,r11,r15,r20,r21,r41,r46,r49,r55,r62,r76,r80,r96,r121],[1,13,8,10,4,20,13,4,4,8,8,12,4,8,15,1]⟩,⟨[r0,r1,r9,r15,r18,r20,r21,r22,r43,r49,r55,r62,r76,r80,r96,r122,r157],[3,39,4,12,26,100,13,10,10,4,24,60,52,24,15,7,10]⟩,⟨[r0,r1,r4,r9,r11,r15,r18,r21,r39,r41,r46,r49,r55,r96,r121,r129,r158],[1,18,5,18,25,4,7,6,16,10,10,18,8,30,6,8,5]⟩,⟨[r0,r1,r5,r9,r15,r18,r20,r41,r46,r49,r55,r62,r76,r80,r96,r122,r183],[6,78,20,8,24,78,200,53,53,8,48,14,104,48,30,14,20]⟩,⟨[r0,r1,r9,r11,r15,r20,r31,r34,r41,r46,r49,r55,r80,r93,r96,r259,r267],[1,52,20,48,4,44,14,13,10,24,48,8,8,52,120,7,6]⟩,⟨[r0,r1,r6,r9,r15,r20,r32,r33,r38,r41,r55,r80,r260],[5,20,4,4,8,28,2,1,6,2,16,16,1]⟩,⟨[r0,r1,r5,r9,r15,r20,r22,r38,r41,r43,r46,r49,r55,r76,r80,r96,r169,r271],[11,52,7,14,18,152,3,13,6,3,6,14,36,80,36,64,10,12]⟩,⟨[r0,r1,r4,r7,r9,r11,r15,r22,r34,r39,r41,r43,r46,r49,r55,r96,r129,r170,r187,r271],[8,907,75,416,256,548,32,7,104,128,80,7,80,256,64,596,64,68,208,28]⟩]
private theorem H9:FQ.allOkB 65536 20 C9=true:=by decide +kernel
private noncomputable abbrev C10:List FQ.C:=[⟨[r0,r1,r9,r15,r20,r33,r38,r39,r41,r46,r49,r55,r80,r94,r96,r188],[5,20,4,8,28,1,6,4,2,2,4,16,12,4,8,2]⟩,⟨[r0,r1,r4,r7,r11,r15,r18,r34,r39,r41,r46,r55,r62,r122,r129,r184,r267,r272],[2,174,1,84,47,8,5,21,32,2,2,16,36,6,16,1,21,30]⟩,⟨[r0,r1,r4,r6,r9,r11,r15,r18,r33,r39,r41,r46,r49,r55,r129,r184,r268],[1,6,2,12,6,4,4,16,3,16,10,10,6,8,8,2,3]⟩,⟨[r0,r1,r9,r11,r15,r18,r20,r38,r41,r46,r49,r55,r96,r130],[1,6,2,2,2,2,8,1,2,2,2,4,4,4]⟩,⟨[r4,r11,r56,r59],[1,1,1,1]⟩,⟨[r0,r3,r9,r13,r17,r20,r37,r39,r41,r46,r49,r57,r66,r72],[1,6,2,1,1,2,2,2,7,5,2,6,2,1]⟩,⟨[r0,r3,r4,r13,r15,r20,r37,r39,r41,r46,r49,r57,r67,r265],[7,48,22,22,26,32,8,32,58,50,22,67,11,8]⟩,⟨[r0,r3,r4,r9,r13,r15,r37,r41,r46,r49,r57,r67,r105,r266],[9,48,10,32,42,6,24,54,30,10,45,5,32,8]⟩,⟨[r0,r3,r4,r9,r15,r20,r37,r39,r41,r46,r49,r57,r67,r72,r106],[1,6,2,2,2,2,2,2,7,5,2,3,1,4,6]⟩,⟨[r0,r3,r9,r10,r15,r17,r18,r20,r22,r36,r37,r41,r44,r62,r80],[39,28,11,8,8,3,7,64,5,44,20,328,5,20,32]⟩]
private theorem H10:FQ.allOkB 32768 20 C10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 63100500 in
theorem companionFrame53_2 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (j:0 ≤ i)
  (e4:0≤b)
  (b0:0 ≤ i-b)
  (G:0 ≤ -i+e)
  (a4:0≤1-e)
  (c2:0≤H)
  (a8:0≤1-i-H)
  (d0:0 ≤ -2*d+o)
  (q:0≤1+2*d-o)
  (c4:0≤g)
  (K:0≤a)
  (c6:0 ≤ -a-2*d+3*o+i)
  (S:0≤Z)
  (c7:0≤1-Z)
  (Q:0≤a-Z)
  (l3:0 ≤ m)
  (b8:0≤2*o+4*g-m)
  (E:0≤k+2*i-m)
  (l4:0 ≤ s)
  (r:0≤t)
  (N:0≤k+3*i+T)
  (a3:0≤1+4*T+C)
  (l6:0 ≤ -l+2*s-o)
  (g0:0≤2*a+2*i+4*R+m)
  (l8:0≤k+2*i)
  (l7:0≤1+2*d+i)
  (l9:0≤1+2*o+i)
  (m0:0≤a+i+2*R+m)
  (g1:0 ≤ -d+o-Z+i)
  (l5:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (g2:0≤l+2*a-o-2*t+2*J)
  (g3:0 ≤ -l-2*a+o+2*t-2*J)
  (b1:0 ≤ -k+2*a-4*H+2*W)
  (a2:0≤k-2*a+4*H-2*W)
  (e1:0≤10*k-2*l-10*s+3*a+6*d-2*o-Z+34*i-2*b+4*t+H+2*v)
  (U:0≤10*k-7*l-s+4*a+9*d-7*o-2*Z+39*i-6*b+10*t+5*v)
  (z:0≤3*k-l-3*s+2*a+2*d-3*Z+13*i-b+6*t+3*v)
  (M:0≤11*k-16*s+4*a+8*d-2*Z+40*i-4*b+8*t+4*v)
  (p:0≤2+t+v-g)
  (c:0 ≤ -s∨0≤l-2*s+o)
  (a0:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (n:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (h:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (B:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (u:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (c8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (A:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (f1:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (f:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (d3:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (w:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (P:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (L:0≤t-g∨0 ≤ -2-t+g)
  (h0:0 ≤ -R+T∨0 ≤ -4+R-T)
  (D:0 ≤ -4-v∨0≤v)
  (c9:0 ≤ -W∨0 ≤ -2+W)
  (h1:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (d5:0 ≤ -k∨0 ≤ -2+k)
  (f2:0 ≤ -1-d∨0≤d)
  (I:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (i3:0 ≤ -4+R-T-2*W∨0 ≤ -R+T+2*W)
  (a1:0 ≤ -H∨0 ≤ -1+H)
  (b4:0 ≤ -1-R∨0≤R)
  (x:0 ≤ -Z∨0 ≤ -1+Z)
  (d4:0 ≤ -a∨0 ≤ -1+a)
  (b9:0 ≤ -4-4*d+R-T∨0≤4*d-R+T)
  (b7:0≤2*d-o∨0 ≤ -1-2*d+o)
  (F:0 ≤ -i∨0 ≤ -1+i)
  (d6:0 ≤ -e∨0 ≤ -1+e)
  (V:0 ≤ -d∨0 ≤ -1+d)
  (h2:0 ≤ -2-R∨0≤1+R)
  (h3:0≤2-a+Z∨0 ≤ -4+a-Z)
  (d2:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (a6:0≤2*g-W∨0 ≤ -2-2*g+W)
  (h4:0 ≤ -2*d-W∨0 ≤ -2+2*d+W)
  (e6:0 ≤ -4*d+R-T∨0 ≤ -4+4*d-R+T)
  (g4:0 ≤ -4-2*t-v+2*g∨0≤2*t+v-2*g)
  (f3:0 ≤ -2-k-2*J∨0≤k+2*J)
  (h5:0 ≤ -k+l-o∨0 ≤ -2+k-l+o)
  (O:0 ≤ -v∨0 ≤ -4+v)
  (y:0 ≤ -t∨0 ≤ -1+t)
  (i4:0 ≤ -k-2*Z+R-T∨0 ≤ -4+k+2*Z-R+T)
  (g5:0 ≤ -k-2*Z+2*W∨0 ≤ -4+k+2*Z-2*W)
  (e5:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (a7:0 ≤ -k-2*Z+4*g∨0 ≤ -4+k+2*Z-4*g)
  (h6:0 ≤ -R+T+4*g∨0 ≤ -4+R-T-4*g)
  (c1:0≤6+a-i+e-m∨0 ≤ -8-a+i-e+m)
  (g6:0 ≤ -4-4*d+2*W∨0≤4*d-2*W)
  (b5:0 ≤ -4*d-v∨0 ≤ -4+4*d+v)
  (i5:0 ≤ -R+T-v+2*W∨0 ≤ -4+R-T+v-2*W)
  (e7:0 ≤ -d-H∨0 ≤ -1+d+H)
  (i6:0 ≤ -a+Z+2*H∨0 ≤ -2+a-Z-2*H)
  (i7:0≤k-2*d+2*J∨0 ≤ -2-k+2*d-2*J)
  (b6:0≤10+a-i+e-m∨0 ≤ -12-a+i-e+m)
  (b2:0 ≤ -2+a+Z∨0 ≤ -a-Z)
  (e2:0≤R-T-4*g∨0 ≤ -4-R+T+4*g)
  (g8:0 ≤ -4-k-2*Z+4*g∨0≤k+2*Z-4*g)
  (f4:0 ≤ i-t∨0 ≤ -1-i+t)
  (h7:0 ≤ -t+e∨0 ≤ -1+t-e)
  (e8:0≤14+a-i+e-m∨0 ≤ -16-a+i-e+m)
  (g9:0 ≤ -d-R∨0 ≤ -1+d+R)
  (a9:0≤8+a-i+e-m∨0 ≤ -10-a+i-e+m)
  (d7:0≤a-d∨0 ≤ -1-a+d)
  (a5:0 ≤ -1-a-R∨0≤a+R)
  (i8:0 ≤ -d+Z∨0 ≤ -1+d-Z)
  (i9:0 ≤ -4-k-2*Z-4*R∨0≤k+2*Z+4*R)
  (b3:0≤12+a-i+e-m∨0 ≤ -14-a+i-e+m)
  (c5:0 ≤ -4*i-v∨0 ≤ -4+4*i+v)
  (d8:0 ≤ -2*d+W∨0 ≤ -2+2*d-W)
  (j0:0≤2-d∨0 ≤ -3+d)
  (j1:0 ≤ -k-2*Z-4*R∨0 ≤ -4+k+2*Z+4*R)
  (j2:0 ≤ -1-i-R∨0 ≤ i+R)
  (d9:0 ≤ -2+k-2*d-2*R+2*J∨0 ≤ -k+2*d+2*R-2*J)
  (j3:0 ≤ -2+k+2*J∨0 ≤ -k-2*J)
  (e9:0 ≤ -1+d-t∨0 ≤ -d+t)
  (j4:0 ≤ -4-4*d+4*g∨0≤4*d-4*g)
  (f5:0≤16+a-i+e-m∨0 ≤ -18-a+i-e+m)
  (f0:0 ≤ -4+k-2*Z-4*g∨0 ≤ -k+2*Z+4*g)
  (c0:0 ≤ -4+4*g-2*W∨0 ≤ -4*g+2*W)
  (j5:0 ≤ -2*k-4*Z+4*g+2*W∨0 ≤ -4+2*k+4*Z-4*g-2*W)
  (h8:0 ≤ -1+a-i∨0 ≤ -a+i)
  (j6:0 ≤ -4*d+4*R+2*W∨0 ≤ -4+4*d-4*R-2*W)
  (j7:0 ≤ -3*d+o∨0 ≤ -1+3*d-o)
  (j8:0 ≤ -4-4*d+4*R-4*g+4*W∨0≤4*d-4*R+4*g-4*W)
  (j9:0≤4*d-5*R+T-v∨0 ≤ -4-4*d+5*R-T+v)
  (f6:0 ≤ -4-4*R-2*W∨0≤4*R+2*W)
  (h9:0 ≤ -4+a-3*Z∨0≤2-a+3*Z)
  (k0:0 ≤ -4*d-2*t-2*v+2*g∨0 ≤ -4+4*d+2*t+2*v-2*g)
  (f7:0≤4-4*d∨0 ≤ -8+4*d)
  (k1:0 ≤ -4*d+4*H∨0 ≤ -4+4*d-4*H)
  (k2:0≤2*a-8*d-2*Z∨0 ≤ -4-2*a+8*d+2*Z)
  (e3:0≤4*v-2*W∨0 ≤ -4-4*v+2*W)
  (c3:0≤4*a+4*R+4*v∨0 ≤ -4-4*a-4*R-4*v)
  (k3:0 ≤ -4-2*t-2*v+2*g∨0≤2*t+2*v-2*g)
  (k4:0 ≤ -5*R+T∨0 ≤ -4+5*R-T)
  (k5:0 ≤ -4+4*d+4*v-2*W∨0 ≤ -4*d-4*v+2*W)
  (k6:0 ≤ i-2*t∨0 ≤ -1-i+2*t)
  (g7:0 ≤ -4*d-v+4*g∨0 ≤ -4+4*d+v-4*g)
  (k7:0 ≤ -4-6*t-2*v+2*g∨0≤6*t+2*v-2*g)
  (f8:0≤4*t+4*R+4*v∨0 ≤ -4-4*t-4*R-4*v)
  (d1:0 ≤ -4*R-4*g∨0 ≤ -4+4*R+4*g)
  (k8:0 ≤ -1+d+i-2*t∨0 ≤ -d-i+2*t)
  (k9:0 ≤ -4-4*d-3*R-T∨0≤4*d+3*R+T)
  (i0:0 ≤ -2*a-R∨0 ≤ -1+2*a+R)
  (l0:0 ≤ -4-4*d-4*J+2*W∨0≤4*d+4*J-2*W)
  (l1:0 ≤ -a-R∨0 ≤ -1+a+R)
  (l2:0 ≤ -4+4*o+4*v-2*W∨0 ≤ -4*o-4*v+2*W)
  (f9:0 ≤ -2+3*d-o∨0≤1-3*d+o)
  (i1:0 ≤ -4*R-8*g+2*W∨0 ≤ -4+4*R+8*g-2*W)
  (e0:0≤4*R+4*v∨0 ≤ -4-4*R-4*v)
  (i2:0 ≤ -3*R-T-8*g∨0 ≤ -4+3*R+T+8*g) :
    0≤13*k-20*s+6*a+12*d-4*Z+52*i-8*b+16*t+8*v:=by
 by_contra hneg
 have hc:13*k-20*s+6*a+12*d-4*Z+52*i-8*b+16*t+8*v ≤ -1:=Int.le_sub_one_of_lt (Int.not_le.mp hneg)
 let env:List ℤ:=[k,l,s,a,d,o,Z,i,b,t,R,H,T,v,g,e,m,C,J,W]
 have hc:FQ.rden env r0:=hc
 have j:FQ.rden env r1:=j
 have e4:FQ.rden env r2:=e4
 have b0:FQ.rden env r3:=b0
 have G:FQ.rden env r4:=G
 have a4:FQ.rden env r5:=a4
 have c2:FQ.rden env r6:=c2
 have a8:FQ.rden env r7:=a8
 have d0:FQ.rden env r8:=d0
 have q:FQ.rden env r9:=q
 have c4:FQ.rden env r10:=c4
 have K:FQ.rden env r11:=K
 have c6:FQ.rden env r12:=c6
 have S:FQ.rden env r13:=S
 have c7:FQ.rden env r14:=c7
 have Q:FQ.rden env r15:=Q
 have l3:FQ.rden env r16:=l3
 have b8:FQ.rden env r17:=b8
 have E:FQ.rden env r18:=E
 have l4:FQ.rden env r19:=l4
 have r:FQ.rden env r20:=r
 have N:FQ.rden env r21:=N
 have a3:FQ.rden env r22:=a3
 have l6:FQ.rden env r23:=l6
 have g0:FQ.rden env r24:=g0
 have l8:FQ.rden env r25:=l8
 have l7:FQ.rden env r26:=l7
 have l9:FQ.rden env r27:=l9
 have m0:FQ.rden env r28:=m0
 have g1:FQ.rden env r29:=g1
 have l5:FQ.rden env r30:=l5
 have g2:FQ.rden env r31:=g2
 have g3:FQ.rden env r32:=g3
 have b1:FQ.rden env r33:=b1
 have a2:FQ.rden env r34:=a2
 have e1:FQ.rden env r35:=e1
 have U:FQ.rden env r36:=U
 have z:FQ.rden env r37:=z
 have M:FQ.rden env r38:=M
 have p:FQ.rden env r39:=p
 have c:FQ.rden env r40 ∨ FQ.rden env r41:=c
 have a0:FQ.rden env r42 ∨ FQ.rden env r43 ∨ FQ.rden env r44:=a0
 have n:FQ.rden env r45 ∨ FQ.rden env r46:=n
 have h:FQ.rden env r47 ∨ FQ.rden env r48 ∧ FQ.rden env r49:=h
 have B:FQ.rden env r50 ∨ FQ.rden env r51 ∧ FQ.rden env r52 ∨ FQ.rden env r53 ∧ FQ.rden env r54:=B
 have u:FQ.rden env r55 ∨ FQ.rden env r56 ∨ FQ.rden env r57:=u
 have c8:FQ.rden env r58 ∨ FQ.rden env r59:=c8
 have A:FQ.rden env r60 ∨ FQ.rden env r61 ∨ FQ.rden env r62:=A
 have f1:FQ.rden env r63 ∨ FQ.rden env r64 ∨ FQ.rden env r65:=f1
 have f:FQ.rden env r66 ∨ FQ.rden env r67:=f
 have d3:FQ.rden env r68 ∨ FQ.rden env r69:=d3
 have w:FQ.rden env r70 ∨ FQ.rden env r71 ∨ FQ.rden env r72:=w
 have P:FQ.rden env r73 ∨ FQ.rden env r74:=P
 have L:FQ.rden env r75 ∨ FQ.rden env r76:=L
 have h0:FQ.rden env r77 ∨ FQ.rden env r78:=h0
 have D:FQ.rden env r79 ∨ FQ.rden env r80:=D
 have c9:FQ.rden env r81 ∨ FQ.rden env r82:=c9
 have h1:FQ.rden env r83 ∨ FQ.rden env r84:=h1
 have d5:FQ.rden env r85 ∨ FQ.rden env r86:=d5
 have f2:FQ.rden env r87 ∨ FQ.rden env r88:=f2
 have I:FQ.rden env r89 ∨ FQ.rden env r90:=I
 have i3:FQ.rden env r91 ∨ FQ.rden env r92:=i3
 have a1:FQ.rden env r93 ∨ FQ.rden env r94:=a1
 have b4:FQ.rden env r95 ∨ FQ.rden env r96:=b4
 have x:FQ.rden env r97 ∨ FQ.rden env r98:=x
 have d4:FQ.rden env r99 ∨ FQ.rden env r100:=d4
 have b9:FQ.rden env r101 ∨ FQ.rden env r102:=b9
 have b7:FQ.rden env r103 ∨ FQ.rden env r104:=b7
 have F:FQ.rden env r105 ∨ FQ.rden env r106:=F
 have d6:FQ.rden env r107 ∨ FQ.rden env r108:=d6
 have V:FQ.rden env r109 ∨ FQ.rden env r110:=V
 have h2:FQ.rden env r111 ∨ FQ.rden env r112:=h2
 have h3:FQ.rden env r113 ∨ FQ.rden env r114:=h3
 have d2:FQ.rden env r115 ∨ FQ.rden env r116:=d2
 have a6:FQ.rden env r117 ∨ FQ.rden env r118:=a6
 have h4:FQ.rden env r119 ∨ FQ.rden env r120:=h4
 have e6:FQ.rden env r121 ∨ FQ.rden env r122:=e6
 have g4:FQ.rden env r123 ∨ FQ.rden env r124:=g4
 have f3:FQ.rden env r125 ∨ FQ.rden env r126:=f3
 have h5:FQ.rden env r127 ∨ FQ.rden env r128:=h5
 have O:FQ.rden env r129 ∨ FQ.rden env r130:=O
 have y:FQ.rden env r131 ∨ FQ.rden env r132:=y
 have i4:FQ.rden env r133 ∨ FQ.rden env r134:=i4
 have g5:FQ.rden env r135 ∨ FQ.rden env r136:=g5
 have e5:FQ.rden env r137 ∨ FQ.rden env r138:=e5
 have a7:FQ.rden env r139 ∨ FQ.rden env r140:=a7
 have h6:FQ.rden env r141 ∨ FQ.rden env r142:=h6
 have c1:FQ.rden env r143 ∨ FQ.rden env r144:=c1
 have g6:FQ.rden env r145 ∨ FQ.rden env r146:=g6
 have b5:FQ.rden env r147 ∨ FQ.rden env r148:=b5
 have i5:FQ.rden env r149 ∨ FQ.rden env r150:=i5
 have e7:FQ.rden env r151 ∨ FQ.rden env r152:=e7
 have i6:FQ.rden env r153 ∨ FQ.rden env r154:=i6
 have i7:FQ.rden env r155 ∨ FQ.rden env r156:=i7
 have b6:FQ.rden env r157 ∨ FQ.rden env r158:=b6
 have b2:FQ.rden env r159 ∨ FQ.rden env r160:=b2
 have e2:FQ.rden env r161 ∨ FQ.rden env r162:=e2
 have g8:FQ.rden env r163 ∨ FQ.rden env r164:=g8
 have f4:FQ.rden env r165 ∨ FQ.rden env r166:=f4
 have h7:FQ.rden env r167 ∨ FQ.rden env r168:=h7
 have e8:FQ.rden env r169 ∨ FQ.rden env r170:=e8
 have g9:FQ.rden env r171 ∨ FQ.rden env r172:=g9
 have a9:FQ.rden env r173 ∨ FQ.rden env r174:=a9
 have d7:FQ.rden env r175 ∨ FQ.rden env r176:=d7
 have a5:FQ.rden env r177 ∨ FQ.rden env r178:=a5
 have i8:FQ.rden env r179 ∨ FQ.rden env r180:=i8
 have i9:FQ.rden env r181 ∨ FQ.rden env r182:=i9
 have b3:FQ.rden env r183 ∨ FQ.rden env r184:=b3
 have c5:FQ.rden env r185 ∨ FQ.rden env r186:=c5
 have d8:FQ.rden env r187 ∨ FQ.rden env r188:=d8
 have j0:FQ.rden env r189 ∨ FQ.rden env r190:=j0
 have j1:FQ.rden env r191 ∨ FQ.rden env r192:=j1
 have j2:FQ.rden env r193 ∨ FQ.rden env r194:=j2
 have d9:FQ.rden env r195 ∨ FQ.rden env r196:=d9
 have j3:FQ.rden env r197 ∨ FQ.rden env r198:=j3
 have e9:FQ.rden env r199 ∨ FQ.rden env r200:=e9
 have j4:FQ.rden env r201 ∨ FQ.rden env r202:=j4
 have f5:FQ.rden env r203 ∨ FQ.rden env r204:=f5
 have f0:FQ.rden env r205 ∨ FQ.rden env r206:=f0
 have c0:FQ.rden env r207 ∨ FQ.rden env r208:=c0
 have j5:FQ.rden env r209 ∨ FQ.rden env r210:=j5
 have h8:FQ.rden env r211 ∨ FQ.rden env r212:=h8
 have j6:FQ.rden env r213 ∨ FQ.rden env r214:=j6
 have j7:FQ.rden env r215 ∨ FQ.rden env r216:=j7
 have j8:FQ.rden env r217 ∨ FQ.rden env r218:=j8
 have j9:FQ.rden env r219 ∨ FQ.rden env r220:=j9
 have f6:FQ.rden env r221 ∨ FQ.rden env r222:=f6
 have h9:FQ.rden env r223 ∨ FQ.rden env r224:=h9
 have k0:FQ.rden env r225 ∨ FQ.rden env r226:=k0
 have f7:FQ.rden env r227 ∨ FQ.rden env r228:=f7
 have k1:FQ.rden env r229 ∨ FQ.rden env r230:=k1
 have k2:FQ.rden env r231 ∨ FQ.rden env r232:=k2
 have e3:FQ.rden env r233 ∨ FQ.rden env r234:=e3
 have c3:FQ.rden env r235 ∨ FQ.rden env r236:=c3
 have k3:FQ.rden env r237 ∨ FQ.rden env r238:=k3
 have k4:FQ.rden env r239 ∨ FQ.rden env r240:=k4
 have k5:FQ.rden env r241 ∨ FQ.rden env r242:=k5
 have k6:FQ.rden env r243 ∨ FQ.rden env r244:=k6
 have g7:FQ.rden env r245 ∨ FQ.rden env r246:=g7
 have k7:FQ.rden env r247 ∨ FQ.rden env r248:=k7
 have f8:FQ.rden env r249 ∨ FQ.rden env r250:=f8
 have d1:FQ.rden env r251 ∨ FQ.rden env r252:=d1
 have k8:FQ.rden env r253 ∨ FQ.rden env r254:=k8
 have k9:FQ.rden env r255 ∨ FQ.rden env r256:=k9
 have i0:FQ.rden env r257 ∨ FQ.rden env r258:=i0
 have l0:FQ.rden env r259 ∨ FQ.rden env r260:=l0
 have l1:FQ.rden env r261 ∨ FQ.rden env r262:=l1
 have l2:FQ.rden env r263 ∨ FQ.rden env r264:=l2
 have f9:FQ.rden env r265 ∨ FQ.rden env r266:=f9
 have i1:FQ.rden env r267 ∨ FQ.rden env r268:=i1
 have e0:FQ.rden env r269 ∨ FQ.rden env r270:=e0
 have i2:FQ.rden env r271 ∨ FQ.rden env r272:=i2
 let _k0:=FQ.applyCB env 262144 20 C0 H0
 let _k1:=FQ.applyCB env 131072 20 C1 H1
 let _k2:=FQ.applyCB env 65536 20 C2 H2
 let _k3:=FQ.applyCB env 65536 20 C3 H3
 let _k4:=FQ.applyCB env 32768 20 C4 H4
 let _k5:=FQ.applyCB env 524288 20 C5 H5
 let _k6:=FQ.applyCB env 131072 20 C6 H6
 let _k7:=FQ.applyCB env 131072 20 C7 H7
 let _k8:=FQ.applyCB env 524288 20 C8 H8
 let _k9:=FQ.applyCB env 65536 20 C9 H9
 let _k10:=FQ.applyCB env 32768 20 C10 H10
 rcases D with D|D
 ·rcases c9 with c9|c9
  ·rcases f2 with f2|f2
   ·exact _k0 0 rfl hc b0 G a4 c2 q c6 Q l3 b8 b1 M p D c9 f2
   ·rcases A with A|A|A
    ·exact _k0 1 rfl hc j b0 c4 Q l3 E M p A D f2
    ·exact _k0 2 rfl hc b0 q c4 E g0 l8 g1 M p A D f2
    ·{rcases a0 with a0|a0|a0;{exact _k0 3 rfl hc b0 q c4 Q a3 g1 M p a0 A D f2};{rcases f1 with f1|f1|f1;{exact _k0 4 rfl hc j b0 c4 Q N M p A f1 D f2};{exact _k0 5 rfl hc b0 G a4 c2 q c4 c7 b8 E b1 M p a0 f1 D c9};{rcases c with c|c;{exact _k0 6 rfl hc j b0 c4 Q N g1 M p c f1 D f2};{rcases c8 with c8|c8;{exact _k0 7 rfl hc b0 a4 q c4 Q N a3 U z p c a0 c8 f1 D};{rcases P with P|P;{exact _k0 8 rfl c8 P};{rcases x with x|x;{exact _k0 9 rfl hc c2 c4 b1 U p c D c9 x};{rcases I with I|I;{exact _k0 10 rfl hc b0 a4 c2 q b8 a3 b1 z p c a0 c8 f1 P D c9 I x};{rcases B with B|B|B;{rcases d2 with d2|d2;{exact _k0 11 rfl hc j b0 q b8 a3 z p c a0 B f1 P D x d2};{exact _k0 12 rfl hc b0 G c2 q c4 c7 b8 b1 M p B D c9 d2}};{exact _k0 13 rfl hc b0 G c2 a8 c4 c7 b8 a3 b1 M p a0 B.2 A D c9 I};{exact _k0 14 rfl hc c2 c7 b1 U p c B.1 D c9}}}}}}}};{exact _k0 15 rfl hc b0 c4 Q b8 E a3 g1 M p a0 A D f2}}
  ·rcases A with A|A|A
   ·rcases B with B|B|B
    ·{rcases d5 with d5|d5;{exact _k0 16 rfl hc b0 G a8 c4 Q l4 a2 M p B D c9 d5};{exact _k0 17 rfl hc j b0 q c4 K c6 Q p A D d5}}
    ·exact _k0 18 rfl hc b0 a8 c4 K l3 b8 g1 a2 M p B.2 A D c9
    ·exact _k0 19 rfl hc e4 b0 q K Q l7 l5 p B.1 A D
   ·exact _k0 20 rfl hc e4 b0 a8 q c4 c6 E l4 m0 g1 a2 p A D c9
   ·rcases c with c|c
    ·{rcases d5 with d5|d5;{exact _k0 21 rfl hc b0 a8 c4 K Q l4 a2 M p D c9 d5};{exact _k0 22 rfl hc e4 b0 q c4 K Q l9 p c D d5}}
    ·{rcases a0 with a0|a0|a0;{exact _k0 23 rfl hc e4 b0 a8 q c4 Q a3 a2 U z p c a0 A D c9};{rcases c8 with c8|c8;{exact _k0 24 rfl hc b0 a4 q c4 Q a3 U z M p c a0 c8 A D};{rcases h with h|h;{exact _k0 25 rfl hc e4 b0 G q c4 K Q a3 M p a0 h c8 A D};{rcases f with f|f;{exact _k0 26 rfl hc e4 b0 G K N a3 U z M p c a0 h.2 c8 A f D};{exact _k0 27 rfl hc e4 b0 G K Q a3 M p a0 h.2 c8 A f D}}}};{exact _k0 28 rfl hc b0 a8 q c4 K b8 E a3 a2 U z p c a0 A D c9}}
 ·rcases c with c|c
  ·rcases F with F|F
   ·rcases d5 with d5|d5
    ·exact _k0 29 rfl hc b0 q Q l4 r g1 M D d5 F
    ·exact _k0 30 rfl hc e4 b0 q K c6 Q r c D d5
   ·exact _k0 31 rfl hc b0 q K c6 Q l3 E r c D F
  ·rcases A with A|A|A
   ·exact _k1 0 rfl hc e4 b0 q Q r U z M c A D
   ·exact _k1 1 rfl hc b0 q Q E r g0 U z M c A D
   ·rcases a0 with a0|a0|a0
    ·exact _k1 2 rfl hc b0 q c4 Q r a3 U z M c a0 A D
    ·{rcases c8 with c8|c8;{exact _k1 3 rfl hc b0 a4 q c4 Q r a3 U z M c a0 c8 A D};{rcases h1 with h1|h1;{exact _k1 4 rfl hc Q r U c D h1};{rcases h with h|h;{exact _k1 5 rfl hc e4 b0 G q Q r N a3 M a0 h c8 A D h1};{rcases n with n|n;{exact _k1 6 rfl hc e4 b0 G q Q E r M c n c8 D h1};{rcases h0 with h0|h0;{exact _k1 7 rfl hc j b0 G q c4 K Q b8 E r g0 c8 A h0 D};{rcases w with w|w|w;{rcases d2 with d2|d2;{exact _k1 8 rfl hc j a4 q c7 E r a3 M c a0 n h.2 w h0 D d2};{rcases L with L|L;{rcases f with f|f;{exact _k1 9 rfl hc j G K Q U z M c n h.2 f w L D d2};{exact _k1 10 rfl hc j G K Q M c n h.2 f w L D d2}};{rcases g4 with g4|g4;{rcases e5 with e5|e5;{exact _k1 11 rfl hc j a4 q c6 S E r z c n w L D e5};{rcases b9 with b9|b9;{rcases h4 with h4|h4;{exact _k1 12 rfl hc c2 q r b1 U z c w D h4};{rcases O with O|O;{rcases V with V|V;{rcases h3 with h3|h3;{rcases i3 with i3|i3;{exact _k1 13 rfl hc G a4 c2 q N a3 b1 e1 z p c a0 h.2 w i3 V h3 h4 O};{rcases y with y|y;{exact _k1 14 rfl hc G a8 q S E a2 z c h.1 A w L i3 V h3 O y e5};{rcases f3 with f3|f3;{rcases b2 with b2|b2;{exact _k1 15 rfl hc j q b8 U z p c n w V y b2};{rcases F with F|F;{rcases a7 with a7|a7;{exact _k1 16 rfl hc q S g2 U z p c w F f3 O a7 b2};{exact _k1 17 rfl hc j q K b8 z c n w V a7 b2}};{exact _k1 18 rfl hc q S z M c w F V b2}}};{exact _k1 19 rfl hc j q K Q E g3 c n w L D V f3 y}}}};{exact _k1 20 rfl hc a8 q c6 S b8 a2 U p c n w V h3 h4 O}};{rcases b4 with b4|b4;{rcases b2 with b2|b2;{rcases x with x|x;{rcases a5 with a5|a5;{rcases h5 with h5|h5;{rcases B with B|B|B;{rcases a9 with a9|a9;{exact _k1 21 rfl a3 a0 B b9 V a9 a5};{rcases y with y|y;{rcases f with f|f;{exact _k1 22 rfl j G b8 a3 p a0 h.2 f x b9 O y b2 a9};{exact _k1 23 rfl hc G S b8 a3 z p c a0 h.2 B f w b9 h5 O y a9}};{rcases f with f|f;{exact _k1 24 rfl hc j d0 N U p c n h.2 A f w x V y};{exact _k1 25 rfl hc j G N U p c n h.2 A f w x y b2}}}};{exact _k1 26 rfl r B.1 L};{rcases y with y|y;{rcases f with f|f;{exact _k1 27 rfl p B.2 f V O y a5};{exact _k1 28 rfl hc G N p c n h.2 B.2 f w x b9 V O y b2 a5}};{rcases f with f|f;{exact _k1 29 rfl hc j N U p c n h.2 B.2 A f w x V O a5};{exact _k1 25 rfl hc j G N U p c n h.2 A f w x y b2}}}};{rcases f with f|f;{exact _k1 30 rfl hc j q N p c f w x b9 h5 O b2 a5};{exact _k1 31 rfl hc j G q N p c n h.2 f w x b9 h5 O b2 a5}}};{exact _k2 0 rfl hc j q r N U p c n h.2 w x b9 V O a5}};{rcases P with P|P;{exact _k2 1 rfl P d2};{rcases c1 with c1|c1;{exact _k2 2 rfl hc j a4 q c7 N a3 U p c a0 n h.2 w b9 V O c1};{rcases f with f|f;{rcases y with y|y;{exact _k2 3 rfl hc G q b8 N a3 z p c a0 h.2 f w x b9 O y c1};{exact _k2 4 rfl hc j E U z p c n h.2 f w V y}};{exact _k2 5 rfl hc j q Q N z p c n h.2 A f w P x b9 O}}}}};{rcases a9 with a9|a9;{rcases F with F|F;{exact _k2 6 rfl hc a4 S E z c h.1 w L b4 F V O b2 a9};{exact _k2 7 rfl hc a4 K r M c n w L D F V b2 a9}};{rcases g9 with g9|g9;{rcases i7 with i7|i7;{exact _k2 8 rfl hc j G q K E g3 c h.1 w L D i7 b2 g9 a9};{rcases F with F|F;{rcases y with y|y;{exact _k2 9 rfl hc G q S N a3 g2 z p c a0 h.2 w b9 F O y i7 b2};{rcases a7 with a7|a7;{exact _k2 10 rfl hc K S N p A w F V y a7};{rcases f with f|f;{exact _k2 11 rfl hc j d0 z c n h.2 f w V a7 b2};{rcases j4 with j4|j4;{exact _k2 12 rfl hc j G K M p c n h.2 f w O a7 b2 j4};{exact _k2 13 rfl G d0 S a3 a0 f L b9 F y b2 g9 j4}}}}};{rcases B with B|B|B;{exact _k2 14 rfl G B F};{exact _k1 26 rfl r B.1 L};{rcases g8 with g8|g8;{exact _k2 15 rfl hc G c2 a8 K S E a3 p a0 A w V O g8 a9};{rcases j2 with j2|j2;{rcases f with f|f;{exact _k2 16 rfl hc K p c n h.2 B.1 B.2 f w F V O b2 g8};{exact _k2 17 rfl hc G a8 K e1 p c n h.2 B.2 f w F O b2 g8 j2}};{exact _k2 18 rfl hc G a4 q K p c n h.2 w O b2 g8 g9 a9 j2}}}}}};{exact _k2 19 rfl hc j G q K N a3 M p c a0 n h.2 w b9 O b2 g9}}}};{exact _k2 20 rfl hc j q K Q E N p c n h.2 w b4 b9 V O}}};{rcases f5 with f5|f5;{exact _k2 21 rfl hc j a4 q Q r U z M c n w g4 O f5};{rcases d3 with d3|d3;{exact _k2 22 rfl r d3 L};{rcases P with P|P;{exact _k2 23 rfl P f5};{rcases x with x|x;{rcases a7 with a7|a7;{rcases V with V|V;{rcases F with F|F;{rcases d4 with d4|d4;{rcases j1 with j1|j1;{exact _k2 24 rfl hc q S E U z c h.1 w d4 F a7 j1};{exact _k2 25 rfl hc j q K S E z c n h.2 w V j1}};{rcases I with I|I;{exact _k2 26 rfl I x d4};{rcases i9 with i9|i9;{exact _k2 27 rfl hc q c6 S E r p c n h.1 w F a7 i9};{exact _k2 28 rfl hc j q S E r p c n h.2 w I V i9}}}};{rcases h8 with h8|h8;{rcases f with f|f;{exact _k2 29 rfl hc E r U z p c n h.2 f w x F h8};{exact _k2 30 rfl hc G r U M p c n h.2 f w x F h8}};{exact _k2 31 rfl hc q S z M c w F V h8}}};{rcases F with F|F;{rcases d4 with d4|d4;{rcases j9 with j9|j9;{exact _k3 0 rfl hc S E N z p c h.1 A w d4 F V a7 j9};{exact _k3 1 rfl hc j q K S E r N z c n h.2 w V j9}};{exact _k3 2 rfl hc S E r p c n w d4 F V a7}};{rcases B with B|B|B;{exact _k2 14 rfl G B F};{exact _k1 26 rfl r B.1 L};{rcases I with I|I;{rcases i5 with i5|i5;{exact _k3 3 rfl hc a4 a8 K S a2 M p h.1 B.2 A d3 w F V a7 i5};{exact _k3 4 rfl hc a4 c2 q r a3 b1 e1 c a0 h.2 A w P I i5}};{exact _k3 5 rfl hc S r M p w I F V a7}}}}};{rcases V with V|V;{exact _k3 6 rfl hc j a4 q b8 z c n d3 w x V a7};{rcases f with f|f;{rcases f7 with f7|f7;{rcases k2 with k2|k2;{rcases y with y|y;{rcases B with B|B|B;{rcases c3 with c3|c3;{exact _k3 7 rfl hc j E r U p c n h.2 f w x a7 c3};{exact _k3 8 rfl hc G S E g0 z p c B f w y c3}};{exact _k1 26 rfl r B.1 L};{exact _k3 9 rfl hc j r U p c n h.2 B.2 f w x V a7}};{exact _k3 10 rfl hc j b8 U p c n h.2 f w x V y k2}};{exact _k3 11 rfl hc j d0 z c n h.2 f w x a7 f7 k2}};{exact _k3 12 rfl hc j d0 r N U p c n h.2 A f w x f7}};{rcases k3 with k3|k3;{rcases f4 with f4|f4;{rcases I with I|I;{rcases F with F|F;{rcases j0 with j0|j0;{exact _k3 13 rfl hc q S z c w I F a7 f4 j0 k3};{rcases b7 with b7|b7;{rcases c3 with c3|c3;{exact _k3 14 rfl hc j r N M c n h.2 A w x b7 c3};{rcases d9 with d9|d9;{exact _k3 15 rfl hc j G K E g3 p c h.1 f w x b7 a7 f4 d9};{exact _k3 16 rfl e4 d0 l6 g2 z p n h.2 I F f4 d9 c3}}};{rcases c3 with c3|c3;{rcases d9 with d9|d9;{exact _k3 17 rfl hc j q K E g3 c h.1 f w P x f4 d9 c3};{exact _k3 18 rfl r N l6 g2 n h.2 A I x b7 F d9}};{exact _k3 19 rfl G K p h.1 f b7 F f4 j0 c3}}}};{exact _k3 20 rfl hc G a8 K r e1 p c n h.2 f w x F a7}};{rcases d7 with d7|d7;{exact _k3 21 rfl hc j G r p c n h.2 f w P x a7 d7};{exact _k3 22 rfl hc j S E r p c n h.2 f w P I d7}}};{rcases d1 with d1|d1;{exact _k3 23 rfl hc j G d0 M p c n h.2 f w x a7 f4 d1};{rcases k8 with k8|k8;{exact _k3 24 rfl hc j G K M p c n h.2 f w x f4 k8};{exact _k3 25 rfl hc j q K M p c n h.2 w x a7 d1 k8}}}};{exact _k3 26 rfl hc j K r M c n h.2 f d3 w x a7 k3}}}}};{rcases f with f|f;{rcases h9 with h9|h9;{rcases d6 with d6|d6;{exact _k3 27 rfl hc j q b8 r z p c n h.2 f w P x d6};{rcases B with B|B|B;{exact _k3 28 rfl B d6};{exact _k1 26 rfl r B.1 L};{rcases k0 with k0|k0;{rcases k6 with k6|k6;{rcases f0 with f0|f0;{exact _k3 29 rfl hc q c6 b8 z p c n w x f0 k0 k6};{exact _k3 30 rfl hc a4 q c6 r N p c n A w P x f0 h9}};{exact _k3 31 rfl hc j c6 c7 U p c n h.2 B.2 f w h9 k6}};{exact _k4 0 rfl hc j c7 E r M p c n h.2 B.2 f w k0}}}};{exact _k4 1 rfl hc j q E U z c n h.2 f w x h9}};{rcases a6 with a6|a6;{exact _k4 2 rfl hc j c2 q E r b1 z p c n h.2 f w P x a6};{rcases f8 with f8|f8;{exact _k4 3 rfl hc j q Q E r M c n h.2 w x f8};{rcases I with I|I;{exact _k4 4 rfl hc j q E z p c n h.2 f w P I x f8};{exact _k4 5 rfl hc j a8 E r a2 p c n h.2 f w P I x a6}}}}}}}}}}};{rcases a9 with a9|a9;{rcases f with f|f;{rcases x with x|x;{exact _k4 6 rfl hc j d0 r N M c n h.2 A f w D x b9};{rcases c1 with c1|c1;{exact _k4 7 rfl hc j a4 c6 c7 r N U c n h.1 A w L D b9 c1};{rcases P with P|P;{exact _k4 8 rfl P c1};{rcases B with B|B|B;{exact _k4 9 rfl hc j b8 r z p c n h.2 B A f w P x b9 c1};{exact _k1 26 rfl r B.1 L};{exact _k4 10 rfl hc j c7 E r M p c n h.2 B.2 A f w P b9 c1}}}}};{exact _k4 11 rfl hc j q E r N a3 z c a0 h.1 A f w L D b9 a9}};{rcases a5 with a5|a5;{rcases b6 with b6|b6;{rcases B with B|B|B;{exact _k4 12 rfl hc j d0 E r g0 z c h.1 B A w L D b9 b6 a5};{exact _k1 26 rfl r B.1 L};{exact _k4 13 rfl hc j a4 E r g0 z c h.1 B.2 A w L D b9 b6 a5}};{rcases h2 with h2|h2;{rcases f with f|f;{exact _k4 14 rfl hc j G d0 c7 E r g0 p h.1 A f w b9 b6 a5};{rcases O with O|O;{rcases y with y|y;{exact _k4 15 rfl G d0 p f h2 O y b6 a5};{exact _k4 16 rfl hc j G c7 Q z M p c n h.2 A f w D b9 y}};{exact _k4 17 rfl hc j G c7 Q r z M p c n h.2 A f w b9 O}}};{rcases F with F|F;{rcases i4 with i4|i4;{exact _k4 18 rfl K S N F i4 a5};{exact _k4 19 rfl hc j q Q r M c n h.2 A w D h2 i4 a5}};{exact _k4 20 rfl hc G a8 q K Q r a3 e1 p c a0 h.2 A w D b9 F h2}}}};{rcases P with P|P;{exact _k4 21 rfl P a9};{rcases x with x|x;{rcases a6 with a6|a6;{rcases O with O|O;{rcases y with y|y;{rcases d8 with d8|d8;{exact _k4 22 rfl hc j G a8 E a2 p A w x b9 a6 O y a9 a5 d8};{rcases f with f|f;{exact _k4 23 rfl j G d0 p h.2 f O y a9};{exact _k4 24 rfl hc j G c2 r N b1 p c n h.2 A f w D x a6 d8}}};{exact _k4 25 rfl hc j q b1 e1 p c n h.2 A w D x b9 a6 y a5}};{exact _k4 26 rfl hc j a8 q E r e1 c n h.2 w x O a5}};{rcases g6 with g6|g6;{exact _k4 27 rfl hc j a8 q E r a2 c n h.2 w D x g4 g6 a5};{rcases a1 with a1|a1;{rcases j8 with j8|j8;{exact _k4 28 rfl hc j q K r a2 e1 c n h.2 w D a1 x a5 j8};{rcases I with I|I;{exact _k4 29 rfl hc c2 r N b1 e1 c A w D I x a5 j8};{rcases f with f|f;{exact _k4 30 rfl hc j r a2 e1 c n h.2 f w D I a1 a6 a5};{exact _k4 31 rfl hc j G S r a2 e1 p c n h.2 f w I a1 a6}}}};{rcases f with f|f;{exact _k5 0 rfl hc j G a8 E r a2 c n h.2 f w D x a6 g6 a9 a5};{rcases b3 with b3|b3;{rcases I with I|I;{exact _k5 1 rfl hc j a4 E r b1 c n w D I a1 x g4 g6 b3};{exact _k5 2 rfl hc j S r N b1 p c n h.2 A f w P D I a1 g6}};{rcases j5 with j5|j5;{exact _k5 3 rfl hc j a8 K S r N a2 p A w P g6 b3 j5};{rcases I with I|I;{rcases d8 with d8|d8;{exact _k5 4 rfl hc j a8 q r a2 c n h.2 w L D I x a5 d8 j5};{exact _k5 5 rfl hc j G K r b1 M p c n h.2 f w D a1 x d8}};{exact _k5 6 rfl hc j q S r N p c n h.2 A f w P I a5 b3}}}}}}}};{rcases f with f|f;{exact _k5 7 rfl hc j c7 E r M p c n h.2 A f w P b9 a9 a5};{rcases b6 with b6|b6;{exact _k5 8 rfl hc j q E r z c n h.2 f w L x b6};{rcases b4 with b4|b4;{rcases O with O|O;{rcases y with y|y;{exact _k5 9 rfl hc j N z p c n h.2 A f w P b4 x O y b6};{exact _k5 10 rfl hc j q c7 N M c n h.2 A w D y a5}};{exact _k5 11 rfl hc j q c7 r N M c n h.2 A w O a5}};{exact _k5 12 rfl hc j q Q E r c n h.2 f w P D b4 x}}}}}}}}}};{rcases f with f|f;{exact _k5 13 rfl hc j q K r l7 g1 l5 c n h.2 f w L g4};{exact _k5 14 rfl hc j G a8 q K Q r l5 e1 c n h.2 f w L g4}}}}};{exact _k5 15 rfl G c8 w};{rcases u with u|u|u;{rcases e5 with e5|e5;{rcases d2 with d2|d2;{exact _k5 16 rfl hc j a4 q c7 r N a3 M c a0 n h.2 u h0 D d2};{rcases L with L|L;{rcases f with f|f;{exact _k5 17 rfl hc j G K Q U z M c n h.2 u f L D d2};{exact _k5 18 rfl hc j G K Q M c n h.2 u f L D d2}};{exact _k5 19 rfl hc j a4 q c6 S E r a3 z c a0 u A L D e5}}};{rcases L with L|L;{rcases f with f|f;{exact _k5 20 rfl hc j G K Q U z M c n h.2 u f L D e5};{exact _k5 21 rfl hc j G K Q M c n h.2 u f L D e5}};{rcases b5 with b5|b5;{rcases y with y|y;{rcases a5 with a5|a5;{exact _k5 22 rfl hc q c6 S U z c n h.1 u w L y b5 a5};{exact _k5 23 rfl hc j G q S N U z p c n h.2 u A e5 b5 a5}};{rcases b6 with b6|b6;{rcases k4 with k4|k4;{exact _k5 24 rfl hc j a4 q U z c n h.1 u A L D y b5 b6 k4};{exact _k5 25 rfl hc j q K N a3 z c a0 n h.2 u A D y b5 b6 k4}};{rcases f3 with f3|f3;{rcases b2 with b2|b2;{exact _k5 26 rfl hc j q b8 U z p c n u D y b5 b2};{rcases b3 with b3|b3;{rcases F with F|F;{exact _k5 27 rfl hc a4 q S a3 g2 U z c a0 u A L F f3 b5 b2 b3};{exact _k5 28 rfl hc a4 q K b8 c n u w L D F y b2 b3}};{rcases F with F|F;{rcases a6 with a6|a6;{exact _k5 29 rfl hc G c2 q S E b1 U z p c u F a6 b5 b2 b3};{rcases f with f|f;{exact _k5 30 rfl hc j G a8 K S a2 U z p c n h.2 u f a6 b5 b3};{rcases d3 with d3|d3;{exact _k2 22 rfl r d3 L};{exact _k5 31 rfl hc j q K S U z p c n h.2 u f d3 b5 b3}}}};{exact _k6 0 rfl hc G q K b8 a3 p a0 u A w D F y b5 b2}}}};{exact _k6 1 rfl hc j G q K Q E N g3 c u A L D f3 b5 b6}}}};{rcases c1 with c1|c1;{rcases x with x|x;{rcases c9 with c9|c9;{exact _k6 2 rfl hc c2 r b1 U c D c9 x};{rcases c0 with c0|c0;{rcases a1 with a1|a1;{exact _k6 3 rfl hc j a4 r N a2 c n u A L D c9 a1 x c1 b5};{exact _k6 4 rfl hc j a4 r N b1 U c n u A D a1 x c1 b5 c0}};{exact _k6 5 rfl hc j a4 a8 r N a2 c n u A L D x c1 b5 c0}}};{rcases O with O|O;{rcases F with F|F;{rcases l1 with l1|l1;{exact _k6 6 rfl hc a4 q c6 E z c h.1 u L x F O c1 l1};{exact _k6 7 rfl hc j q c7 E r M c n h.2 u D l1}};{exact _k6 8 rfl hc a4 q c7 b8 r a3 a0 u A w L D F c1 b5}};{exact _k6 9 rfl hc j a4 c7 Q r U c n u L O c1 b5}}};{rcases b4 with b4|b4;{rcases a9 with a9|a9;{rcases O with O|O;{rcases d4 with d4|d4;{exact _k6 10 rfl hc a4 q S a3 z c a0 h.1 u A w L b4 d4 O b5 a9};{rcases i0 with i0|i0;{exact _k6 11 rfl hc a4 q S a3 z c a0 h.1 u A w L d4 O b5 a9 i0};{rcases P with P|P;{exact _k4 8 rfl P c1};{rcases c0 with c0|c0;{rcases y with y|y;{rcases e2 with e2|e2;{rcases f with f|f;{exact _k6 12 rfl hc j d0 b8 N U p c n h.2 u f P O y c1 e2};{exact _k6 13 rfl hc c2 S N b1 p c n h.2 u A f w P O y c1 c0}};{exact _k6 14 rfl hc j c6 g0 p h.1 u A w P O y c1 b5 e2 i0}};{exact _k6 15 rfl hc j a4 q c6 E c n u P L D y b5 a9}};{rcases a1 with a1|a1;{rcases x with x|x;{exact _k6 16 rfl hc j a4 q r a2 c n h.2 u L D a1 x a9 c0 i0};{exact _k6 17 rfl hc j a4 q r a3 a2 z c a0 h.1 u A L a1 b4 x O a9 c0}};{rcases a5 with a5|a5;{rcases a6 with a6|a6;{rcases B with B|B|B;{exact _k6 18 rfl hc j a8 S r a2 z c h.1 B u L O b5 a9 a5 c0};{exact _k1 26 rfl r B.1 L};{rcases f with f|f;{exact _k6 19 rfl a4 h.1 B.2 f O b5 a9 a5};{exact _k6 20 rfl hc a8 E b1 z p c n h.1 B.2 u f a1 a6 O b5 a9 a5}}};{exact _k6 21 rfl hc j a4 a8 q S a2 z c h.1 u L a6 O a9 a5}};{rcases I with I|I;{exact _k6 22 rfl hc a4 a8 q N z c n h.1 u A L I a1 b4 d4 O a9};{rcases x with x|x;{rcases f with f|f;{exact _k6 23 rfl hc j G a8 r N a2 p c n h.2 u A f x O c1 a5 c0};{exact _k6 24 rfl hc j q r N c n h.2 u A f L D x a9 a5}};{rcases f with f|f;{exact _k6 25 rfl hc j a8 q E a2 z c n h.2 u f P x c1 a5 c0};{exact _k6 26 rfl hc j E p c n h.2 u f P I x O c1}}}}}}}}}};{exact _k6 27 rfl hc j a4 q Q r U z M c n u L O a9}};{rcases d3 with d3|d3;{exact _k2 22 rfl r d3 L};{rcases c5 with c5|c5;{rcases I with I|I;{rcases y with y|y;{rcases b6 with b6|b6;{rcases f with f|f;{exact _k6 28 rfl hc j q K z c h.1 u f w I b4 y c5};{exact _k6 29 rfl hc j q K z c h.1 u f w L I b4 y b6 c5}};{rcases g7 with g7|g7;{exact _k6 30 rfl hc j G q K E z p c u I y b6 c5 g7};{rcases b3 with b3|b3;{rcases f with f|f;{rcases B with B|B|B;{exact _k6 31 rfl hc j q E r z c h.1 B u L I b4 b3 c5 g7};{exact _k1 26 rfl r B.1 L};{exact _k7 0 rfl hc j E z c h.1 B.2 u f I b4 y c5 g7}};{rcases B with B|B|B;{exact _k6 31 rfl hc j q E r z c h.1 B u L I b4 b3 c5 g7};{exact _k1 26 rfl r B.1 L};{exact _k7 1 rfl hc j E z c h.1 B.2 u f L I b4 y b3 c5 g7}}};{rcases f with f|f;{exact _k7 2 rfl hc j G K E z p c u f I b4 y b3 c5};{rcases k9 with k9|k9;{exact _k7 3 rfl hc j G K N a3 z p c a0 h.2 u f I y b3 c5 k9};{rcases x with x|x;{exact _k7 4 rfl hc j G d0 E p h.1 u A f I b4 x y c5 k9};{exact _k7 5 rfl hc j G E z p c h.1 u f I b4 x y c5}}}}}}};{rcases b3 with b3|b3;{rcases a6 with a6|a6;{exact _k7 6 rfl hc c2 q E b1 z p c n u D I a6 y b5 c5};{rcases h7 with h7|h7;{rcases B with B|B|B;{exact _k7 7 rfl B y h7};{exact _k1 26 rfl r B.1 L};{rcases b6 with b6|b6;{exact _k7 8 rfl hc j a4 a8 Q E a2 c n u L D a6 y b5 b6};{rcases j3 with j3|j3;{exact _k7 9 rfl hc j a4 q K Q N g3 c n u A L D y b3 j3};{exact _k7 10 rfl hc j a4 E g2 z c B.2 u I b5 b6 h7 c5 j3}}}};{exact _k7 11 rfl hc j q N z c n u A L D I y b5 h7 b3}}};{rcases e2 with e2|e2;{rcases e9 with e9|e9;{rcases P with P|P;{exact _k4 21 rfl P a9};{rcases e8 with e8|e8;{rcases B with B|B|B;{exact _k7 12 rfl hc j M c n B u P L D y e8 e9};{exact _k1 26 rfl r B.1 L};{rcases d6 with d6|d6;{exact _k7 13 rfl hc j M c n u P L D d6 y e8 e9};{rcases f with f|f;{exact _k7 14 rfl hc j M p c n h.2 B.2 u f P b3 c5 e9};{exact _k7 15 rfl hc j K Q M p c n h.2 u f d6 b3 c5}}}};{rcases h6 with h6|h6;{exact _k7 16 rfl hc j d0 E z p c h.1 u A w P I h6 e8 c5 e9};{rcases f with f|f;{exact _k7 17 rfl hc j K N z M c n h.2 u f D I y h6};{exact _k7 18 rfl hc j G q K Q N M p c n h.2 u f D y h6}}}}};{rcases j7 with j7|j7;{rcases f with f|f;{exact _k7 19 rfl j G a3 a0 h.2 f L e2 e9};{exact _k7 20 rfl j G q K a3 a0 h.2 f L e2 e9 j7}};{rcases f with f|f;{exact _k7 19 rfl j G a3 a0 h.2 f L e2 e9};{exact _k7 21 rfl hc j G K Q a3 M c a0 n h.2 u f L D e2 e9 j7}}}};{exact _k7 22 rfl hc j K E z M p c h.1 u A I b5 e2 c5}}}};{rcases f with f|f;{rcases y with y|y;{exact _k7 23 rfl j G d0 p h.2 f y a9 c5};{exact _k7 24 rfl hc j N U z p c n h.2 u A f y b5 c5}};{rcases y with y|y;{rcases d7 with d7|d7;{exact _k7 25 rfl hc j G E p c n h.2 u f I y a9 d7 c5};{exact _k7 26 rfl hc j G S E r p c n h.2 u f I d7}};{exact _k7 27 rfl hc j G S E p c n h.2 u f I y b5 c5}}}};{rcases f with f|f;{rcases c0 with c0|c0;{rcases F with F|F;{rcases P with P|P;{exact _k4 21 rfl P a9};{rcases x with x|x;{rcases e3 with e3|e3;{exact _k7 28 rfl hc c2 r b1 U c x e3};{rcases a1 with a1|a1;{rcases y with y|y;{rcases V with V|V;{exact _k7 29 rfl hc q S a2 z c u a1 V y e3};{rcases b7 with b7|b7;{rcases f7 with f7|f7;{exact _k7 30 rfl hc S a2 z c u a1 b7 y f7 e3};{exact _k7 31 rfl hc j d0 r N a2 p c n h.2 u A f a1 x f7 e3}};{exact _k8 0 rfl hc j r N a2 p c n h.2 u A f a1 x b7 V e3}}};{exact _k8 1 rfl hc c2 b1 U p c x y c0}};{exact _k8 2 rfl hc r b1 U p c a1 x c0}}};{rcases f0 with f0|f0;{rcases d6 with d6|d6;{exact _k8 3 rfl hc j q c6 r z p c n h.2 u f P x d6};{rcases B with B|B|B;{exact _k3 28 rfl B d6};{exact _k1 26 rfl r B.1 L};{rcases k7 with k7|k7;{rcases i8 with i8|i8;{exact _k8 4 rfl hc q c6 c7 r z c u F i8 f0 k7};{exact _k8 5 rfl hc j E r U p c n h.2 B.2 u f x i8}};{exact _k8 6 rfl hc j c7 U z p c n h.2 B.2 u f f0 k7}}}};{exact _k8 7 rfl hc j q E a3 z M c a0 u A P x f0}}}};{exact _k8 8 rfl hc q c7 b8 r z p c n h.2 u f w F}};{rcases a1 with a1|a1;{exact _k8 9 rfl hc j K S l5 a2 z c n h.2 u f w a1 c0};{rcases a6 with a6|a6;{rcases f6 with f6|f6;{rcases g5 with g5|g5;{exact _k8 10 rfl a8 q c6 S a2 h.1 w a1 a6 g5 f6};{rcases x with x|x;{rcases y with y|y;{rcases V with V|V;{exact _k8 11 rfl hc q c6 b8 b1 z c n u a1 x V g5 c0};{rcases b7 with b7|b7;{rcases k1 with k1|k1;{rcases l2 with l2|l2;{exact _k8 12 rfl hc j a8 r b1 M c n h.2 u f x b7 c0 k1 l2};{exact _k8 13 rfl hc j a8 c6 S a2 z c u b7 y g5 l2}};{exact _k8 14 rfl hc j d0 r a2 p c n h.2 u f w a1 x c0 k1}};{exact _k8 15 rfl hc j a8 r a2 p c n h.2 u f x b7 V g5 c0}}};{exact _k8 16 rfl hc j b8 M p c n h.2 u f x y g5 c0}};{exact _k8 17 rfl hc j a8 q E a2 U z c n h.2 u f x c0}}};{exact _k8 18 rfl hc j q E r b1 z p c n h.2 u w a1 a6 f6}};{exact _k8 19 rfl hc j a8 K S N a2 U z c n h.2 u A f a6}}}};{rcases F with F|F;{rcases f5 with f5|f5;{exact _k8 20 rfl hc a4 q Q r U z M c n h.2 u f F c5 f5};{rcases P with P|P;{exact _k2 23 rfl P f5};{rcases x with x|x;{rcases d1 with d1|d1;{rcases I with I|I;{exact _k8 21 rfl hc U z M c h.1 u f d3 I x d1};{rcases e3 with e3|e3;{exact _k7 28 rfl hc c2 r b1 U c x e3};{rcases y with y|y;{rcases e7 with e7|e7;{exact _k8 22 rfl hc q S a2 z c u y e7 e3};{rcases V with V|V;{rcases f6 with f6|f6;{rcases i6 with i6|i6;{exact _k8 23 rfl a8 c6 E b1 h.1 f P x F i6 f6};{exact _k8 24 rfl q c6 S F V e7 i6}};{exact _k8 25 rfl hc j a8 q S E a2 z c n h.2 u I V f6}};{rcases a7 with a7|a7;{exact _k8 26 rfl hc S r N p u A I F V a7};{rcases d7 with d7|d7;{exact _k8 27 rfl hc j G r N p c n h.2 u A f x a7 d7};{exact _k8 28 rfl hc j G S r N p c n h.2 u A f I d7}}}}};{exact _k8 29 rfl hc j G N U p c n h.2 u A f I x y}}}};{rcases b7 with b7|b7;{rcases a6 with a6|a6;{exact _k8 30 rfl hc c2 S r N b1 z p c n h.2 u A b7 a6 d1};{rcases a1 with a1|a1;{rcases c3 with c3|c3;{exact _k8 31 rfl hc j r N M c n h.2 u A x b7 c3};{rcases y with y|y;{rcases k5 with k5|k5;{exact _k9 0 rfl G c2 d0 K E b1 p h.1 f F y c3 k5};{exact _k9 1 rfl hc S a2 z c u a1 b7 y k5}};{exact _k9 2 rfl hc j K a2 e1 p c n h.2 u a1 x b7 a6 y d1}}};{rcases c3 with c3|c3;{exact _k9 3 rfl hc j E r M c n h.2 u x b7 c3};{rcases y with y|y;{rcases j6 with j6|j6;{exact _k9 4 rfl hc j a8 K S a2 z c u b7 y j6 c3};{exact _k9 5 rfl G d0 E b1 p h.1 f a1 F y j6 c3 d1}};{exact _k9 6 rfl hc j K N M p c n h.2 u A x b7 y d1}}}}};{rcases c0 with c0|c0;{exact _k9 7 rfl hc c2 q S r N b1 z p c n h.2 u A c0 d1};{rcases e7 with e7|e7;{exact _k9 8 rfl hc j q K S a2 U z c n h.2 u e7 c0 d1};{rcases a7 with a7|a7;{rcases a1 with a1|a1;{rcases e0 with e0|e0;{exact _k9 9 rfl hc j q K S E r c n h.2 u a1 a7 e7 e0};{exact _k9 10 rfl hc K S E p c n h.1 u a1 b7 F a7 e7 e0}};{rcases a6 with a6|a6;{exact _k9 11 rfl hc q S r N b1 z p c n h.2 u A a1 a6 d1};{rcases V with V|V;{exact _k9 12 rfl hc j a8 q K S a2 z c n h.2 u V a6 d1};{rcases e0 with e0|e0;{exact _k9 13 rfl hc j q K S E r c n h.2 u V a7 e0};{exact _k9 14 rfl hc K S E p c n h.1 u b7 F V a7 e0}}}}};{rcases I with I|I;{rcases f9 with f9|f9;{rcases f8 with f8|f8;{rcases d9 with d9|d9;{exact _k9 15 rfl hc j q K g3 M c u x d9 f8};{exact _k3 18 rfl r N l6 g2 n h.2 A I x b7 F d9}};{exact _k9 16 rfl G p h.1 f I x b7 F f8 f9}};{exact _k9 17 rfl hc j q K z c n h.2 u x a7 d1 f9}};{exact _k9 18 rfl hc j q S r N M p c n h.2 u A I d1}}}}}}};{rcases e0 with e0|e0;{exact _k9 19 rfl hc j q Q r N c n h.2 u A f P x e0};{rcases I with I|I;{rcases y with y|y;{exact _k9 20 rfl hc q z p c n h.1 u f P I x F y e0};{exact _k9 21 rfl hc j q Q N z p c n h.2 u A f P x y}};{exact _k9 22 rfl hc j q r N z p c n h.2 u A f P I x}}}}}};{exact _k9 23 rfl hc G q c7 Q r z p c n h.2 u f w F}}}}}};{rcases b6 with b6|b6;{rcases e6 with e6|e6;{exact _k9 24 rfl hc j q K Q r N c n h.2 u A L D b4 e6};{exact _k9 25 rfl hc j q Q E r N a3 a0 h.2 u A L D b4 e6 b6}};{rcases O with O|O;{rcases e6 with e6|e6;{exact _k9 26 rfl hc j G q K Q E N p c n h.2 u b4 e6 O b6};{rcases b3 with b3|b3;{exact _k9 27 rfl hc j a4 q Q E r c n h.2 u A L D b4 e6 b3};{rcases i1 with i1|i1;{rcases a1 with a1|a1;{rcases l0 with l0|l0;{exact _k9 28 rfl hc j q K Q r g2 a2 c n h.2 u D a1 b4 l0 i1};{exact _k9 29 rfl hc j c2 q Q r g3 b1 M c u D l0}};{rcases i2 with i2|i2;{rcases e8 with e8|e8;{exact _k9 30 rfl hc j a4 q Q r a3 M c a0 n h.2 u L D b4 e8 i2};{rcases d8 with d8|d8;{exact _k9 31 rfl hc j G a8 q K Q a3 a2 p c a0 n h.2 u b4 O e8 d8 i2};{exact _k10 0 rfl hc j q Q r b1 M p c n h.2 u D a1 b4 d8}}};{exact _k10 1 rfl hc j G a8 K Q E a2 p c n u A e6 O b3 i1 i2}}};{exact _k10 2 rfl hc j G c2 q K Q E b1 p c n h.2 u O b3 i1}}}};{exact _k10 3 rfl hc j q K Q E r M c n h.2 u b4 O}}}}}}}};{exact _k10 4 rfl G K u c8};{rcases f with f|f;{exact _k10 5 rfl hc b0 q S b8 r z p c n h.2 u f w};{rcases F with F|F;{rcases f9 with f9|f9;{exact _k10 6 rfl hc b0 G S Q r z p c n h.2 u f f9};{exact _k10 7 rfl hc b0 G q S Q z c n h.2 u f F f9}};{exact _k10 8 rfl hc b0 G q Q r z p c n h.2 u f w F}}}}}}}}}}
    ·exact _k10 9 rfl hc b0 q c4 Q b8 E r a3 U z c a0 A D
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
