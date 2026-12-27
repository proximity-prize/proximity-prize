import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofF12863x417tr4
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp23cb561303r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp23cb561303r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp23cb561303r2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp23cb561303r3:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp23cb561303r4:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp23cb561303r5:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp23cb561303r6:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp23cb561303r7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp23cb561303r8:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp23cb561303r9:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp23cb561303r10:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp23cb561303r11:FQ.R:=.le (.v 3) (.k 1766)
private noncomputable def lp23cb561303r12:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 265))
private noncomputable def lp23cb561303r13:FQ.R:=.le (.mul (4) (.add (.k 574) (.k 1))) (.add (.add (.v 3) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.v 3))
private noncomputable def lp23cb561303r15:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 0) (.v 1)) (.v 2))
private noncomputable def lp23cb561303r16:FQ.R:=.le (.v 3) (.mul (16) (.k 128))
private noncomputable def lp23cb561303r17:FQ.R:=.le (.mul (2) (.add (.k 2368) (.k 1))) (.sub (.add (.v 0) (.v 1)) (.v 2))
private noncomputable def lp23cb561303r18:FQ.R:=.le (.sub (.v 3) (.v 2)) (.mul (2) (.k 832))
private noncomputable def lp23cb561303r19:FQ.R:=.le (.add (.sub (.v 0) (.v 3)) (.v 1)) (.mul (4) (.k 768))
private noncomputable def lp23cb561303r20:FQ.R:=.eq (.v 0) (.v 1)
private noncomputable def lp23cb561303r21:FQ.R:=.le (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul (2) (.neg (.k 188)))
private noncomputable def lp23cb561303r22:FQ.R:=.le (.mul (2) (.add (.k 837) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp23cb561303r23:FQ.R:=.le (.v 1) (.mul (16) (.k 128))
private noncomputable def lp23cb561303r24:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 0) (.mul (2) (.v 1))) (.v 2)) (.mul (3) (.v 3)))
private noncomputable def lp23cb561303r25:FQ.R:=.le (.mul (2) (.add (.k 838) (.k 1))) (.sub (.v 1) (.v 3))
private noncomputable def lp23cb561303r26:FQ.R:=.le (.add (.sub (.sub (.v 0) (.v 1)) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 187))
private noncomputable def lp23cb561303r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.mul (6) (.v 1))
private noncomputable def lp23cb561303r28:FQ.R:=.le (.sub (.sub (.v 3) (.v 0)) (.v 5)) (.mul (2) (.neg (.k 349)))
private noncomputable def lp23cb561303r29:FQ.R:=.le (.mul (2) (.add (.k 2263) (.k 1))) (.sub (.add (.v 2) (.v 4)) (.v 5))
private noncomputable def lp23cb561303r30:FQ.R:=.le (.v 1) (.mul (16) (.k 130))
private noncomputable def lp23cb561303r31:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp23cb561303r32:FQ.R:=.le (.k 2048) (.v 1)
private noncomputable def lp23cb561303r33:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp23cb561303r34:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r35:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp23cb561303r36:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 3)) (.mul (2) (.k 436))
private noncomputable def lp23cb561303r37:FQ.R:=.le (.mul (2) (.add (.neg (.k 197)) (.k 1))) (.sub (.sub (.v 5) (.v 2)) (.v 3))
private noncomputable def lp23cb561303r38:FQ.R:=.eq (.v 1) (.v 2)
private noncomputable def lp23cb561303r39:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (6) (.v 2))
private noncomputable def lp23cb561303r40:FQ.R:=.le (.sub (.add (.v 3) (.v 5)) (.v 0)) (.mul (2) (.k 2368))
private noncomputable def lp23cb561303r41:FQ.R:=.le (.sub (.sub (.v 4) (.v 1)) (.v 0)) (.mul (2) (.neg (.k 196)))
private noncomputable def lp23cb561303r42:FQ.R:=.le (.mul (2) (.add (.k 438) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1))) (.v 0))
private noncomputable def lp23cb561303r43:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 3)) (.mul (2) (.k 451))
private noncomputable def lp23cb561303r44:FQ.R:=.le (.mul (2) (.add (.neg (.k 192)) (.k 1))) (.sub (.sub (.v 5) (.v 2)) (.v 3))
private noncomputable def lp23cb561303r45:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def lp23cb561303r46:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp23cb561303r47:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 0)
private noncomputable def lp23cb561303r48:FQ.R:=.le (.mul (2) (.add (.neg (.k 470)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 5)))
private noncomputable def lp23cb561303r49:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 4)) (.v 3)) (.mul (2) (.v 5))) (.mul (4) (.k 190))
private noncomputable def lp23cb561303r50:FQ.R:=.le (.sub (.sub (.v 3) (.v 0)) (.v 5)) (.mul (2) (.neg (.k 190)))
private noncomputable def lp23cb561303r51:FQ.R:=.le (.mul (2) (.add (.k 2412) (.k 1))) (.sub (.add (.v 2) (.v 4)) (.v 5))
private noncomputable def lp23cb561303r52:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 5)))
private noncomputable def lp23cb561303r53:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 0)
private noncomputable def lp23cb561303r54:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 4)) (.v 3)) (.mul (2) (.v 5))) (.mul (4) (.k 189))
private noncomputable def lp23cb561303r55:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp23cb561303r56:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp23cb561303r57:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp23cb561303r58:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp23cb561303r59:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp23cb561303r60:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp23cb561303r61:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lp23cb561303r62:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.v 4))
private noncomputable def lp23cb561303r63:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r64:FQ.R:=.le (.mul (2) (.add (.k 2237) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r65:FQ.R:=.le (.v 4) (.mul (16) (.k 129))
private noncomputable def lp23cb561303r66:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def lp23cb561303r67:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (6) (.v 1))
private noncomputable def lp23cb561303r68:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 6) (.v 5)) (.v 3))
private noncomputable def lp23cb561303r69:FQ.R:=.le (.mul (4) (.add (.k 437) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r70:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 699))
private noncomputable def lp23cb561303r71:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r72:FQ.R:=.le (.mul (2) (.add (.k 2289) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r73:FQ.R:=.le (.v 4) (.mul (16) (.k 132))
private noncomputable def lp23cb561303r74:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp23cb561303r75:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp23cb561303r76:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp23cb561303r77:FQ.R:=.le (.v 6) (.k 1766)
private noncomputable def lp23cb561303r78:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 439))
private noncomputable def lp23cb561303r79:FQ.R:=.le (.mul (4) (.add (.k 573) (.k 1))) (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r80:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (6) (.v 0))
private noncomputable def lp23cb561303r81:FQ.R:=.le (.sub (.add (.v 5) (.v 2)) (.v 6)) (.mul (2) (.k 2368))
private noncomputable def lp23cb561303r82:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 5) (.v 4)) (.v 2))
private noncomputable def lp23cb561303r83:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 440)))
private noncomputable def lp23cb561303r84:FQ.R:=.le (.mul (2) (.add (.neg (.k 440)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 6)))
private noncomputable def lp23cb561303r85:FQ.R:=.le (.mul (2) (.add (.neg (.k 196)) (.k 1))) (.sub (.sub (.v 4) (.v 1)) (.v 6))
private noncomputable def lp23cb561303r86:FQ.R:=.le (.sub (.add (.v 5) (.v 2)) (.v 6)) (.mul (2) (.k 2373))
private noncomputable def lp23cb561303r87:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 455)))
private noncomputable def lp23cb561303r88:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2373))
private noncomputable def lp23cb561303r89:FQ.R:=.le (.mul (4) (.add (.k 191) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r90:FQ.R:=.le (.mul (2) (.add (.k 450) (.k 1))) (.sub (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1))) (.v 6))
private noncomputable def lp23cb561303r91:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 578))
private noncomputable def lp23cb561303r92:FQ.R:=.le (.sub (.add (.v 6) (.v 3)) (.v 0)) (.mul (2) (.k 2373))
private noncomputable def lp23cb561303r93:FQ.R:=.le (.mul (4) (.add (.k 191) (.k 1))) (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r94:FQ.R:=.le (.mul (4) (.add (.k 578) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r95:FQ.R:=.le (.mul (2) (.add (.neg (.k 455)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r96:FQ.R:=.le (.mul (4) (.add (.k 579) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r97:FQ.R:=.le (.mul (4) (.add (.k 581) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r98:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 462))
private noncomputable def lp23cb561303r99:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 837))
private noncomputable def lp23cb561303r100:FQ.R:=.le (.mul (4) (.add (.k 583) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r101:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 466))
private noncomputable def lp23cb561303r102:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 187))
private noncomputable def lp23cb561303r103:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 465)))
private noncomputable def lp23cb561303r104:FQ.R:=.le (.mul (4) (.add (.k 187) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r105:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2384))
private noncomputable def lp23cb561303r106:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp23cb561303r107:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp23cb561303r108:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp23cb561303r109:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp23cb561303r110:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4))) (.v 0)) (.mul (2) (.k 466))
private noncomputable def lp23cb561303r111:FQ.R:=.le (.mul (2) (.add (.k 279) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp23cb561303r112:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 467)))
private noncomputable def lp23cb561303r113:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2389))
private noncomputable def lp23cb561303r114:FQ.R:=.eq (.v 2) (.v 5)
private noncomputable def lp23cb561303r115:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 4)) (.v 1))) (.mul (6) (.v 5))
private noncomputable def lp23cb561303r116:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r117:FQ.R:=.le (.mul (2) (.add (.k 468) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def lp23cb561303r118:FQ.R:=.le (.sub (.add (.v 6) (.v 1)) (.v 0)) (.mul (2) (.k 2411))
private noncomputable def lp23cb561303r119:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r120:FQ.R:=.le (.mul (2) (.add (.k 2411) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r121:FQ.R:=.le (.v 4) (.mul (16) (.k 130))
private noncomputable def lp23cb561303r122:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul (2) (.neg (.k 190)))
private noncomputable def lp23cb561303r123:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 471)))
private noncomputable def lp23cb561303r124:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2412))
private noncomputable def lp23cb561303r125:FQ.R:=.le (.mul (2) (.add (.k 282) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp23cb561303r126:FQ.R:=.le (.mul (2) (.add (.neg (.k 471)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 1)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r127:FQ.R:=.le (.mul (4) (.add (.k 585) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r128:FQ.R:=.le (.mul (2) (.add (.neg (.k 467)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r129:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 0))) (.mul (4) (.k 188))
private noncomputable def lp23cb561303r130:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0))
private noncomputable def lp23cb561303r131:FQ.R:=.le (.mul (4) (.add (.k 188) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r132:FQ.R:=.le (.sub (.add (.v 6) (.v 1)) (.v 0)) (.mul (2) (.k 2393))
private noncomputable def lp23cb561303r133:FQ.R:=.le (.mul (2) (.add (.neg (.k 467)) (.k 1))) (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6)))
private noncomputable def lp23cb561303r134:FQ.R:=.le (.mul (2) (.add (.k 2393) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r135:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 3)) (.mul (2) (.v 1))) (.v 6))
private noncomputable def lp23cb561303r136:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 4)
private noncomputable def lp23cb561303r137:FQ.R:=.le (.add (.add (.v 5) (.v 2)) (.mul (2) (.v 6))) (.mul (4) (.k 589))
private noncomputable def lp23cb561303r138:FQ.R:=.le (.mul (4) (.add (.k 582) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r139:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 3) (.mul (2) (.v 5))) (.v 4)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r140:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 838))
private noncomputable def lp23cb561303r141:FQ.R:=.le (.mul (2) (.add (.k 838) (.k 1))) (.sub (.v 3) (.v 6))
private noncomputable def lp23cb561303r142:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2379))
private noncomputable def lp23cb561303r143:FQ.R:=.le (.mul (2) (.add (.k 2379) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r144:FQ.R:=.le (.v 4) (.mul (16) (.k 128))
private noncomputable def lp23cb561303r145:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 460)))
private noncomputable def lp23cb561303r146:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2391))
private noncomputable def lp23cb561303r147:FQ.R:=.le (.mul (2) (.add (.k 2391) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r148:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r149:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 463)))
private noncomputable def lp23cb561303r150:FQ.R:=.le (.sub (.add (.v 5) (.v 0)) (.v 6)) (.mul (2) (.k 2392))
private noncomputable def lp23cb561303r151:FQ.R:=.le (.mul (2) (.add (.k 2392) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lp23cb561303r152:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r153:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp23cb561303r154:FQ.R:=.le (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 2))) (.v 6)) (.mul (2) (.k 454))
private noncomputable def lp23cb561303r155:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 5)) (.v 4)) (.mul (2) (.v 6))) (.mul (4) (.k 190))
private noncomputable def lp23cb561303r156:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp23cb561303r157:FQ.R:=.eq (.v 1) (.v 5)
private noncomputable def lp23cb561303r158:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 2)) (.v 0))) (.mul (6) (.v 5))
private noncomputable def lp23cb561303r159:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp23cb561303r160:FQ.R:=.le (.sub (.sub (.v 2) (.v 1)) (.v 3)) (.mul (2) (.neg (.k 197)))
private noncomputable def lp23cb561303r161:FQ.R:=.le (.mul (2) (.add (.k 827) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp23cb561303r162:FQ.R:=.le (.v 5) (.k 1768)
private noncomputable def lp23cb561303r163:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 5) (.v 6)) (.v 7))
private noncomputable def lp23cb561303r164:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 262))
private noncomputable def lp23cb561303r165:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 6)) (.v 1)) (.mul (2) (.v 3))) (.mul (4) (.k 196))
private noncomputable def lp23cb561303r166:FQ.R:=.le (.v 6) (.k 1768)
private noncomputable def lp23cb561303r167:FQ.R:=.le (.sub (.sub (.v 2) (.v 1)) (.v 3)) (.mul (2) (.neg (.k 192)))
private noncomputable def lp23cb561303r168:FQ.R:=.le (.mul (2) (.add (.k 832) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lp23cb561303r169:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp23cb561303r170:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp23cb561303r171:FQ.R:=.eq (.v 4) (.v 6)
private noncomputable def lp23cb561303r172:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 5)) (.v 3))) (.mul (6) (.v 6))
private noncomputable def lp23cb561303r173:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r174:FQ.R:=.le (.v 7) (.k 1768)
private noncomputable def lp23cb561303r175:FQ.R:=.le (.mul (2) (.add (.k 451) (.k 1))) (.sub (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4))) (.v 2))
private noncomputable def lp23cb561303r176:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 6)
private noncomputable def lp23cb561303r177:FQ.R:=.le (.mul (2) (.add (.k 2373) (.k 1))) (.sub (.add (.v 3) (.v 5)) (.v 6))
private noncomputable def lp23cb561303r178:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 1))) (.v 6)) (.mul (2) (.k 459))
private noncomputable def lp23cb561303r179:FQ.R:=.le (.v 2) (.mul (16) (.k 128))
private noncomputable def lp23cb561303r180:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp23cb561303r181:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp23cb561303r182:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp23cb561303r183:FQ.R:=.le (.k 2048) (.v 6)
private noncomputable def lp23cb561303r184:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lp23cb561303r185:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lp23cb561303r186:FQ.R:=.le (.v 6) (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5)))
private noncomputable def lp23cb561303r187:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp23cb561303r188:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp23cb561303r189:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp23cb561303r190:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp23cb561303r191:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lp23cb561303r192:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lp23cb561303r193:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lp23cb561303r194:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lp23cb561303r195:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lp23cb561303r196:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp23cb561303r197:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 4))
private noncomputable def lp23cb561303r198:FQ.R:=.eq (.v 5) (.v 7)
private noncomputable def lp23cb561303r199:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 6))) (.mul (6) (.v 7))
private noncomputable def lp23cb561303r200:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r201:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2224))
private noncomputable def lp23cb561303r202:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp23cb561303r203:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 3))
private noncomputable def lp23cb561303r204:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 4))
private noncomputable def lp23cb561303r205:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lp23cb561303r206:FQ.R:=.le (.mul (2) (.add (.k 2224) (.k 1))) (.sub (.add (.v 8) (.v 6)) (.v 3))
private noncomputable def lp23cb561303r207:FQ.R:=.le (.add (.add (.v 8) (.v 1)) (.mul (2) (.v 3))) (.mul (4) (.k 428))
private noncomputable def lp23cb561303r208:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp23cb561303r209:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 3))
private noncomputable def lp23cb561303r210:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 2)) (.v 4))
private noncomputable def lp23cb561303r211:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lp23cb561303r212:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 429))
private noncomputable def lp23cb561303r213:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r214:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2237))
private noncomputable def lp23cb561303r215:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lp23cb561303r216:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 0))
private noncomputable def lp23cb561303r217:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 7)
private noncomputable def lp23cb561303r218:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 433))
private noncomputable def lp23cb561303r219:FQ.R:=.le (.mul (4) (.add (.k 347) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lp23cb561303r220:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 434))
private noncomputable def lp23cb561303r221:FQ.R:=.eq (.v 5) (.v 6)
private noncomputable def lp23cb561303r222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8))) (.mul (6) (.v 6))
private noncomputable def lp23cb561303r223:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 349)))
private noncomputable def lp23cb561303r224:FQ.R:=.le (.sub (.add (.v 7) (.v 8)) (.v 0)) (.mul (2) (.k 2263))
private noncomputable def lp23cb561303r225:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 8) (.v 4)) (.v 6))
private noncomputable def lp23cb561303r226:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 437))
private noncomputable def lp23cb561303r227:FQ.R:=.le (.mul (4) (.add (.k 351) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lp23cb561303r228:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 439))
private noncomputable def lp23cb561303r229:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r230:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2289))
private noncomputable def lp23cb561303r231:FQ.R:=.le (.k 2048) (.v 3)
private noncomputable def lp23cb561303r232:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 5)) (.v 6))) (.mul (6) (.v 3))
private noncomputable def lp23cb561303r233:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r234:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp23cb561303r235:FQ.R:=.le (.v 4) (.k 1768)
private noncomputable def lp23cb561303r236:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 274))
private noncomputable def lp23cb561303r237:FQ.R:=.le (.add (.sub (.sub (.v 6) (.v 5)) (.v 1)) (.mul (2) (.v 7))) (.mul (4) (.k 189))
private noncomputable def lp23cb561303r238:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp23cb561303r239:FQ.R:=.eq (.v 1) (.v 6)
private noncomputable def lp23cb561303r240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 0))) (.mul (6) (.v 6))
private noncomputable def lp23cb561303r241:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 5)))
private noncomputable def lp23cb561303r242:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 4)))
private noncomputable def lp23cb561303r243:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 4))) (.mul (2) (.neg (.k 452)))
private noncomputable def lp23cb561303r244:FQ.R:=.le (.k 2048) (.v 0)
private noncomputable def lp23cb561303r245:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp23cb561303r246:FQ.R:=.eq (.v 2) (.v 0)
private noncomputable def lp23cb561303r247:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (6) (.v 0))
private noncomputable def lp23cb561303r248:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r249:FQ.R:=.le (.v 7) (.k 1766)
private noncomputable def lp23cb561303r250:FQ.R:=.le (.mul (4) (.add (.k 575) (.k 1))) (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 5)))
private noncomputable def lp23cb561303r251:FQ.R:=.le (.v 3) (.v 4)
private noncomputable def lp23cb561303r252:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 6))
private noncomputable def lp23cb561303r253:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 0))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def lp23cb561303r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 6)) (.v 5))) (.mul (6) (.v 3))
private noncomputable def lp23cb561303r255:FQ.R:=.le (.sub (.add (.v 8) (.v 5)) (.v 0)) (.mul (2) (.k 2368))
private noncomputable def lp23cb561303r256:FQ.R:=.le (.mul (2) (.add (.k 262) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp23cb561303r257:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 3)
private noncomputable def lp23cb561303r258:FQ.R:=.le (.mul (4) (.add (.k 580) (.k 1))) (.add (.add (.v 7) (.v 3)) (.mul (2) (.v 5)))
private noncomputable def lp23cb561303r259:FQ.R:=.le (.sub (.add (.v 8) (.v 5)) (.v 0)) (.mul (2) (.k 2373))
private noncomputable def lp23cb561303r260:FQ.R:=.le (.mul (2) (.add (.k 271) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp23cb561303r261:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 582))
private noncomputable def lp23cb561303r262:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul (2) (.neg (.k 188)))
private noncomputable def lp23cb561303r263:FQ.R:=.le (.mul (2) (.add (.k 462) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 7))
private noncomputable def lp23cb561303r264:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 7))
private noncomputable def lp23cb561303r265:FQ.R:=.le (.mul (4) (.add (.k 187) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp23cb561303r266:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 585))
private noncomputable def lp23cb561303r267:FQ.R:=.le (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 7))) (.mul (2) (.neg (.k 467)))
private noncomputable def lp23cb561303r268:FQ.R:=.le (.mul (2) (.add (.k 2389) (.k 1))) (.sub (.add (.v 6) (.v 1)) (.v 7))
private noncomputable def lp23cb561303r269:FQ.R:=.le (.add (.add (.v 6) (.v 3)) (.mul (2) (.v 7))) (.mul (4) (.k 586))
private noncomputable def lp23cb561303r270:FQ.R:=.eq (.v 4) (.v 7)
private noncomputable def lp23cb561303r271:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 3))) (.mul (6) (.v 7))
private noncomputable def lp23cb561303r272:FQ.R:=.le (.sub (.sub (.v 5) (.v 4)) (.v 0)) (.mul (2) (.neg (.k 190)))
private noncomputable def lp23cb561303r273:FQ.R:=.le (.sub (.add (.v 8) (.v 3)) (.v 0)) (.mul (2) (.k 2410))
private noncomputable def lp23cb561303r274:FQ.R:=.eq (.v 2) (.v 6)
private noncomputable def lp23cb561303r275:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (6) (.v 6))
private noncomputable def lp23cb561303r276:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 5))))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r277:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r278:FQ.R:=.le (.v 9) (.k 2848)
private noncomputable def lp23cb561303r279:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2370))
private noncomputable def lp23cb561303r280:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 0))) (.v 2)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 5))))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r281:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 4)))
private noncomputable def lp23cb561303r282:FQ.R:=.le (.mul (2) (.add (.k 2370) (.k 1))) (.sub (.add (.v 7) (.v 0)) (.v 4))
private noncomputable def lp23cb561303r283:FQ.R:=.le (.v 9) (.k 2874)
private noncomputable def lp23cb561303r284:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2369))
private noncomputable def lp23cb561303r285:FQ.R:=.le (.mul (2) (.add (.k 2369) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lp23cb561303r286:FQ.R:=.le (.mul (2) (.add (.neg (.k 452)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r287:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 192)))
private noncomputable def lp23cb561303r288:FQ.R:=.le (.v 9) (.k 2900)
private noncomputable def lp23cb561303r289:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2368))
private noncomputable def lp23cb561303r290:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul (2) (.neg (.k 192)))
private noncomputable def lp23cb561303r291:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 4))) (.mul (2) (.neg (.k 449)))
private noncomputable def lp23cb561303r292:FQ.R:=.le (.mul (2) (.add (.k 2368) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lp23cb561303r293:FQ.R:=.le (.mul (2) (.add (.neg (.k 449)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r294:FQ.R:=.le (.sub (.sub (.v 4) (.v 2)) (.v 0)) (.mul (2) (.neg (.k 197)))
private noncomputable def lp23cb561303r295:FQ.R:=.le (.v 9) (.k 3030)
private noncomputable def lp23cb561303r296:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2363))
private noncomputable def lp23cb561303r297:FQ.R:=.le (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul (2) (.neg (.k 197)))
private noncomputable def lp23cb561303r298:FQ.R:=.le (.add (.sub (.sub (.v 0) (.mul (2) (.v 3))) (.v 2)) (.mul (3) (.v 4))) (.mul (2) (.neg (.k 434)))
private noncomputable def lp23cb561303r299:FQ.R:=.le (.mul (2) (.add (.k 2363) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lp23cb561303r300:FQ.R:=.le (.mul (2) (.add (.neg (.k 434)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r301:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lp23cb561303r302:FQ.R:=.le (.k 2048) (.v 2)
private noncomputable def lp23cb561303r303:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.v 5))
private noncomputable def lp23cb561303r304:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 6))) (.mul (5) (.v 7))) (.k 2))
private noncomputable def lp23cb561303r305:FQ.R:=.eq (.v 4) (.v 2)
private noncomputable def lp23cb561303r306:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 3))) (.mul (6) (.v 2))
private noncomputable def lp23cb561303r307:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 9)) (.mul (2) (.v 7)))
private noncomputable def lp23cb561303r308:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def lp23cb561303r309:FQ.R:=.le (.mul (2) (.add (.k 265) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp23cb561303r310:FQ.R:=.le (.v 8) (.k 1765)
private noncomputable def lp23cb561303r311:FQ.R:=.le (.add (.v 2) (.v 3)) (.v 4)
private noncomputable def lp23cb561303r312:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 0)) (.v 7))
private noncomputable def lp23cb561303r313:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp23cb561303r314:FQ.R:=.eq (.v 6) (.v 8)
private noncomputable def lp23cb561303r315:FQ.R:=.eq (.mul (4) (.add (.sub (.v 9) (.v 7)) (.v 5))) (.mul (6) (.v 8))
private noncomputable def lp23cb561303r316:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp23cb561303r317:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp23cb561303r318:FQ.R:=.le (.v 9) (.k 1766)
private noncomputable def lp23cb561303r319:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 8)
private noncomputable def lp23cb561303r320:FQ.R:=.le (.mul (2) (.add (.k 274) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp23cb561303r321:FQ.R:=.le (.v 8) (.k 1767)
private noncomputable def lp23cb561303r322:FQ.R:=.le (.v 9) (.k 1768)
private noncomputable def lp23cb561303r323:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 4))) (.mul (4) (.k 582))
private noncomputable def lp23cb561303r324:FQ.R:=.le (.v 9) (.k 2840)
private noncomputable def lp23cb561303r325:FQ.R:=.le (.v 9) (.k 2842)
private noncomputable def lp23cb561303r326:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2409))
private noncomputable def lp23cb561303r327:FQ.R:=.le (.mul (2) (.add (.k 2409) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lp23cb561303r328:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2))) (.v 0)) (.mul (2) (.k 468))
private noncomputable def lp23cb561303r329:FQ.R:=.le (.add (.add (.v 7) (.v 2)) (.mul (2) (.v 4))) (.mul (4) (.k 583))
private noncomputable def lp23cb561303r330:FQ.R:=.le (.v 9) (.k 2814)
private noncomputable def lp23cb561303r331:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r332:FQ.R:=.le (.mul (4) (.add (.k 187) (.k 1))) (.add (.sub (.sub (.v 1) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r333:FQ.R:=.le (.v 9) (.k 2788)
private noncomputable def lp23cb561303r334:FQ.R:=.le (.v 9) (.k 2858)
private noncomputable def lp23cb561303r335:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2389))
private noncomputable def lp23cb561303r336:FQ.R:=.le (.mul (2) (.add (.k 2389) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lp23cb561303r337:FQ.R:=.le (.mul (2) (.add (.neg (.k 460)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r338:FQ.R:=.le (.v 9) (.k 2832)
private noncomputable def lp23cb561303r339:FQ.R:=.le (.sub (.add (.v 7) (.v 1)) (.v 0)) (.mul (2) (.k 2390))
private noncomputable def lp23cb561303r340:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 6)
private noncomputable def lp23cb561303r341:FQ.R:=.le (.mul (2) (.add (.k 2390) (.k 1))) (.sub (.add (.v 7) (.v 1)) (.v 0))
private noncomputable def lp23cb561303r342:FQ.R:=.le (.mul (2) (.add (.neg (.k 463)) (.k 1))) (.add (.sub (.sub (.v 1) (.mul (2) (.v 4))) (.v 3)) (.mul (3) (.v 0)))
private noncomputable def lp23cb561303r343:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lp23cb561303r344:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp23cb561303r345:FQ.R:=.eq (.v 3) (.v 7)
private noncomputable def lp23cb561303r346:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 2))) (.mul (6) (.v 7))
private noncomputable def lp23cb561303r347:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 9)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r348:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 7)
private noncomputable def lp23cb561303r349:FQ.R:=.le (.mul (2) (.add (.k 277) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lp23cb561303r350:FQ.R:=.le (.v 8) (.k 1781)
private noncomputable def lp23cb561303r351:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 3))) (.v 1)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 1))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 9)) (.mul (2) (.v 6))))) (.mul (2) (.v 10))
private noncomputable def lp23cb561303r352:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 282))
private noncomputable def lp23cb561303r353:FQ.R:=.le (.v 10) (.k 2842)
private noncomputable def lp23cb561303r354:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 7)
private noncomputable def lp23cb561303r355:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp23cb561303r356:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 2))) (.v 0)) (.v 5))) (.mul (15) (.v 5))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 0))) (.mul (20) (.sub (.add (.mul (3) (.v 5)) (.v 9)) (.mul (2) (.v 6))))) (.mul (2) (.v 10))
private noncomputable def lp23cb561303r357:FQ.R:=.le (.v 10) (.k 2858)
private noncomputable def lp23cb561303r358:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul (2) (.v 4))) (.v 0)) (.mul (3) (.v 5))) (.mul (2) (.neg (.k 460)))
private noncomputable def lp23cb561303r359:FQ.R:=.le (.mul (2) (.add (.k 2391) (.k 1))) (.sub (.add (.v 8) (.v 2)) (.v 5))
private noncomputable def lp23cb561303r360:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 276))
private noncomputable def lp23cb561303r361:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 277))
private noncomputable def lp23cb561303r362:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (-5380379045) (.v 3))) (.mul (40000000200) (.sub (.v 4) (.v 5)))) (.mul (-34619620755) (.v 6))) (.mul (-5380379245) (.sub (.v 7) (.v 5)))) (.mul (40000000000) (.v 8))) (.mul (2671229928) (.v 9))) (.mul (3999714577) (.v 10))) (.mul (10) (.v 11))) (.mul (1226883065) (.v 12))) (.mul (3786808896) (.v 13))) (.k 0)
private noncomputable def lp23cb561303r363:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp23cb561303r364:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp23cb561303r365:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp23cb561303r366:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp23cb561303r367:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp23cb561303r368:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp23cb561303r369:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp23cb561303r370:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp23cb561303r371:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp23cb561303r372:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp23cb561303r373:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp23cb561303r374:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp23cb561303r375:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lp23cb561303r376:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def lp23cb561303r377:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp23cb561303r378:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp23cb561303r379:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp23cb561303r380:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp23cb561303r381:FQ.R:=.le (.k 2048) (.v 14)
private noncomputable def lp23cb561303r382:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp23cb561303r383:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp23cb561303r384:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def lp23cb561303r385:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp23cb561303r386:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp23cb561303r387:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp23cb561303r388:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp23cb561303r389:FQ.R:=.le (.v 14) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp23cb561303r390:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp23cb561303r391:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp23cb561303r392:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp23cb561303r393:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp23cb561303r394:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp23cb561303r395:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp23cb561303r396:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp23cb561303r397:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp23cb561303r398:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r399:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp23cb561303r400:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp23cb561303r401:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 426))
private noncomputable def lp23cb561303r402:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp23cb561303r403:FQ.R:=.le (.mul (2) (.add (.k 426) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r404:FQ.R:=.le (.v 14) (.mul (16) (.k 128))
private noncomputable def lp23cb561303r405:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 14)
private noncomputable def lp23cb561303r406:FQ.R:=.le (.add (.k 690) (.k 1)) (.v 15)
private noncomputable def lp23cb561303r407:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 430))
private noncomputable def lp23cb561303r408:FQ.R:=.le (.mul (2) (.add (.k 430) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r409:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 172))
private noncomputable def lp23cb561303r410:FQ.R:=.le (.mul (2) (.add (.k 432) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r411:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp23cb561303r412:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp23cb561303r413:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp23cb561303r414:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp23cb561303r415:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp23cb561303r416:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp23cb561303r417:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r418:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r419:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r420:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r421:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (40000003000) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (-5380379045) (.v 3))) (.mul (40000000200) (.sub (.v 4) (.v 5)))) (.mul (-34619620755) (.v 6))) (.mul (-5380379245) (.sub (.v 7) (.v 5)))) (.mul (40000000000) (.v 8))) (.mul (120) (.v 6))) (.mul (2671229928) (.v 9))) (.mul (3999714577) (.v 10))) (.mul (-16267958749) (.v 11))) (.mul (10) (.v 12))) (.mul (1226883065) (.v 13))) (.mul (3786808896) (.v 14))) (.k 0)
private noncomputable def lp23cb561303r422:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def lp23cb561303r423:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def lp23cb561303r424:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp23cb561303r425:FQ.R:=.le (.sub (.v 11) (.v 15)) (.v 8)
private noncomputable def lp23cb561303r426:FQ.R:=.le (.k 2048) (.v 15)
private noncomputable def lp23cb561303r427:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp23cb561303r428:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def lp23cb561303r429:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def lp23cb561303r430:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp23cb561303r431:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp23cb561303r432:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp23cb561303r433:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp23cb561303r434:FQ.R:=.eq (.v 11) (.v 15)
private noncomputable def lp23cb561303r435:FQ.R:=.le (.mul (4) (.v 15)) (.v 13)
private noncomputable def lp23cb561303r436:FQ.R:=.le (.mul (3) (.v 15)) (.v 14)
private noncomputable def lp23cb561303r437:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp23cb561303r438:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp23cb561303r439:FQ.R:=.le (.neg (.v 15)) (.v 14)
private noncomputable def lp23cb561303r440:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp23cb561303r441:FQ.R:=.le (.mul (2) (.v 15)) (.v 11)
private noncomputable def lp23cb561303r442:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp23cb561303r443:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lp23cb561303r444:FQ.R:=.le (.add (.k 2874) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r445:FQ.R:=.le (.mul (2) (.add (.k 451) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r446:FQ.R:=.le (.v 15) (.mul (16) (.k 128))
private noncomputable def lp23cb561303r447:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp23cb561303r448:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 344))
private noncomputable def lp23cb561303r449:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r450:FQ.R:=.le (.mul (2) (.add (.k 344) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def lp23cb561303r451:FQ.R:=.le (.v 15) (.k 690)
private noncomputable def lp23cb561303r452:FQ.R:=.le (.mul (2) (.add (.k 172) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp23cb561303r453:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 346))
private noncomputable def lp23cb561303r454:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def lp23cb561303r455:FQ.R:=.le (.mul (2) (.add (.k 346) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def lp23cb561303r456:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 432))
private noncomputable def lp23cb561303r457:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp23cb561303r458:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp23cb561303r459:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp23cb561303r460:FQ.R:=.le (.v 15) (.v 11)
private noncomputable def lp23cb561303r461:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 13)
private noncomputable def lp23cb561303r462:FQ.R:=.le (.sub (.v 16) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lp23cb561303r463:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lp23cb561303r464:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp23cb561303r465:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lp23cb561303r466:FQ.R:=.le (.mul (2) (.v 15)) (.v 13)
private noncomputable def lp23cb561303r467:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp23cb561303r468:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lp23cb561303r469:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp23cb561303r470:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp23cb561303r471:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp23cb561303r472:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp23cb561303r473:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp23cb561303r474:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 15))
private noncomputable def lp23cb561303r475:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp23cb561303r476:FQ.R:=.le (.k 2048) (.v 16)
private noncomputable def lp23cb561303r477:FQ.R:=.le (.v 16) (.v 11)
private noncomputable def lp23cb561303r478:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp23cb561303r479:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lp23cb561303r480:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 16))
private noncomputable def lp23cb561303r481:FQ.R:=.le (.neg (.v 16)) (.v 14)
private noncomputable def lp23cb561303r482:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 15))
private noncomputable def lp23cb561303r483:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 333))
private noncomputable def lp23cb561303r484:FQ.R:=.le (.mul (4) (.add (.k 333) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r485:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6)) (.mul (2) (.k 102))
private noncomputable def lp23cb561303r486:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r487:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp23cb561303r488:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp23cb561303r489:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 686))
private noncomputable def lp23cb561303r490:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp23cb561303r491:FQ.R:=.le (.mul (4) (.add (.k 686) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp23cb561303r492:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 768))
private noncomputable def lp23cb561303r493:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 3) (.v 4)) (.v 7))
private noncomputable def lp23cb561303r494:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 342))
private noncomputable def lp23cb561303r495:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp23cb561303r496:FQ.R:=.le (.mul (4) (.add (.k 428) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r497:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 343))
private noncomputable def lp23cb561303r498:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r499:FQ.R:=.le (.mul (4) (.add (.k 429) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r500:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 344))
private noncomputable def lp23cb561303r501:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r502:FQ.R:=.le (.mul (4) (.add (.k 433) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r503:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 347))
private noncomputable def lp23cb561303r504:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 15)
private noncomputable def lp23cb561303r505:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 702))
private noncomputable def lp23cb561303r506:FQ.R:=.le (.mul (4) (.add (.k 702) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp23cb561303r507:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 786))
private noncomputable def lp23cb561303r508:FQ.R:=.le (.mul (2) (.add (.k 699) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp23cb561303r509:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2276))
private noncomputable def lp23cb561303r510:FQ.R:=.le (.mul (2) (.add (.k 2276) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r511:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 438))
private noncomputable def lp23cb561303r512:FQ.R:=.le (.mul (4) (.add (.k 438) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r513:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 351))
private noncomputable def lp23cb561303r514:FQ.R:=.le (.mul (4) (.add (.k 439) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r515:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 352))
private noncomputable def lp23cb561303r516:FQ.R:=.le (.mul (16) (.add (.k 132) (.k 1))) (.v 15)
private noncomputable def lp23cb561303r517:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 355))
private noncomputable def lp23cb561303r518:FQ.R:=.le (.mul (4) (.add (.k 355) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r519:FQ.R:=.le (.mul (4) (.add (.k 434) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r520:FQ.R:=.le (.mul (2) (.add (.neg (.k 349)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lp23cb561303r521:FQ.R:=.le (.mul (4) (.add (.k 347) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r522:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp23cb561303r523:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp23cb561303r524:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r525:FQ.R:=.le (.v 9) (.k 6773)
private noncomputable def lp23cb561303r526:FQ.R:=.le (.add (.k 6773) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r527:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp23cb561303r528:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp23cb561303r529:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 15)
private noncomputable def lp23cb561303r530:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 430))
private noncomputable def lp23cb561303r531:FQ.R:=.le (.mul (4) (.add (.k 430) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r532:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp23cb561303r533:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r534:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp23cb561303r535:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp23cb561303r536:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r537:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp23cb561303r538:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 582))
private noncomputable def lp23cb561303r539:FQ.R:=.le (.v 9) (.k 2770)
private noncomputable def lp23cb561303r540:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 574))
private noncomputable def lp23cb561303r541:FQ.R:=.le (.v 9) (.k 2978)
private noncomputable def lp23cb561303r542:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 573))
private noncomputable def lp23cb561303r543:FQ.R:=.le (.v 9) (.k 3004)
private noncomputable def lp23cb561303r544:FQ.R:=.le (.v 3) (.k 1764)
private noncomputable def lp23cb561303r545:FQ.R:=.le (.add (.k 1764) (.k 1)) (.v 3)
private noncomputable def lp23cb561303r546:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2363))
private noncomputable def lp23cb561303r547:FQ.R:=.le (.mul (2) (.add (.k 2363) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r548:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 827))
private noncomputable def lp23cb561303r549:FQ.R:=.le (.add (.k 3004) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r550:FQ.R:=.le (.mul (2) (.add (.k 436) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r551:FQ.R:=.le (.v 16) (.k 528)
private noncomputable def lp23cb561303r552:FQ.R:=.le (.mul (2) (.add (.k 439) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r553:FQ.R:=.le (.add (.k 2978) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r554:FQ.R:=.le (.add (.k 528) (.k 1)) (.v 16)
private noncomputable def lp23cb561303r555:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 575))
private noncomputable def lp23cb561303r556:FQ.R:=.le (.v 9) (.k 2952)
private noncomputable def lp23cb561303r557:FQ.R:=.le (.add (.k 1765) (.k 1)) (.v 3)
private noncomputable def lp23cb561303r558:FQ.R:=.le (.add (.k 1766) (.k 1)) (.v 3)
private noncomputable def lp23cb561303r559:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2368))
private noncomputable def lp23cb561303r560:FQ.R:=.le (.mul (4) (.add (.k 196) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r561:FQ.R:=.le (.v 3) (.k 1768)
private noncomputable def lp23cb561303r562:FQ.R:=.le (.mul (2) (.add (.k 2368) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r563:FQ.R:=.le (.v 16) (.k 546)
private noncomputable def lp23cb561303r564:FQ.R:=.le (.mul (2) (.add (.k 454) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r565:FQ.R:=.le (.add (.k 2848) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r566:FQ.R:=.le (.add (.k 546) (.k 1)) (.v 16)
private noncomputable def lp23cb561303r567:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 580))
private noncomputable def lp23cb561303r568:FQ.R:=.le (.v 9) (.k 2822)
private noncomputable def lp23cb561303r569:FQ.R:=.le (.add (.k 1767) (.k 1)) (.v 3)
private noncomputable def lp23cb561303r570:FQ.R:=.le (.add (.k 1768) (.k 1)) (.v 3)
private noncomputable def lp23cb561303r571:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2373))
private noncomputable def lp23cb561303r572:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 579))
private noncomputable def lp23cb561303r573:FQ.R:=.le (.mul (2) (.add (.k 453) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r574:FQ.R:=.le (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6)) (.mul (2) (.k 450))
private noncomputable def lp23cb561303r575:FQ.R:=.le (.mul (4) (.add (.k 580) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r576:FQ.R:=.le (.mul (2) (.add (.k 2373) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r577:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 581))
private noncomputable def lp23cb561303r578:FQ.R:=.le (.mul (2) (.add (.k 459) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r579:FQ.R:=.le (.v 9) (.k 2910)
private noncomputable def lp23cb561303r580:FQ.R:=.le (.mul (4) (.add (.k 581) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r581:FQ.R:=.le (.add (.k 2910) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r582:FQ.R:=.le (.v 15) (.mul (16) (.k 129))
private noncomputable def lp23cb561303r583:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 15)
private noncomputable def lp23cb561303r584:FQ.R:=.le (.mul (2) (.add (.neg (.k 188)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lp23cb561303r585:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 465)))
private noncomputable def lp23cb561303r586:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 583))
private noncomputable def lp23cb561303r587:FQ.R:=.le (.mul (2) (.add (.k 466) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r588:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 584))
private noncomputable def lp23cb561303r589:FQ.R:=.le (.mul (4) (.add (.k 584) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r590:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 187))
private noncomputable def lp23cb561303r591:FQ.R:=.le (.mul (4) (.add (.k 586) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r592:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 467)))
private noncomputable def lp23cb561303r593:FQ.R:=.le (.add (.k 2842) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r594:FQ.R:=.le (.v 15) (.mul (16) (.k 130))
private noncomputable def lp23cb561303r595:FQ.R:=.le (.mul (2) (.add (.neg (.k 470)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lp23cb561303r596:FQ.R:=.le (.mul (2) (.add (.neg (.k 190)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lp23cb561303r597:FQ.R:=.le (.mul (2) (.add (.neg (.k 467)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lp23cb561303r598:FQ.R:=.le (.mul (4) (.add (.k 589) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r599:FQ.R:=.le (.v 9) (.k 2884)
private noncomputable def lp23cb561303r600:FQ.R:=.le (.mul (4) (.add (.k 582) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r601:FQ.R:=.le (.add (.k 2884) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r602:FQ.R:=.le (.mul (4) (.add (.k 583) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r603:FQ.R:=.le (.add (.k 2858) (.k 1)) (.v 9)
private noncomputable def lp23cb561303r604:FQ.R:=.le (.mul (4) (.add (.k 189) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r605:FQ.R:=.le (.add (.k 1781) (.k 1)) (.v 3)
private noncomputable def lp23cb561303r606:FQ.R:=.le (.mul (2) (.add (.neg (.k 465)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lp23cb561303r607:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp23cb561303r608:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp23cb561303r609:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp23cb561303r610:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp23cb561303r611:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp23cb561303r612:FQ.R:=.eq (.v 11) (.mul (2) (.v 15))
private noncomputable def lp23cb561303r613:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp23cb561303r614:FQ.R:=.eq (.v 11) (.mul (3) (.v 15))
private noncomputable def lp23cb561303r615:FQ.R:=.le (.mul (4) (.v 15)) (.v 8)
private noncomputable def lp23cb561303r616:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 13)
private noncomputable def lp23cb561303r617:FQ.R:=.le (.sub (.v 17) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lp23cb561303r618:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lp23cb561303r619:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp23cb561303r620:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lp23cb561303r621:FQ.R:=.le (.mul (2) (.v 16)) (.v 13)
private noncomputable def lp23cb561303r622:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def lp23cb561303r623:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lp23cb561303r624:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 271))
private noncomputable def lp23cb561303r625:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 191))
private noncomputable def lp23cb561303r626:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 270))
private noncomputable def lp23cb561303r627:FQ.R:=.le (.mul (2) (.add (.k 450) (.k 1))) (.sub (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11))) (.v 6))
private noncomputable def lp23cb561303r628:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def lp23cb561303r629:FQ.R:=.le (.mul (2) (.add (.k 270) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def lp23cb561303r630:FQ.R:=.le (.mul (2) (.add (.k 2384) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lp23cb561303r631:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 279))
private noncomputable def lp23cb561303r632:FQ.R:=.le (.sub (.sub (.v 4) (.v 11)) (.v 6)) (.mul (2) (.neg (.k 190)))
private noncomputable def lp23cb561303r633:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 282))
private noncomputable def lp23cb561303r634:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 470)))
private noncomputable def lp23cb561303r635:FQ.R:=.le (.mul (4) (.add (.k 190) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lp23cb561303r636:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 280))
private noncomputable def lp23cb561303r637:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 277))
private noncomputable def lp23cb561303r638:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 190))
@[reducible] private noncomputable def lp23cb561303c0:List FQ.C:=[⟨[lp23cb561303r0,lp23cb561303r1],[1,1]⟩,⟨[lp23cb561303r1,lp23cb561303r0],[1,1]⟩]
private theorem lp23cb561303k0:FQ.allOk 1 lp23cb561303c0=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c1:List FQ.C:=[⟨[lp23cb561303r2,lp23cb561303r3,lp23cb561303r4],[1,1,1]⟩]
private theorem lp23cb561303k1:FQ.allOk 2 lp23cb561303c1=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c2:List FQ.C:=[⟨[lp23cb561303r5,lp23cb561303r6],[1,1]⟩,⟨[lp23cb561303r2,lp23cb561303r7,lp23cb561303r8,lp23cb561303r9],[3,1,1,2]⟩]
private theorem lp23cb561303k2:FQ.allOk 3 lp23cb561303c2=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c3:List FQ.C:=[⟨[lp23cb561303r2,lp23cb561303r10,lp23cb561303r11,lp23cb561303r12,lp23cb561303r13],[2,1,1,1,1]⟩,⟨[lp23cb561303r14,lp23cb561303r15,lp23cb561303r16],[1,4,6]⟩,⟨[lp23cb561303r17,lp23cb561303r18,lp23cb561303r19],[1,1,1]⟩,⟨[lp23cb561303r20,lp23cb561303r21,lp23cb561303r22,lp23cb561303r23],[1,1,1,1]⟩,⟨[lp23cb561303r24,lp23cb561303r25,lp23cb561303r26],[1,1,1]⟩]
private theorem lp23cb561303k3:FQ.allOk 4 lp23cb561303c3=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c4:List FQ.C:=[⟨[lp23cb561303r20,lp23cb561303r27,lp23cb561303r28,lp23cb561303r29,lp23cb561303r30],[4,1,4,4,10]⟩,⟨[lp23cb561303r31,lp23cb561303r32,lp23cb561303r33,lp23cb561303r34,lp23cb561303r35,lp23cb561303r36,lp23cb561303r37],[4,3,3,2,2,3,9]⟩,⟨[lp23cb561303r2,lp23cb561303r38,lp23cb561303r39,lp23cb561303r40,lp23cb561303r41,lp23cb561303r42],[20,6,-1,4,26,10]⟩,⟨[lp23cb561303r31,lp23cb561303r32,lp23cb561303r33,lp23cb561303r34,lp23cb561303r35,lp23cb561303r43,lp23cb561303r44],[4,3,3,2,2,3,9]⟩,⟨[lp23cb561303r45,lp23cb561303r46,lp23cb561303r47,lp23cb561303r48,lp23cb561303r49],[2,-1,2,2,3]⟩,⟨[lp23cb561303r20,lp23cb561303r27,lp23cb561303r50,lp23cb561303r51,lp23cb561303r30],[4,1,4,4,10]⟩,⟨[lp23cb561303r45,lp23cb561303r46,lp23cb561303r52,lp23cb561303r53,lp23cb561303r54],[2,-1,2,2,3]⟩,⟨[lp23cb561303r2,lp23cb561303r55,lp23cb561303r56,lp23cb561303r57,lp23cb561303r58,lp23cb561303r59],[2,1,1,1,-3,1]⟩]
private theorem lp23cb561303k4:FQ.allOk 6 lp23cb561303c4=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c5:List FQ.C:=[⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r63,lp23cb561303r64,lp23cb561303r65],[2,4,1,2,4,10]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r68,lp23cb561303r69,lp23cb561303r70],[12,6,-3,1,1,3,6]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r71,lp23cb561303r72,lp23cb561303r73],[2,4,1,2,4,10]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r76,lp23cb561303r77,lp23cb561303r78,lp23cb561303r79],[11,-5,1,5,5,3,5]⟩,⟨[lp23cb561303r45,lp23cb561303r46,lp23cb561303r80,lp23cb561303r81,lp23cb561303r82,lp23cb561303r83],[6,-3,1,9,13,3]⟩,⟨[lp23cb561303r45,lp23cb561303r46,lp23cb561303r80,lp23cb561303r82,lp23cb561303r84,lp23cb561303r85],[6,6,1,4,6,18]⟩,⟨[lp23cb561303r45,lp23cb561303r46,lp23cb561303r80,lp23cb561303r86,lp23cb561303r82,lp23cb561303r87],[6,-3,1,9,13,3]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r88,lp23cb561303r89,lp23cb561303r90,lp23cb561303r91],[29,18,-3,2,19,20,10]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r92,lp23cb561303r93,lp23cb561303r94],[40,6,-3,1,6,7,10]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r92,lp23cb561303r95,lp23cb561303r96],[52,12,-6,2,5,7,13]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r97,lp23cb561303r98,lp23cb561303r99],[14,6,-4,1,4,1,5]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r100,lp23cb561303r101,lp23cb561303r102],[4,6,-9,1,4,6,5]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r103,lp23cb561303r104,lp23cb561303r105],[3,6,-1,10,13,4]⟩,⟨[lp23cb561303r2,lp23cb561303r106,lp23cb561303r107,lp23cb561303r108,lp23cb561303r109,lp23cb561303r110,lp23cb561303r111],[1,5,-5,1,5,3,5]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r104,lp23cb561303r112,lp23cb561303r113],[3,6,-1,13,10,4]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r114,lp23cb561303r115,lp23cb561303r116,lp23cb561303r117,lp23cb561303r118],[20,13,6,-1,13,10,4]⟩]
private theorem lp23cb561303k5:FQ.allOk 7 lp23cb561303c5=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c6:List FQ.C:=[⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r119,lp23cb561303r120,lp23cb561303r121],[2,4,1,2,4,10]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r122,lp23cb561303r123,lp23cb561303r124],[-10,6,-1,26,10,4]⟩,⟨[lp23cb561303r2,lp23cb561303r106,lp23cb561303r107,lp23cb561303r108,lp23cb561303r109,lp23cb561303r125,lp23cb561303r126],[7,5,-2,1,5,5,3]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r127,lp23cb561303r128,lp23cb561303r129],[16,6,-3,1,4,6,5]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r114,lp23cb561303r115,lp23cb561303r130,lp23cb561303r131,lp23cb561303r132],[20,13,6,-1,10,13,4]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r133,lp23cb561303r134,lp23cb561303r65],[4,8,3,4,12,26]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r135,lp23cb561303r133,lp23cb561303r136,lp23cb561303r137],[28,8,-3,24,16,10,12]⟩,⟨[lp23cb561303r2,lp23cb561303r33,lp23cb561303r66,lp23cb561303r67,lp23cb561303r138,lp23cb561303r139,lp23cb561303r140],[16,6,-3,1,4,1,5]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r141,lp23cb561303r104,lp23cb561303r142],[3,6,-1,10,3,4]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r104,lp23cb561303r143,lp23cb561303r144],[2,4,1,2,4,10]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r119,lp23cb561303r145,lp23cb561303r146],[3,6,-1,13,10,4]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r119,lp23cb561303r147,lp23cb561303r65],[2,4,1,2,4,10]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r148,lp23cb561303r149,lp23cb561303r150],[3,6,-1,13,10,4]⟩,⟨[lp23cb561303r60,lp23cb561303r61,lp23cb561303r62,lp23cb561303r148,lp23cb561303r151,lp23cb561303r65],[2,4,1,2,4,10]⟩]
private theorem lp23cb561303k6:FQ.allOk 7 lp23cb561303c6=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c7:List FQ.C:=[⟨[lp23cb561303r31,lp23cb561303r32,lp23cb561303r33,lp23cb561303r66,lp23cb561303r152,lp23cb561303r153,lp23cb561303r154,lp23cb561303r155],[8,6,6,-9,4,4,6,9]⟩,⟨[lp23cb561303r156,lp23cb561303r157,lp23cb561303r158,lp23cb561303r159,lp23cb561303r153,lp23cb561303r35,lp23cb561303r77,lp23cb561303r160,lp23cb561303r161],[4,30,-5,4,4,12,20,14,18]⟩,⟨[lp23cb561303r31,lp23cb561303r10,lp23cb561303r34,lp23cb561303r35,lp23cb561303r162,lp23cb561303r163,lp23cb561303r164,lp23cb561303r165],[4,3,2,2,3,3,3,3]⟩,⟨[lp23cb561303r156,lp23cb561303r157,lp23cb561303r158,lp23cb561303r159,lp23cb561303r153,lp23cb561303r35,lp23cb561303r166,lp23cb561303r167,lp23cb561303r168],[4,30,-5,4,4,12,20,14,18]⟩,⟨[lp23cb561303r169,lp23cb561303r170,lp23cb561303r171,lp23cb561303r172,lp23cb561303r173,lp23cb561303r1,lp23cb561303r174,lp23cb561303r175,lp23cb561303r176],[7,12,40,-15,7,39,60,4,50]⟩,⟨[lp23cb561303r31,lp23cb561303r38,lp23cb561303r39,lp23cb561303r152,lp23cb561303r153,lp23cb561303r177,lp23cb561303r178,lp23cb561303r179],[16,24,9,8,8,36,12,78]⟩]
private theorem lp23cb561303k7:FQ.allOk 8 lp23cb561303c7=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c8:List FQ.C:=[⟨[lp23cb561303r31,lp23cb561303r55,lp23cb561303r180,lp23cb561303r181,lp23cb561303r182,lp23cb561303r183,lp23cb561303r184,lp23cb561303r185,lp23cb561303r186,lp23cb561303r187],[1,51,43,2,2,1,1,4,1,1]⟩,⟨[lp23cb561303r31,lp23cb561303r188,lp23cb561303r189,lp23cb561303r181,lp23cb561303r190,lp23cb561303r183,lp23cb561303r191,lp23cb561303r192,lp23cb561303r193,lp23cb561303r194],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lp23cb561303r31,lp23cb561303r188,lp23cb561303r189,lp23cb561303r181,lp23cb561303r190,lp23cb561303r183,lp23cb561303r191,lp23cb561303r192,lp23cb561303r193,lp23cb561303r195],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lp23cb561303r2,lp23cb561303r55,lp23cb561303r180,lp23cb561303r181,lp23cb561303r196,lp23cb561303r197,lp23cb561303r198,lp23cb561303r199,lp23cb561303r200,lp23cb561303r201],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lp23cb561303r31,lp23cb561303r55,lp23cb561303r202,lp23cb561303r203,lp23cb561303r204,lp23cb561303r198,lp23cb561303r199,lp23cb561303r205,lp23cb561303r206,lp23cb561303r207],[15,15,15,5,16,12,-2,6,2,10]⟩,⟨[lp23cb561303r31,lp23cb561303r188,lp23cb561303r189,lp23cb561303r208,lp23cb561303r209,lp23cb561303r210,lp23cb561303r198,lp23cb561303r199,lp23cb561303r211,lp23cb561303r212],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lp23cb561303r2,lp23cb561303r55,lp23cb561303r180,lp23cb561303r181,lp23cb561303r196,lp23cb561303r197,lp23cb561303r198,lp23cb561303r199,lp23cb561303r213,lp23cb561303r214],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lp23cb561303r31,lp23cb561303r55,lp23cb561303r189,lp23cb561303r215,lp23cb561303r216,lp23cb561303r210,lp23cb561303r198,lp23cb561303r199,lp23cb561303r217,lp23cb561303r218],[16,12,12,12,4,12,8,-3,10,12]⟩,⟨[lp23cb561303r31,lp23cb561303r188,lp23cb561303r189,lp23cb561303r208,lp23cb561303r209,lp23cb561303r210,lp23cb561303r198,lp23cb561303r199,lp23cb561303r219,lp23cb561303r220],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lp23cb561303r2,lp23cb561303r55,lp23cb561303r180,lp23cb561303r181,lp23cb561303r196,lp23cb561303r221,lp23cb561303r222,lp23cb561303r223,lp23cb561303r224],[25,15,15,15,5,6,-1,26,4]⟩,⟨[lp23cb561303r31,lp23cb561303r55,lp23cb561303r189,lp23cb561303r215,lp23cb561303r216,lp23cb561303r210,lp23cb561303r198,lp23cb561303r199,lp23cb561303r225,lp23cb561303r226],[12,9,9,9,3,9,6,-1,5,9]⟩,⟨[lp23cb561303r31,lp23cb561303r188,lp23cb561303r189,lp23cb561303r208,lp23cb561303r209,lp23cb561303r210,lp23cb561303r198,lp23cb561303r199,lp23cb561303r227,lp23cb561303r228],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lp23cb561303r2,lp23cb561303r55,lp23cb561303r180,lp23cb561303r181,lp23cb561303r196,lp23cb561303r197,lp23cb561303r198,lp23cb561303r199,lp23cb561303r229,lp23cb561303r230],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lp23cb561303r31,lp23cb561303r10,lp23cb561303r231,lp23cb561303r232,lp23cb561303r233,lp23cb561303r234,lp23cb561303r235,lp23cb561303r236,lp23cb561303r237],[16,12,18,-3,8,8,12,12,12]⟩,⟨[lp23cb561303r60,lp23cb561303r238,lp23cb561303r239,lp23cb561303r240,lp23cb561303r241,lp23cb561303r234,lp23cb561303r76,lp23cb561303r174,lp23cb561303r242,lp23cb561303r243],[7,4,30,-5,4,4,12,20,25,18]⟩,⟨[lp23cb561303r244,lp23cb561303r74,lp23cb561303r245,lp23cb561303r246,lp23cb561303r247,lp23cb561303r248,lp23cb561303r234,lp23cb561303r109,lp23cb561303r249,lp23cb561303r250],[90,-12,24,72,-27,8,8,104,120,12]⟩]
private theorem lp23cb561303k8:FQ.allOk 9 lp23cb561303c8=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c9:List FQ.C:=[⟨[lp23cb561303r2,lp23cb561303r106,lp23cb561303r251,lp23cb561303r252,lp23cb561303r253,lp23cb561303r254,lp23cb561303r153,lp23cb561303r255,lp23cb561303r256,lp23cb561303r257],[28,20,24,-20,4,-9,20,36,20,78]⟩,⟨[lp23cb561303r244,lp23cb561303r74,lp23cb561303r245,lp23cb561303r246,lp23cb561303r247,lp23cb561303r248,lp23cb561303r234,lp23cb561303r109,lp23cb561303r174,lp23cb561303r258],[90,-12,24,72,-27,8,8,104,120,12]⟩,⟨[lp23cb561303r2,lp23cb561303r106,lp23cb561303r251,lp23cb561303r252,lp23cb561303r253,lp23cb561303r254,lp23cb561303r153,lp23cb561303r259,lp23cb561303r260,lp23cb561303r257],[28,20,24,-20,4,-9,20,36,20,78]⟩,⟨[lp23cb561303r31,lp23cb561303r74,lp23cb561303r114,lp23cb561303r115,lp23cb561303r233,lp23cb561303r234,lp23cb561303r261,lp23cb561303r262,lp23cb561303r263],[8,12,18,-3,4,4,12,30,18]⟩,⟨[lp23cb561303r31,lp23cb561303r74,lp23cb561303r114,lp23cb561303r115,lp23cb561303r233,lp23cb561303r234,lp23cb561303r264,lp23cb561303r265,lp23cb561303r266],[8,27,18,-3,4,4,18,15,12]⟩,⟨[lp23cb561303r31,lp23cb561303r74,lp23cb561303r114,lp23cb561303r115,lp23cb561303r233,lp23cb561303r234,lp23cb561303r267,lp23cb561303r268,lp23cb561303r269],[104,18,36,-6,52,52,21,15,39]⟩,⟨[lp23cb561303r2,lp23cb561303r106,lp23cb561303r107,lp23cb561303r108,lp23cb561303r270,lp23cb561303r271,lp23cb561303r109,lp23cb561303r272,lp23cb561303r125,lp23cb561303r273],[70,50,-50,10,18,-3,50,78,50,12]⟩]
private theorem lp23cb561303k9:FQ.allOk 9 lp23cb561303c9=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c10:List FQ.C:=[⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r277,lp23cb561303r278,lp23cb561303r279],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lp23cb561303r60,lp23cb561303r238,lp23cb561303r239,lp23cb561303r240,lp23cb561303r234,lp23cb561303r280,lp23cb561303r76,lp23cb561303r174,lp23cb561303r281,lp23cb561303r278,lp23cb561303r282],[23,80,366,-61,60,3,406,190,53,6,66]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r116,lp23cb561303r283,lp23cb561303r284],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r283,lp23cb561303r285,lp23cb561303r286],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r287,lp23cb561303r288,lp23cb561303r289],[190,-50,70,306,-51,100,5,360,126,10,4]⟩,⟨[lp23cb561303r60,lp23cb561303r238,lp23cb561303r239,lp23cb561303r240,lp23cb561303r234,lp23cb561303r280,lp23cb561303r76,lp23cb561303r174,lp23cb561303r290,lp23cb561303r288,lp23cb561303r291],[-390,160,930,-155,120,6,812,380,1070,12,330]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r288,lp23cb561303r292,lp23cb561303r293],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r294,lp23cb561303r295,lp23cb561303r296],[190,-50,70,306,-51,100,5,360,126,10,4]⟩,⟨[lp23cb561303r60,lp23cb561303r238,lp23cb561303r239,lp23cb561303r240,lp23cb561303r234,lp23cb561303r280,lp23cb561303r76,lp23cb561303r249,lp23cb561303r297,lp23cb561303r295,lp23cb561303r298],[-390,160,930,-155,120,6,812,380,1070,12,330]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r295,lp23cb561303r299,lp23cb561303r300],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lp23cb561303r301,lp23cb561303r302,lp23cb561303r303,lp23cb561303r304,lp23cb561303r305,lp23cb561303r306,lp23cb561303r307,lp23cb561303r308,lp23cb561303r153,lp23cb561303r309,lp23cb561303r310],[12,90,-12,24,72,-27,16,16,88,12,108]⟩,⟨[lp23cb561303r301,lp23cb561303r311,lp23cb561303r312,lp23cb561303r313,lp23cb561303r314,lp23cb561303r315,lp23cb561303r316,lp23cb561303r317,lp23cb561303r318,lp23cb561303r309,lp23cb561303r319],[4,4,-4,8,24,-9,4,28,36,4,30]⟩,⟨[lp23cb561303r301,lp23cb561303r302,lp23cb561303r303,lp23cb561303r304,lp23cb561303r305,lp23cb561303r306,lp23cb561303r307,lp23cb561303r308,lp23cb561303r153,lp23cb561303r320,lp23cb561303r321],[12,90,-12,24,72,-27,16,16,88,12,108]⟩,⟨[lp23cb561303r301,lp23cb561303r311,lp23cb561303r312,lp23cb561303r313,lp23cb561303r314,lp23cb561303r315,lp23cb561303r316,lp23cb561303r317,lp23cb561303r322,lp23cb561303r320,lp23cb561303r319],[4,4,-4,8,24,-9,4,28,36,4,30]⟩,⟨[lp23cb561303r60,lp23cb561303r238,lp23cb561303r239,lp23cb561303r240,lp23cb561303r241,lp23cb561303r234,lp23cb561303r280,lp23cb561303r76,lp23cb561303r323,lp23cb561303r324,lp23cb561303r176],[36,168,744,-159,56,296,12,752,156,24,210]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r116,lp23cb561303r325,lp23cb561303r326],[190,13,70,306,-51,100,5,360,63,10,4]⟩]
private theorem lp23cb561303k10:FQ.allOk 10 lp23cb561303c10=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c11:List FQ.C:=[⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r325,lp23cb561303r327,lp23cb561303r328],[242,-130,182,720,-120,260,13,936,26,40,126]⟩,⟨[lp23cb561303r60,lp23cb561303r238,lp23cb561303r239,lp23cb561303r240,lp23cb561303r241,lp23cb561303r234,lp23cb561303r280,lp23cb561303r76,lp23cb561303r329,lp23cb561303r330,lp23cb561303r176],[36,168,744,-159,56,296,12,752,156,24,210]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r331,lp23cb561303r332,lp23cb561303r333],[38,2,14,60,-10,20,1,72,2,10,2]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r116,lp23cb561303r334,lp23cb561303r335],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r334,lp23cb561303r336,lp23cb561303r337],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r277,lp23cb561303r338,lp23cb561303r339],[190,13,70,306,-51,100,5,360,63,10,4]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r331,lp23cb561303r338,lp23cb561303r340],[114,-4,42,160,-30,60,3,216,26,6,20]⟩,⟨[lp23cb561303r2,lp23cb561303r74,lp23cb561303r75,lp23cb561303r274,lp23cb561303r275,lp23cb561303r234,lp23cb561303r276,lp23cb561303r76,lp23cb561303r338,lp23cb561303r341,lp23cb561303r342],[494,-4,182,720,-120,260,13,936,26,40,126]⟩,⟨[lp23cb561303r301,lp23cb561303r343,lp23cb561303r344,lp23cb561303r345,lp23cb561303r346,lp23cb561303r347,lp23cb561303r308,lp23cb561303r109,lp23cb561303r348,lp23cb561303r349,lp23cb561303r350],[12,-12,24,72,-27,16,16,88,90,12,108]⟩]
private theorem lp23cb561303k11:FQ.allOk 10 lp23cb561303c11=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c12:List FQ.C:=[⟨[lp23cb561303r2,lp23cb561303r10,lp23cb561303r107,lp23cb561303r108,lp23cb561303r270,lp23cb561303r271,lp23cb561303r308,lp23cb561303r351,lp23cb561303r109,lp23cb561303r352,lp23cb561303r353,lp23cb561303r354],[160,130,40,100,480,-90,180,9,518,130,18,60]⟩,⟨[lp23cb561303r355,lp23cb561303r343,lp23cb561303r344,lp23cb561303r345,lp23cb561303r346,lp23cb561303r347,lp23cb561303r308,lp23cb561303r356,lp23cb561303r357,lp23cb561303r358,lp23cb561303r359,lp23cb561303r360],[18980,7476,1482,20880,-3480,4082,11622,377,754,7734,1160,18980]⟩,⟨[lp23cb561303r2,lp23cb561303r10,lp23cb561303r107,lp23cb561303r108,lp23cb561303r270,lp23cb561303r271,lp23cb561303r308,lp23cb561303r351,lp23cb561303r109,lp23cb561303r361,lp23cb561303r357,lp23cb561303r217],[160,130,40,100,480,-90,180,9,518,130,18,60]⟩]
private theorem lp23cb561303k12:FQ.allOk 11 lp23cb561303c12=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c13:List FQ.C:=[⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r31,lp23cb561303r364,lp23cb561303r365,lp23cb561303r366,lp23cb561303r367,lp23cb561303r368,lp23cb561303r369,lp23cb561303r370,lp23cb561303r371,lp23cb561303r372,lp23cb561303r373,lp23cb561303r374],[1,40000000000,40000002800,400,10,2671229928,3999714577,14619622255,5380375645,19999998300,200,5380379045,1226883065,3786808896]⟩]
private theorem lp23cb561303k13:FQ.allOk 14 lp23cb561303c13=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c14:List FQ.C:=[⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r377,lp23cb561303r31,lp23cb561303r365,lp23cb561303r366,lp23cb561303r378,lp23cb561303r379,lp23cb561303r380,lp23cb561303r381,lp23cb561303r382,lp23cb561303r383,lp23cb561303r384],[1,40000000000,1226883065,3786808896,21239815356,18760187244,10,2671229928,3999714577,26620191601,200,1199499193,13379805399,34619620955,10000000050]⟩]
private theorem lp23cb561303k14:FQ.allOk 15 lp23cb561303c14=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c15:List FQ.C:=[⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r364,lp23cb561303r365,lp23cb561303r387,lp23cb561303r388,lp23cb561303r381,lp23cb561303r370,lp23cb561303r371,lp23cb561303r389,lp23cb561303r390],[4,160000000000,4907532260,15147235584,217625634035,700984852619,175460384529,22528369745,40,6685205135,26683778020,12785173567,9215001995,320205337040,47987176995,3999714577]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r391,lp23cb561303r381,lp23cb561303r370,lp23cb561303r371,lp23cb561303r392,lp23cb561303r389,lp23cb561303r393,lp23cb561303r394],[108,4320000000000,132503371020,408975360768,1520747220260,15686820218622,10609118728182,1080,1790954706720,25907030389,853990740900,3844859842320,1442464161120,976361122945,88164848254,23998287462]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r382,lp23cb561303r370,lp23cb561303r389,lp23cb561303r393,lp23cb561303r396,lp23cb561303r397],[4,160000000000,4907532260,15147235584,234764880952,242465298752,40,160273796480,37609955210,48458615327,89040996800,31629286700,83660618755,3561639904,21611096902,213698395040]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r368,lp23cb561303r378,lp23cb561303r381,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r398,lp23cb561303r399],[4,160000000000,4907532260,15147235584,240410695120,545478499072,171232499872,40,31629286700,69239241910,12842216087,320547592160,48044219515,53240383602,5342459856,53424598560]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r382,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r401],[2,80000000000,2453766130,7573617792,299314644976,299451548816,20,26712299280,34619620955,15823596846,112328549216,160273796080,33424598560,26620191801,2671229928,37609955210]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r365,lp23cb561303r387,lp23cb561303r378,lp23cb561303r382,lp23cb561303r402,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r403,lp23cb561303r404],[2,80000000000,2453766130,7573617792,139040848896,50136754736,20,4452049880,34619620955,139040848496,80136898240,34224460,26620191801,445204988,42526942630,17566777254]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r382,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r405,lp23cb561303r406,lp23cb561303r407],[2,80000000000,2453766130,7573617792,598766193792,20,326026944256,34619620955,411643194192,160273796080,183081921048,26620191801,2671229928,165480919334,299314644976,636239245162]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r382,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r406,lp23cb561303r408,lp23cb561303r409],[2,80000000000,2453766130,7573617792,598766193792,20,326026944256,34619620955,411643194192,160273796080,17601001714,26620191801,2671229928,299314644976,25684432174,661923677336]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r395,lp23cb561303r387,lp23cb561303r378,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r410],[10,400000000000,12268830650,37868088960,681752929264,1286276452800,624937133464,100,70267109016,10549064564,173098104775,611485818248,88005008570,133100959005,8081617358,1833386102]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r364,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r389,lp23cb561303r396,lp23cb561303r411,lp23cb561303r412],[4,160000000000,4907532260,15147235584,21795312660,11232511472,171232499472,85053885660,40,106849197520,69239241910,12842216087,48044219515,53240383602,2671229948,2671229908]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r378,lp23cb561303r381,lp23cb561303r392,lp23cb561303r402,lp23cb561303r389,lp23cb561303r396,lp23cb561303r413,lp23cb561303r414],[4,160000000000,4907532260,15147235584,128644509780,161672332712,321672320712,40,69239241910,12842216087,97015222280,63258574200,48044219515,53240383602,31629286700,5342459856]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r364,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r402,lp23cb561303r389,lp23cb561303r396,lp23cb561303r415],[4,160000000000,4907532260,15147235584,39603512180,64657110432,224657098432,31629286700,40,35616399040,69239241910,12842216087,106849197920,48044219515,53240383602,890409976]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r364,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r382,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r416],[4,160000000000,4907532260,15147235584,406726207572,349588304352,31629286700,40,17808199520,69239241910,12842216087,224657098432,142465596960,48044219515,53240383602,445204988]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r395,lp23cb561303r367,lp23cb561303r369,lp23cb561303r381,lp23cb561303r382,lp23cb561303r370,lp23cb561303r389,lp23cb561303r393,lp23cb561303r417],[36,1440000000000,44167790340,136325120256,2112883928568,1594517102408,360,801368983200,143989724772,605211176460,62155346623,106849187320,925758765420,378973377475,10684919632,32054759256]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r378,lp23cb561303r381,lp23cb561303r382,lp23cb561303r371,lp23cb561303r392,lp23cb561303r389,lp23cb561303r396,lp23cb561303r413,lp23cb561303r418],[4,160000000000,4907532260,15147235584,288189481112,273164711172,40,69239241910,12842216087,48507609540,63258574200,97015222280,48044219515,53240383602,31629286700,5342459856]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r382,lp23cb561303r370,lp23cb561303r389,lp23cb561303r393,lp23cb561303r396,lp23cb561303r419],[60,2400000000000,73612983900,227208533760,2559830436600,2728761302360,600,2083559354640,564149328150,32359446025,1282190353240,474439300500,560389497445,32054759056,324166453530,32054759256]⟩]
private theorem lp23cb561303k15:FQ.allOk 16 lp23cb561303c15=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c16:List FQ.C:=[⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r381,lp23cb561303r382,lp23cb561303r370,lp23cb561303r389,lp23cb561303r393,lp23cb561303r396,lp23cb561303r420],[12,480000000000,14722596780,45441706752,544020846576,580478249666,120,480821389440,112829865630,11814349081,253766840710,94887860100,117420359365,5342459836,64833290706,8013689814]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r31,lp23cb561303r55,lp23cb561303r424,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r379,lp23cb561303r425,lp23cb561303r426,lp23cb561303r427,lp23cb561303r428,lp23cb561303r429],[12,284784495012,14722596780,45441706752,480000038240,800,800,120,32054759136,47996574924,64564504700,479999956160,195215504988,130755074523,4640,415435452260,16141137535]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r368,lp23cb561303r378,lp23cb561303r430,lp23cb561303r431,lp23cb561303r426,lp23cb561303r432,lp23cb561303r433,lp23cb561303r434,lp23cb561303r435,lp23cb561303r436,lp23cb561303r317],[3,120000000000,40139434157,30,8013689784,23998288822,11999143731,1160,79860573083,597,16141137135,200,48803876247,3680649195,11360426688,119999990200]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r426,lp23cb561303r427,lp23cb561303r432,lp23cb561303r433,lp23cb561303r434,lp23cb561303r435,lp23cb561303r436,lp23cb561303r437,lp23cb561303r76,lp23cb561303r438],[3,120000000000,120000009560,30,8013689784,11999143731,597,1160,16141137135,200,48803876247,3680649195,11360426688,119999989040,103858862865,103858863065]⟩,⟨[lp23cb561303r421,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r378,lp23cb561303r379,lp23cb561303r431,lp23cb561303r425,lp23cb561303r426,lp23cb561303r432,lp23cb561303r433,lp23cb561303r374,lp23cb561303r439,lp23cb561303r440,lp23cb561303r441],[3,47999424794,64140571289,30,8013689784,11999143731,24001138292,55859437111,120000000000,11031820818,16141137135,200,3680649195,11360426688,47999425954,71196123753]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r444,lp23cb561303r445,lp23cb561303r446],[4,160000000000,15147235584,92318987560,160000011200,40,69239241910,160,-27247153684,5380379045,4907532260,53240383602,159999988000,10684919712,46159494660,35329591754]⟩]
private theorem lp23cb561303k16:FQ.allOk 16 lp23cb561303c16=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c17:List FQ.C:=[⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r386,lp23cb561303r365,lp23cb561303r395,lp23cb561303r378,lp23cb561303r447,lp23cb561303r371,lp23cb561303r402,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r405,lp23cb561303r448],[4,160000000000,4907532260,15147235584,168545530729,187047143222,40,15814643350,69239241910,37609955210,39901020949,280646571211,48044219515,53240383602,5342459856,12842216087,37609955210]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r449,lp23cb561303r378,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r405,lp23cb561303r450,lp23cb561303r451],[4,160000000000,4907532260,15147235584,449192101940,577107785772,202861786572,40,15814643350,69239241910,320547592160,48044219515,53240383602,5342459856,12842216087,15814643350,53424598560]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r387,lp23cb561303r378,lp23cb561303r447,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r400,lp23cb561303r452,lp23cb561303r453],[24,960000000000,29445193560,90883413504,1960288773576,2913288943996,1335608185320,240,25684432174,415435451460,166440998316,1460965773828,211212020568,319442301612,19212543049,343882313244,166440998316]⟩,⟨[lp23cb561303r362,lp23cb561303r363,lp23cb561303r375,lp23cb561303r376,lp23cb561303r385,lp23cb561303r189,lp23cb561303r386,lp23cb561303r365,lp23cb561303r387,lp23cb561303r378,lp23cb561303r454,lp23cb561303r371,lp23cb561303r389,lp23cb561303r396,lp23cb561303r452,lp23cb561303r455,lp23cb561303r456],[2,80000000000,2453766130,7573617792,48082139504,197944811552,149725768208,20,5342459856,34619620955,5342459856,64109518672,17601001714,26620191801,86294488584,5342459856,38425086098]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r457,lp23cb561303r369,lp23cb561303r379,lp23cb561303r458,lp23cb561303r425,lp23cb561303r426,lp23cb561303r428,lp23cb561303r459],[8,189856330008,9815064520,30294471168,16141134575,153208273605,80,15989460379,31997716616,5380379045,53803766450,314619596955,5380379045,130143669992,54887774612,255435451460,64564550140]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r369,lp23cb561303r378,lp23cb561303r379,lp23cb561303r426,lp23cb561303r460,lp23cb561303r432,lp23cb561303r433,lp23cb561303r461,lp23cb561303r462,lp23cb561303r463,lp23cb561303r464],[6,240000000000,207717723810,32282290670,60,16027379568,80278829594,23998287462,239999980400,191247983325,317827699766,32282274270,400,7361298390,22720853376,73776711299,103858863065]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r369,lp23cb561303r378,lp23cb561303r379,lp23cb561303r426,lp23cb561303r460,lp23cb561303r432,lp23cb561303r433,lp23cb561303r465,lp23cb561303r466,lp23cb561303r467,lp23cb561303r464],[6,240000000000,207717723810,32282290670,60,16027379568,80278829594,23998287462,239999980400,124832570416,317827699766,32282274270,400,103858863065,7361298390,22720853376,103858863065]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r366,lp23cb561303r369,lp23cb561303r378,lp23cb561303r379,lp23cb561303r426,lp23cb561303r460,lp23cb561303r432,lp23cb561303r433,lp23cb561303r461,lp23cb561303r462,lp23cb561303r468,lp23cb561303r464],[6,240000000000,207717723810,32282290670,60,16027379568,80278829594,23998287462,239999980400,43694560727,317827699766,32282274270,400,7361298390,22720853376,73776711299,103858863065]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r469,lp23cb561303r55,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r458,lp23cb561303r426,lp23cb561303r460,lp23cb561303r470,lp23cb561303r471,lp23cb561303r472,lp23cb561303r473,lp23cb561303r374],[12,480000000000,45441706752,295435438620,138478555820,9239237410,240000018000,120,32054759136,47996574924,138478483820,97054258698,340219955472,120000009000,92282294370,-267717730230,76141141635,14722596780]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r469,lp23cb561303r55,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r458,lp23cb561303r426,lp23cb561303r460,lp23cb561303r470,lp23cb561303r472,lp23cb561303r474],[4,160000000000,4907532260,15147235584,110782785456,49217223664,6174193704,55391394168,40,10684919712,15998858308,9173115172,49217199664,8215659719,101102345908,27695697084,-83087090452,19228227587]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r475,lp23cb561303r55,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r388,lp23cb561303r476,lp23cb561303r477,lp23cb561303r478,lp23cb561303r479,lp23cb561303r480,lp23cb561303r374,lp23cb561303r481],[4,160000000000,110782785456,49217223664,6174193704,55391394168,40,10684919712,15998858308,9173115172,49217199664,9042199976,101102345908,27695697084,-83087090452,19228227587,4907532260,15147235584]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r377,lp23cb561303r189,lp23cb561303r469,lp23cb561303r55,lp23cb561303r424,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r458,lp23cb561303r426,lp23cb561303r460,lp23cb561303r472,lp23cb561303r482,lp23cb561303r467,lp23cb561303r483],[24,960000000000,29445193560,61741687760,596957135640,683043099560,320000024000,320000024000,240,64109518272,95993149848,276956967640,250289046709,760439916944,-575435463460,96141135335,90883413504,384564603740]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r377,lp23cb561303r189,lp23cb561303r469,lp23cb561303r55,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r458,lp23cb561303r460,lp23cb561303r470,lp23cb561303r472,lp23cb561303r482,lp23cb561303r467,lp23cb561303r484,lp23cb561303r485],[3,120000000000,3680649195,96454305018,34619638955,25380382945,60000004500,30,8013689784,11999143731,34619620955,102239137005,30000002250,-92705654763,19711697562,11360426688,2705648613,17184148137]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r377,lp23cb561303r31,lp23cb561303r469,lp23cb561303r55,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r458,lp23cb561303r460,lp23cb561303r470,lp23cb561303r472,lp23cb561303r482,lp23cb561303r467,lp23cb561303r486],[2,80000000000,2453766130,55284041302,25252720388,2120934018,27373642806,20,5342459856,7999429154,6518883254,25252708388,50121767250,13686821403,-41060463809,9533600224,7573617792,268378565]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r426,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r489,lp23cb561303r317],[4,160000000000,15147235584,26691965223,40,3766699773,30881442442,15814140870,50818396058,150939079130,460293594416,381902707308,-71335219891,4907532260,6918219939,11674021448,51608184277]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r491,lp23cb561303r492],[6,240000000000,22720853376,138237224022,576359507820,486390308658,60,16027379568,53240383602,53453120220,123146356626,69182199390,130087984866,-29254948603,7361298390,23998287462,21083032138]⟩]
private theorem lp23cb561303k17:FQ.allOk 17 lp23cb561303c17=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c18:List FQ.C:=[⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r491,lp23cb561303r493,lp23cb561303r494,lp23cb561303r76],[90,3600000000000,340812800640,2075933344224,900,157632146496,1524066385776,2095591238592,5871940536033,4825632405108,-917876334398,110419475850,82778547024,28860123834,416459601286,986358061359,2230260168042]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r391,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r491,lp23cb561303r495],[32,1280000000000,121177884672,4620494156,265210227143,1545210131143,320,53854809489,788597041218,891229815640,2543730612688,2043116642784,-380912068688,39260258080,31624548207,1492673636,341936384756]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r496,lp23cb561303r497,lp23cb561303r76],[288,11520000000000,1090600962048,461366495000,10711915668648,2880,481334769720,6977177127534,19889780433381,202020866838,16556024476338,-3122871066739,353342322720,287979449544,1328822707604,1634160259057,7090656339600]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r391,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r498,lp23cb561303r495],[4,160000000000,15147235584,390977565,31705250808,191705238808,40,6685205135,98481338050,112150063773,320578505449,257628590802,-47987176995,4907532260,3999714577,373168409,42928632299]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r499,lp23cb561303r500,lp23cb561303r76],[288,11520000000000,1090600962048,461366495000,10711915668648,2880,481334769720,6977177127534,19889780433381,202020866838,16556024476338,-3122871066739,353342322720,287979449544,1328822707604,1634160259057,7090656339600]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r391,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r501,lp23cb561303r495],[4,160000000000,15147235584,390977565,31705250808,191705238808,40,6685205135,98481338050,112150063773,320578505449,257628590802,-47987176995,4907532260,3999714577,373168409,42928632299]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r502,lp23cb561303r503],[108,4320000000000,408975360768,40860953102,1469632784643,4903300418193,1080,180500538645,886332042450,2937138045330,8382878617500,6774144598572,-1265349220018,132503371020,107992293579,121218235388,141447247192]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r504,lp23cb561303r505],[756,30240000000000,2862827525376,13766564569960,7560,866730809928,5939808990092,6404969429788,25947076741720,78531747123196,1032163685540,65573764093756,-12243760136751,927523597140,1152719015640,2163141675998,1587091842348]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r506,lp23cb561303r507],[6,240000000000,22720853376,138237224022,576359507820,486390308658,60,16027379568,53240383602,53453120220,123146356626,69182199390,130087984866,-29254948603,7361298390,23998287462,21083032138]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r508,lp23cb561303r509],[108,4320000000000,408975360768,1469632784643,4459288429743,1080,180500538645,886332042450,444011988450,2937138045330,8645544100080,7299475563732,-1352904380878,132503371020,107992293579,754333373212,229002408052]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r189,lp23cb561303r469,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r427,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r506,lp23cb561303r510,lp23cb561303r511],[2,80000000000,7573617792,638051360510,46423808738,20,5342459856,17746794534,208553911624,57465666452,122937662088,147467250402,-27102414331,2453766130,7999429154,39863073302,116293809868]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r512,lp23cb561303r513],[108,4320000000000,408975360768,40860953102,1469632784643,4903300418193,1080,180500538645,886332042450,2937138045330,8382878617500,6774144598572,-1265349220018,132503371020,107992293579,121218235388,141447247192]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r514,lp23cb561303r515],[108,4320000000000,408975360768,40860953102,1469632784643,4903300418193,1080,180500538645,886332042450,2937138045330,8382878617500,6774144598572,-1265349220018,132503371020,107992293579,121218235388,141447247192]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r516,lp23cb561303r517],[36,1440000000000,136325120256,489877594881,1486429476581,360,60166846215,295444014150,148003996150,979046015110,2794292872500,2258048199524,-431884592955,44167790340,35997431193,60609117694,87555160860]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r518],[12,480000000000,45441706752,31477491542,405729002403,544811157577,120,20055615405,98481338050,306145632472,901126398653,60609117694,772885772406,-143961530985,14722596780,11999143731,1119505227]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r519,lp23cb561303r520,lp23cb561303r76],[288,11520000000000,1090600962048,461366495000,10711915668648,2880,481334769720,6977177127534,21523940692438,202020866838,16556024476338,-3122871066739,353342322720,287979449544,1328822707604,3268320518114,7090656339600]⟩]
private theorem lp23cb561303k18:FQ.allOk 17 lp23cb561303c18=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c19:List FQ.C:=[⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r391,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r488,lp23cb561303r521,lp23cb561303r495],[4,160000000000,15147235584,390977565,31705250808,191705238808,40,6685205135,98481338050,112150063773,320578505449,257628590802,-47987176995,4907532260,3999714577,373168409,42928632299]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r522,lp23cb561303r523,lp23cb561303r524,lp23cb561303r525],[12,480000000000,45441706752,4191399609144,4117485637544,120,207717725730,447925161618,2077177264500,4349570033988,-814729768185,14722596780,159721150806,692392423580,553913935600,83087090532,134119421928]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r469,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r523,lp23cb561303r524,lp23cb561303r317,lp23cb561303r1],[12,480000000000,45441706752,127226265980,120,207717725730,860421858,96306103900,481530513260,773052115908,-144132658545,14722596780,159721150806,159564671860,16027379568,320435292140,801197561276]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r469,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r526,lp23cb561303r446,lp23cb561303r527],[4,160000000000,15147235584,138478482540,24637992560,46159494340,40,69239241910,-46159494340,46159495140,-27247153684,5380379045,4907532260,53240383602,10684919712,35329591754,113840516860]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r386,lp23cb561303r373,lp23cb561303r367,lp23cb561303r426,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r524,lp23cb561303r437,lp23cb561303r528,lp23cb561303r76],[4,160000000000,15147235584,138478482540,181775595172,40,15998858308,286807286,96306101820,117392293220,257684038636,-48044219515,4907532260,5342459856,-491344780052,42881503260,138478483820]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r189,lp23cb561303r469,lp23cb561303r373,lp23cb561303r378,lp23cb561303r427,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r524,lp23cb561303r529,lp23cb561303r530],[2,80000000000,7573617792,645989987166,58622767798,20,34619620955,170951317014,88184810624,138759666038,208905538746,-54045929543,2453766130,26620191801,2671229928,100222802928,120095279142]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r523,lp23cb561303r524,lp23cb561303r531],[10,400000000000,37868088960,132362304622,1009939131826,561642746080,100,173098104775,240478447264,185129745756,643636482018,-119895443323,12268830650,133100959005,107777372722,13356149640,860421858]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r533,lp23cb561303r317,lp23cb561303r534],[4,160000000000,15147235584,520626846443,40,69239241910,286807286,112120745170,320547592160,257684038636,-48044219515,4907532260,53240383602,93523571611,5342459856,360372756731,37609955210]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r535,lp23cb561303r523,lp23cb561303r536],[4,160000000000,15147235584,352445728688,40,69239241910,286807286,96306101820,257684038636,-48044219515,4907532260,53240383602,149583944196,192191638976,74510789960,117392293220,5342459856]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r538,lp23cb561303r539],[56,2240000000000,212061298176,560,969349386740,3544341467394,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r540,lp23cb561303r541],[56,2240000000000,212061298176,560,969349386740,3544341467394,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r542,lp23cb561303r543],[56,2240000000000,212061298176,560,969349386740,3544341467394,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r544],[2,80000000000,7573617792,100868527970,20,34619620955,1029804218,-26712299280,37609955210,129551139778,-24288029930,2453766130,26620191801,133424592560,2671229928,113392229906,1063680690]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r545,lp23cb561303r546],[2,80000000000,7573617792,102413234297,20,34619620955,-26712299280,37095053101,127491531342,-23773127821,2453766130,26620191801,133424592560,2671229928,110817719361,1510829855,514902109]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r547,lp23cb561303r548],[6,240000000000,22720853376,304520209152,60,103858862865,-80136897840,112191657216,386100585678,-71923715405,7361298390,79860575403,400273777680,8013689784,336985647648,570455470,1208663884]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r542,lp23cb561303r549,lp23cb561303r550],[70,2800000000000,265076622720,2177929014416,700,1211686733425,586403631438,120958288108,432503216142,-160442743597,85881814550,931706713035,2972797340440,8639877522,672802406658,169706339916,1181447155798]⟩]
private theorem lp23cb561303k19:FQ.allOk 17 lp23cb561303c19=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c20:List FQ.C:=[⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r551,lp23cb561303r552],[4,160000000000,15147235584,127935386440,149315092288,40,69239241910,286807286,320547592160,257684038636,-48044219515,4907532260,53240383602,266849185120,5342459856,373972190720,224241490340]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r540,lp23cb561303r553,lp23cb561303r554],[88,3520000000000,333239182848,750430584400,880,1523263322020,30540124762,-1800220289980,553913935920,46795533632,-123969004015,107965709720,1171288439244,3519999736000,969349372020,235068233664,2769569662000]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r555,lp23cb561303r556],[56,2240000000000,212061298176,560,969349386740,3544341467394,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r555,lp23cb561303r557,lp23cb561303r446],[8,320000000000,30294471168,553913932720,298630184576,80,138478483820,-31629286700,66885096592,72092678725,9815064520,106480767204,533698370240,10684919712,75219910420,747944381440,560030111278]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r460,lp23cb561303r472,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r558,lp23cb561303r559,lp23cb561303r492],[6,240000000000,22720853376,641095180800,223972638432,60,103858862865,62666043186,-80136897840,2870722739,7361298390,79860575403,400273777680,8013689784,560958286080,112829865630,148380212404]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r558,lp23cb561303r560],[18,720000000000,68162560128,913995577038,180,311576588595,-239380889302,336429988454,1159781432694,-216017758825,22083895170,239581726209,1200821333040,24041069352,1010232026974,724915970,1029804218]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r561,lp23cb561303r562,lp23cb561303r493],[18,720000000000,68162560128,180,311576588595,-240410693520,641095180800,2376382593642,-418784618983,22083895170,239581726209,1200821333040,24041069352,2533557988704,1522601045760,302605583910,409652937188]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r563,lp23cb561303r564],[4,160000000000,15147235584,127935386440,149315092288,40,69239241910,286807286,320547592160,257684038636,-48044219515,4907532260,53240383602,266849185120,5342459856,373972190720,224241490340]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r561,lp23cb561303r565,lp23cb561303r566],[30,1200000000000,113604266880,666472776334,269710483210,300,519294314325,-612323275004,186057921358,7623897894,-39138738609,36806491950,399302877015,1199999910000,317966325786,80136897840,612323275004]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r567,lp23cb561303r568],[56,2240000000000,212061298176,560,969349386740,3544341467394,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r567,lp23cb561303r569,lp23cb561303r446],[8,320000000000,30294471168,553913932720,298630184576,80,138478483820,-31629286700,66885096592,72092678725,9815064520,106480767204,533698370240,10684919712,75219910420,747944381440,560030111278]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r460,lp23cb561303r472,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r570,lp23cb561303r571,lp23cb561303r492],[6,240000000000,22720853376,641095180800,223972638432,60,103858862865,62666043186,-80136897840,2870722739,7361298390,79860575403,400273777680,8013689784,560958286080,112829865630,148380212404]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r571,lp23cb561303r529],[2,80000000000,7573617792,101506736384,20,34619620955,-26712299280,37397219072,128700195226,-24075293792,2453766130,26620191801,133424592560,2671229928,112328549216,212736138,604331942]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r493,lp23cb561303r572,lp23cb561303r573],[4,160000000000,15147235584,40,69239241910,22599085659,74794438144,308366494782,-56443494325,4907532260,53240383602,266849185120,5342459856,224657098432,42426584979,76023684219,50540632054]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r529,lp23cb561303r567],[8,320000000000,30294471168,404325056432,80,138478483820,-106423724844,149588876288,515651725456,-96194807099,9815064520,106480767204,533698370240,10684919712,449314196864,928174802,425472276]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r574,lp23cb561303r575],[10,400000000000,37868088960,509119019748,100,173098104775,-134421918258,186986095360,643636482018,-119895443323,12268830650,133100959005,667122962800,13356149640,561642746080,928174802,860421858]⟩]
private theorem lp23cb561303k20:FQ.allOk 17 lp23cb561303c20=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c21:List FQ.C:=[⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r576,lp23cb561303r577,lp23cb561303r578],[38,1520000000000,143898738048,380,657772798145,151051436292,710547162368,3056761455366,-557426488577,46621556470,505783644219,2535067258640,50753368632,2134242435104,254559509874,658585122612,352856249576]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r538,lp23cb561303r529,lp23cb561303r579],[56,2240000000000,212061298176,560,969349386740,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,3544341467394,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r580,lp23cb561303r581,lp23cb561303r582],[8,320000000000,30294471168,553913932400,320000022400,80,138478483820,-138478483980,320,-146813296688,45380379085,9815064520,106480767204,319999976000,138478483980,21369839424,186057920158]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r538,lp23cb561303r583],[8,320000000000,30294471168,404325056432,80,138478483820,-106423724844,149588876288,515651725456,-96194807099,9815064520,106480767204,533698370240,10684919712,449314196864,425472276,928174802]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r538,lp23cb561303r576,lp23cb561303r584],[10,400000000000,37868088960,100,173098104775,-6678075920,186986095360,720839692302,-132762645037,12268830650,133100959005,667122962800,13356149640,561642746080,126883420480,76275035482,176428124788]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r585,lp23cb561303r586],[1710,68400000000000,6475443212160,17100,2554876846760,29599775916525,-16695725698752,19711213442112,73271611831734,-14370416376009,2097970041150,22760263989855,88529258171200,1006463165060,111370170660240,15170543189418,5984572294506]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r587,lp23cb561303r588],[370,14800000000000,1401119291520,3700,848531699580,6404629876675,2154055300926,2845533370336,11595693360714,-2399655323959,453946734050,4924735483185,16198232627800,69911686890,25871971802440,5056847729806,2004640470246]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r1,lp23cb561303r589,lp23cb561303r590],[30,1200000000000,113604266880,67009168952,300,80136897840,519294314325,-447171106869,176301176448,298901254524,-87684964714,36806491950,399302877015,1199999910000,2165749625280,128943952514,398364052195]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r1,lp23cb561303r591,lp23cb561303r582],[40,1600000000000,151472355840,2213953836976,400,106849197120,692392419100,-596228142492,235068235264,398535006032,15874731113,49075322600,532403836020,1599999880000,2887666167040,703077339612,796728104390]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r592,lp23cb561303r593,lp23cb561303r594],[228,9120000000000,863392428288,9120000448320,2280,3946636788870,-2631091199140,46080,-1553087619188,306681579165,279729338820,3034701865314,9119999368800,2640,2631091172740,609040418304,2013786712378]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r595,lp23cb561303r504],[4,160000000000,15147235584,203013472768,40,69239241910,-53282774468,74794438144,257684038636,-48044219515,4907532260,53240383602,266849185120,5342459856,224657098432,141824092,286807286]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r504],[44,1760000000000,166619591424,2224426018790,440,354560230,761631661010,-585543222780,821036930480,2828851461316,-527422733975,53982854860,585644219622,2931795434020,58589778301,2473355444132,2445759686]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r1,lp23cb561303r583,lp23cb561303r596],[60,2400000000000,227208533760,600,160273795680,1038588628650,160273795680,352602352896,597802509048,-239841905685,73612983900,798605754030,299177760736,2699177580736,3733143729088,386831857542,2109232018836]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r597,lp23cb561303r598],[10,400000000000,37868088960,510975369352,100,173098104775,-133493743456,186986095360,643636482018,-119895443323,12268830650,133100959005,667122962800,13356149640,561642746080,928174802,860421858]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r586,lp23cb561303r529,lp23cb561303r599],[56,2240000000000,212061298176,560,969349386740,-138478489260,3877397529040,16143638827584,-3352017148555,68705451640,745365370428,7779139156000,276956966200,17700901409600,2631091172740,3544341467394,404325056432]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r600,lp23cb561303r601,lp23cb561303r582],[8,320000000000,30294471168,553913932400,320000022400,80,138478483820,-138478483980,320,-146813296688,45380379085,9815064520,106480767204,319999976000,138478483980,21369839424,186057920158]⟩]
private theorem lp23cb561303k21:FQ.allOk 17 lp23cb561303c21=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c22:List FQ.C:=[⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r586,lp23cb561303r583],[8,320000000000,30294471168,404325056432,80,138478483820,-106423724844,149588876288,515651725456,-96194807099,9815064520,106480767204,533698370240,10684919712,449314196864,425472276,928174802]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r602,lp23cb561303r603,lp23cb561303r582],[8,320000000000,30294471168,553913932400,320000022400,80,138478483820,-138478483980,320,-146813296688,45380379085,9815064520,106480767204,319999976000,138478483980,21369839424,186057920158]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r604,lp23cb561303r605,lp23cb561303r582],[4,160000000000,15147235584,427396787200,149315092288,40,69239241910,-15814643350,33442548296,45448828165,4907532260,53240383602,266849185120,5342459856,37609955210,373972190720,336429988454]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r606,lp23cb561303r583],[4,160000000000,15147235584,203013472768,40,69239241910,-53282774468,74794438144,257684038636,-48044219515,4907532260,53240383602,266849185120,5342459856,224657098432,141824092,286807286]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r607,lp23cb561303r608],[4,160000000000,15147235584,555312472312,177788481552,40,69239241910,35903206326,537523978760,216976386120,672724470220,542615230956,-101468818075,4907532260,53240383602,31629286700,10684919712]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r457,lp23cb561303r458,lp23cb561303r426,lp23cb561303r487,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r609,lp23cb561303r610],[108,4320000000000,132503371020,408975360768,1768321408536,8670592730958,9274988450854,1080,264494544762,1166312062840,49947357647,1586111637972,3976508833148,637322973316,3365510659300,623701729929,23998287462]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r472,lp23cb561303r490,lp23cb561303r434,lp23cb561303r609,lp23cb561303r396,lp23cb561303r523,lp23cb561303r524],[4,160000000000,4907532260,15147235584,52715476020,405581773532,224657098432,40,69239241910,43423494541,96306101820,74510789960,257684038636,48044219515,53240383602,42881503260,5342459856]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r457,lp23cb561303r378,lp23cb561303r379,lp23cb561303r426,lp23cb561303r427,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r609,lp23cb561303r396,lp23cb561303r533],[44,1760000000000,53982854860,166619591424,4697781462922,440,354560230,532411666066,458439989888,475885638801,2473355444132,-585543222780,821036930480,2828851461316,527422733975,356424224678,58589778301]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r189,lp23cb561303r386,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r609,lp23cb561303r396,lp23cb561303r607,lp23cb561303r608],[4,160000000000,4907532260,15147235584,555312472312,177788481552,40,69239241910,132464492141,537523978760,216976386120,672724470220,542615230956,101468818075,53240383602,31629286700,10684919712]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r373,lp23cb561303r378,lp23cb561303r426,lp23cb561303r427,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r609,lp23cb561303r396,lp23cb561303r607,lp23cb561303r608],[4,160000000000,4907532260,15147235584,177788481552,555312472312,40,69239241910,132464492141,715312460312,216976386120,672724470220,542615230956,101468818075,53240383602,31629286700,10684919712]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r469,lp23cb561303r373,lp23cb561303r367,lp23cb561303r457,lp23cb561303r458,lp23cb561303r426,lp23cb561303r487,lp23cb561303r472,lp23cb561303r434,lp23cb561303r611],[12,480000000000,14722596780,45441706752,207292248654,700441336526,1041962816706,37184482774,120,47996574924,32054759136,138478483820,17965069080,176088439830,384657112032,260175969732,47968381137]⟩,⟨[lp23cb561303r421,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r469,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r457,lp23cb561303r458,lp23cb561303r426,lp23cb561303r487,lp23cb561303r490,lp23cb561303r612,lp23cb561303r613],[24,29445193560,90883413504,719294307445,112106822905,20375181585,25490521475,240,47968381137,95993149848,16141137135,276956967640,1691409564760,95435450660,193693650420,-951310792664,-960000000000]⟩,⟨[lp23cb561303r421,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r469,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r457,lp23cb561303r458,lp23cb561303r425,lp23cb561303r426,lp23cb561303r487,lp23cb561303r490,lp23cb561303r614],[24,29445193560,90883413504,719294307445,112106822905,20375181585,25490521475,240,47968381137,95993149848,16141137135,276956967640,960000000000,1682720357424,95435450660,193693650420,-951310792664]⟩,⟨[lp23cb561303r421,lp23cb561303r422,lp23cb561303r423,lp23cb561303r377,lp23cb561303r189,lp23cb561303r386,lp23cb561303r469,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r457,lp23cb561303r458,lp23cb561303r425,lp23cb561303r426,lp23cb561303r487,lp23cb561303r490,lp23cb561303r615],[24,29445193560,90883413504,719294307445,112106822905,20375181585,25490521475,240,47968381137,95993149848,16141137135,276956967640,8689207336,3585341942752,95435450660,193693650420,951310792664]⟩]
private theorem lp23cb561303k22:FQ.allOk 17 lp23cb561303c22=true:=by decide +kernel
@[reducible] private noncomputable def lp23cb561303c23:List FQ.C:=[⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r475,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r388,lp23cb561303r476,lp23cb561303r477,lp23cb561303r432,lp23cb561303r433,lp23cb561303r616,lp23cb561303r617,lp23cb561303r618,lp23cb561303r619],[4,160000000000,138478482540,76912920748,33869890788,40,10684919712,15998858308,9173115172,49217199664,65183337711,101102345908,21521516180,27695697084,4907532260,15147235584,717004769,20771772613]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r475,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r388,lp23cb561303r476,lp23cb561303r477,lp23cb561303r432,lp23cb561303r433,lp23cb561303r617,lp23cb561303r620,lp23cb561303r621,lp23cb561303r619],[4,160000000000,138478482540,76912920748,33869890788,40,10684919712,15998858308,9173115172,49217199664,69373865202,101102345908,21521516180,27695697084,15147235584,5624537029,4907532260,20771772613]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r377,lp23cb561303r31,lp23cb561303r475,lp23cb561303r373,lp23cb561303r366,lp23cb561303r367,lp23cb561303r369,lp23cb561303r388,lp23cb561303r476,lp23cb561303r477,lp23cb561303r432,lp23cb561303r433,lp23cb561303r616,lp23cb561303r617,lp23cb561303r622,lp23cb561303r619],[4,160000000000,138478482540,76912920748,33869890788,40,10684919712,15998858308,9173115172,49217199664,63749328173,101102345908,21521516180,27695697084,4907532260,15147235584,717004769,20771772613]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r537,lp23cb561303r493,lp23cb561303r624,lp23cb561303r625],[6,240000000000,22720853376,544520232672,60,103858862865,560958286080,-23721965025,50163822444,-15934254866,7361298390,79860575403,160273797120,560547574800,8013689784,224528297626,560958286080,504543353265]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r529,lp23cb561303r626,lp23cb561303r627],[4,160000000000,15147235584,127935386440,149315092288,40,69239241910,373972190720,320547592160,257684038636,-48044219515,4907532260,53240383602,266849185120,5342459856,286807286,373972190720,224241490340]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r373,lp23cb561303r378,lp23cb561303r628,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r577,lp23cb561303r529,lp23cb561303r629],[8,320000000000,30294471168,80,138478483820,183784116560,-124802136500,186345699600,625922195392,-137546233325,9815064520,106480767204,533698370240,10684919712,633098313424,165831177180,138766262222,183784116560]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r537,lp23cb561303r585,lp23cb561303r630,lp23cb561303r631],[26,1040000000000,98457031296,2359587674912,260,450055072415,2430819239680,626276469116,1675519865706,-312072321383,31898959690,346062493413,694519787520,2429039490800,34725989064,1457282879924,860421858,2430819239680]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r537,lp23cb561303r632,lp23cb561303r633,lp23cb561303r634],[4,160000000000,15147235584,363013488448,40,69239241910,373972190720,96019294534,257970845922,-48044219515,4907532260,53240383602,106849198080,373698383200,5342459856,860421858,373972190720,224528297626]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r537,lp23cb561303r592,lp23cb561303r635,lp23cb561303r636],[4,160000000000,15147235584,363013488448,40,69239241910,373972190720,96449505463,257970845922,-48044219515,4907532260,53240383602,106849198080,373698383200,5342459856,224528297626,430210929,373972190720]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r31,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r532,lp23cb561303r317,lp23cb561303r537,lp23cb561303r529,lp23cb561303r637,lp23cb561303r638],[4,160000000000,15147235584,363013488448,40,69239241910,373972190720,-15814643350,33442548296,-48044219515,4907532260,53240383602,106849198080,373698383200,5342459856,224528297626,373972190720,336362235510]⟩,⟨[lp23cb561303r421,lp23cb561303r363,lp23cb561303r423,lp23cb561303r377,lp23cb561303r373,lp23cb561303r378,lp23cb561303r623,lp23cb561303r472,lp23cb561303r442,lp23cb561303r434,lp23cb561303r443,lp23cb561303r374,lp23cb561303r396,lp23cb561303r317,lp23cb561303r537,lp23cb561303r1,lp23cb561303r637,lp23cb561303r583],[12,480000000000,45441706752,608047649660,120,207717725730,709120460,-159564675220,224241490340,773052115908,-144132658545,14722596780,159721150806,800547555360,16027379568,673262174836,709120460,860421858]⟩]
private theorem lp23cb561303k23:FQ.allOk 18 lp23cb561303c23=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x417tr4 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨40000003000,40000003000,-39999997000,-5380379045,40000000200,-34619620755,-5380379245,0,40000000000,120,2671229928,3999714577,-16267958749,10,1226883065,3786808896,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp23cb561303k13 0 ζ h.q.hc h.q.hi h.q.hr h.cz h.pay.pos h.pay.pole.1 re un ezr erz t0 l0 x0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lp23cb561303k8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp23cb561303k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av hmin ezr erz t0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz um hmin ezr erz az t0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit ut hmin ez ezr t0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp23cb561303k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp23cb561303k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz re ut hmin erz t0 d1x0 d1x3 d2x0
     ·rcases splitMultiple53 hwke (by decide) (426) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.limit ut hmin ez erz t0 d1x0 d2x0 d3x0
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz h.pay.floor ut ez hz.hw t0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (344) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.cz h.limit ut ay erz hz.hw t0 d1x0 d2x0 d4x0 d5x0
        ·rcases step53 a (690) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.oddLimit ut erz t0 d1x0 d2x0 d4x0 d5x0 d6x0
         ·rcases splitMultiple53 hwke (by decide) (430) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit ut ez erz t0 d1x0 d2x0 d4x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (172) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.cz h.limit ut ez erz t0 d1x0 d2x0 d6x0 d7x0 d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (346) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut ay erz t0 d1x0 d2x0 d8x0 d9x0
            ·rcases splitMultiple53 hwke (by decide) (432) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut ya erz t0 d1x0 d8x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.floor ut erz t0 d1x0 d2x0 d10x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut hmin t0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz ut hmin az hz.hw t0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut hmin hz.hw t0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut hmin ez erz t0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit h.pay.pole.1 un hmin ez ezr t0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut hmin ez erz az t0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit ut hmin ez ezr t0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k16 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.limit ut hmin ez ezr t0 d0x0 d1x0 d1x3
  ·have tf:4*(k-r+w)≤ -H:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f15 lp23cb561303k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos ut uv uk hmin ez kwz tf
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k16 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hmin ie her z0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 h.pay.floor un uv av cm hmin her hw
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hmin hg hk hs lmu xmu wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 5 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos un ut uv hmin hg hk hs lmu xmu wax0 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hmin hg hk hs xmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 6 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos un ut uv hmin hg hk hs wax0 wax1 wax2 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 un av hmin hg hk hs lmu xmu wax0 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 7 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos un ut uv hmin hg hk hs lmu xmu wax0 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k16 2 ζ h.q.hc h.q.hi h.cz h.pay.pos re ut ur ue hmin hk hs g0x0 wax0 wax1 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp23cb561303k1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k16 3 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 hmin ie hk hs g0x0 wax0 wax1 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k16 4 ζ h.q.he.2 h.q.hi h.cz h.pay.pos ut uv ue cm hmin hk hs hL hX rv g0x0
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
   ·exact False.elim (FQ.f9 lp23cb561303k8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lp23cb561303k8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hmin hg la hw high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hmin hg la high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hmin hg la high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hkpe (by decide) (333) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hmin hg high.eq wax0 wax1 d0x0
    ·rcases splitMultiple53 htri (by decide) (102) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp23cb561303k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 14 ζ h.q.hc h.q.hX h.q.hv.2 h.cz h.pay.floor av hmin ie lm high.eq g0x0 wax0 wax1 d1x1 d2x0 d3x0
       ·exact False.elim (FQ.f1 lp23cb561303k0 0 d0x0 d3x4)
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k17 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d2x0 d3x0
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 0 ζ h.q.hc h.q.hX h.q.hv.2 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 d1x1 d2x0 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d2x0 d5x2
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp23cb561303k8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d4x0 d5x0)
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lp23cb561303k8 4 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d4x0 d5x0 d6x0)
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d4x0 d8x2
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lp23cb561303k8 5 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d7x0 d8x0)
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.uCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d7x0 d10x2
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·exact False.elim (FQ.f9 lp23cb561303k8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d9x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp23cb561303k5 0 high.eq g0x0 wax0 d9x0 d10x0 d11x0)
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·exact False.elim (FQ.f9 lp23cb561303k8 7 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d11x0 d12x0)
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 d1x1 d12x0 d13x0
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·exact False.elim (FQ.f9 lp23cb561303k8 8 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d13x0 d14x0)
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·exact False.elim (FQ.f9 lp23cb561303k8 9 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d15x0 d16x0)
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·exact False.elim (FQ.f6 lp23cb561303k4 0 g0x0 wax0 d15x0 d16x0 d17x0)
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 7 ζ h.q.hc h.q.hX h.q.hv.2 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d17x0 d18x0
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d18x0 d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·exact False.elim (FQ.f9 lp23cb561303k8 10 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d19x0 d20x0)
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp23cb561303k5 1 h.q.he.2 hg high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d21x0 d22x0
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.cz h.pay.floor av ie high.eq high.w2 g0x0 wax0 wax1 d18x0 d22x0 d23x0
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 d1x1 d23x0 d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·exact False.elim (FQ.f9 lp23cb561303k8 11 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d24x0 d25x0)
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 d1x1 d25x0 d26x0
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·exact False.elim (FQ.f9 lp23cb561303k8 12 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d26x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lp23cb561303k5 2 high.eq g0x0 wax0 d26x0 d27x0 d28x0)
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 d1x1 d28x0 d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d29x0
                   ·rcases h.uCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4⟩
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k18 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.floor lm high.eq high.w2 g0x0 wax0 wax1 d1x1 d14x0 d15x0 d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor um lm high.eq g0x0 wax0 wax1 d1x1 d13x0 d16x2
    ·rcases step53 p (6773) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut hmin high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 2 ζ h.q.hc h.q.hX h.q.ha h.cz ut hmin lm high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 d0x3 d3x0 d3x1 d3x5
      ·rcases splitMultiple53 hkpe (by decide) (430) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 5 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x2 d0x3 d3x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lp23cb561303k0 1 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 7 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut hmin lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 8 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut hmin high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases splitMultiple53 hkpe (by decide) (582) with d4x0|d4x0
        ·rcases step53 p (2770) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 9 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 k (1768) with d6x0|d6x0
          ·rcases splitMultiple53 hkpe (by decide) (580) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (274) with d8x0|d8x0
            ·rcases splitMultiple53 hgap (by decide) (189) with d9x0|d9x0
             ·exact False.elim (FQ.f9 lp23cb561303k8 13 h.q.hi ay hmin wax0 d0x1 d1x0 d6x0 d8x0 d9x0)
             ·rcases step53 p (2848) with d10x0|d10x0
              ·rcases splitMultiple53 hwke (by decide) (2370) with d11x0|d11x0
               ·exact False.elim (FQ.f10 lp23cb561303k10 0 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d9x0 d10x0 d11x0)
               ·exact False.elim (FQ.f10 lp23cb561303k10 1 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d6x0 d9x0 d10x0 d11x0)
              ·rcases step53 a (546) with d11x0|d11x0
               ·rcases splitMultiple53 htri (by decide) (454) with d12x0|d12x0
                ·rcases splitMultiple53 hgap (by decide) (190) with d13x0|d13x0
                 ·exact False.elim (FQ.f8 lp23cb561303k7 0 h.q.hi hmin hg high.eq d0x1 d1x0 d12x0 d13x0)
                 ·rcases step53 p (2874) with d14x0|d14x0
                  ·rcases splitMultiple53 hwke (by decide) (2369) with d15x0|d15x0
                   ·exact False.elim (FQ.f10 lp23cb561303k10 2 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d13x0 d14x0 d15x0)
                   ·rcases splitMultiple53 hgre (by decide) (-452) with d16x0|d16x0
                    ·exact False.elim (FQ.f9 lp23cb561303k8 14 high.eq high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d6x0 d13x0 d16x0)
                    ·exact False.elim (FQ.f10 lp23cb561303k10 3 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d14x0 d15x0 d16x0)
                  ·rcases splitMultiple53 htri (by decide) (451) with d15x0|d15x0
                   ·rcases splitMultiple53 hrp (by decide) (-192) with d16x0|d16x0
                    ·rcases step53 p (2900) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2368) with d18x0|d18x0
                      ·exact False.elim (FQ.f10 lp23cb561303k10 4 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d16x0 d17x0 d18x0)
                      ·rcases splitMultiple53 hgre (by decide) (-449) with d19x0|d19x0
                       ·exact False.elim (FQ.f10 lp23cb561303k10 5 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d6x0 d16x0 d17x0 d19x0)
                       ·exact False.elim (FQ.f10 lp23cb561303k10 6 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d17x0 d18x0 d19x0)
                     ·rcases step53 k (1766) with d18x0|d18x0
                      ·rcases splitMultiple53 hkpe (by decide) (575) with d19x0|d19x0
                       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (265) with d20x0|d20x0
                        ·rcases splitMultiple53 hkpe (by decide) (574) with d21x0|d21x0
                         ·rcases step53 p (2978) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 10 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d21x0 d22x0
                          ·rcases step53 a (528) with d23x0|d23x0
                           ·rcases splitMultiple53 htri (by decide) (439) with d24x0|d24x0
                            ·rcases splitMultiple53 hkpe (by decide) (573) with d25x0|d25x0
                             ·rcases step53 p (3004) with d26x0|d26x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 11 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d25x0 d26x0
                              ·rcases splitMultiple53 htri (by decide) (436) with d27x0|d27x0
                               ·rcases splitMultiple53 hrp (by decide) (-197) with d28x0|d28x0
                                ·rcases step53 p (3030) with d29x0|d29x0
                                 ·rcases splitMultiple53 hwke (by decide) (2363) with d30x0|d30x0
                                  ·exact False.elim (FQ.f10 lp23cb561303k10 7 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d28x0 d29x0 d30x0)
                                  ·rcases splitMultiple53 hgre (by decide) (-434) with d31x0|d31x0
                                   ·exact False.elim (FQ.f10 lp23cb561303k10 8 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d18x0 d28x0 d29x0 d31x0)
                                   ·exact False.elim (FQ.f10 lp23cb561303k10 9 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d29x0 d30x0 d31x0)
                                 ·rcases step53 k (1764) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 12 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d30x0
                                  ·rcases splitMultiple53 hwke (by decide) (2363) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 13 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d30x0 d31x0
                                   ·rcases splitGap53 h.q.hp (by decide) (827) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 14 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d31x0 d32x0
                                    ·exact False.elim (FQ.f8 lp23cb561303k7 1 high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d18x0 d28x0 d32x0)
                                ·exact False.elim (FQ.f6 lp23cb561303k4 1 h.q.hi hmin hg d0x1 d1x0 d27x0 d28x0)
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k19 15 ζ h.q.hc h.q.hX h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d25x0 d26x0 d27x0
                             ·exact False.elim (FQ.f7 lp23cb561303k5 3 h.q.he.2 high.eq high.w5 d3x0 d18x0 d24x0 d25x0)
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hmin high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d23x0 d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 1 ζ h.q.hc h.q.hX h.q.hi h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d21x0 d22x0 d23x0
                         ·exact False.elim (FQ.f4 lp23cb561303k3 0 h.q.he.2 ay d18x0 d20x0 d21x0)
                        ·rcases step53 p (2952) with d21x0|d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 2 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d19x0 d21x0
                         ·rcases step53 k (1765) with d22x0|d22x0
                          ·exact False.elim (FQ.f10 lp23cb561303k10 10 ya hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d20x0 d22x0)
                          ·rcases splitMultiple53 h.hd (by decide) (128) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d19x0 d22x0 d23x0
                           ·exact False.elim (FQ.f10 lp23cb561303k10 11 ya ie high.eq high.w5 g0x0 wax0 d0x1 d3x0 d18x0 d20x0 d23x0)
                       ·exact False.elim (FQ.f9 lp23cb561303k8 15 hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d18x0 d19x0)
                      ·rcases splitMultiple53 hwke (by decide) (2368) with d19x0|d19x0
                       ·rcases splitMultiple53 h4 (by decide) (768) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hg high.eq wax0 wax1 d0x0 d1x0 d2x3 d18x0 d19x0 d20x0
                        ·rcases splitMultiple53 hgre (by decide) (-440) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lp23cb561303k5 4 hg high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases splitMultiple53 hrp (by decide) (-196) with d22x0|d22x0
                          ·rcases splitMultiple53 htri (by decide) (438) with d23x0|d23x0
                           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (262) with d24x0|d24x0
                            ·rcases splitMultiple53 hgap (by decide) (196) with d25x0|d25x0
                             ·exact False.elim (FQ.f8 lp23cb561303k7 2 h.q.hi ay d0x1 d1x0 d6x0 d20x0 d24x0 d25x0)
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 5 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d18x0 d25x0
                            ·rcases splitMultiple53 h.hd (by decide) (128) with d25x0|d25x0
                             ·exact False.elim (FQ.f4 lp23cb561303k3 1 wax0 d20x0 d25x0)
                             ·exact False.elim (FQ.f9 lp23cb561303k9 0 h.q.he.2 ya hg high.eq high.w5 wax0 d3x0 d19x0 d24x0 d25x0)
                           ·exact False.elim (FQ.f6 lp23cb561303k4 2 h.q.he.2 g0x0 wax0 d19x0 d22x0 d23x0)
                          ·exact False.elim (FQ.f7 lp23cb561303k5 5 hg high.eq wax0 d20x0 d21x0 d22x0)
                       ·rcases splitGap53 h.q.hp (by decide) (832) with d20x0|d20x0
                        ·rcases splitMultiple53 h4 (by decide) (768) with d21x0|d21x0
                         ·exact False.elim (FQ.f4 lp23cb561303k3 2 d19x0 d20x0 d21x0)
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 6 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d6x0 d19x0 d21x0
                        ·exact False.elim (FQ.f8 lp23cb561303k7 3 high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d6x0 d16x0 d20x0)
                    ·exact False.elim (FQ.f6 lp23cb561303k4 3 h.q.hi hmin hg d0x1 d1x0 d15x0 d16x0)
                   ·rcases splitMultiple53 h.hd (by decide) (128) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp23cb561303k16 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.w5 g0x0 wax0 wax1 d0x0 d1x0 d14x0 d15x0 d16x0
                    ·exact False.elim (FQ.f8 lp23cb561303k7 4 ie high.w5 g0x0 wax0 d0x1 d3x0 d6x0 d15x0 d16x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hmin high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d11x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d6x0 d10x0 d11x0
            ·rcases step53 p (2822) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 9 ζ h.q.hc h.q.hX h.cz ut hmin high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d7x0 d9x0
             ·rcases step53 k (1767) with d10x0|d10x0
              ·exact False.elim (FQ.f10 lp23cb561303k10 12 ya hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d8x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d7x0 d10x0 d11x0
               ·exact False.elim (FQ.f10 lp23cb561303k10 13 ya ie high.eq high.w5 g0x0 wax0 d0x1 d3x0 d6x0 d8x0 d11x0)
           ·exact False.elim (FQ.f9 lp23cb561303k9 1 hmin high.eq high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d6x0 d7x0)
          ·rcases splitMultiple53 hwke (by decide) (2373) with d7x0|d7x0
           ·rcases splitMultiple53 h4 (by decide) (768) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut hg high.eq wax0 wax1 d0x0 d1x0 d2x3 d6x0 d7x0 d8x0
            ·rcases splitMultiple53 hgre (by decide) (-455) with d9x0|d9x0
             ·exact False.elim (FQ.f7 lp23cb561303k5 6 hg high.eq wax0 d7x0 d8x0 d9x0)
             ·rcases splitMultiple53 hkpe (by decide) (579) with d10x0|d10x0
              ·rcases splitMultiple53 htri (by decide) (453) with d11x0|d11x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (271) with d12x0|d12x0
                ·rcases splitMultiple53 hgap (by decide) (191) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 3 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d8x0 d12x0 d13x0
                 ·rcases splitMultiple53 htri (by decide) (450) with d14x0|d14x0
                  ·rcases splitMultiple53 h.hd (by decide) (128) with d15x0|d15x0
                   ·exact False.elim (FQ.f4 lp23cb561303k3 1 wax0 d8x0 d15x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 12 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d7x0 d15x0
                  ·rcases splitMultiple53 hkpe (by decide) (578) with d15x0|d15x0
                   ·exact False.elim (FQ.f7 lp23cb561303k5 7 high.eq g0x0 wax0 d7x0 d13x0 d14x0 d15x0)
                   ·exact False.elim (FQ.f7 lp23cb561303k5 8 h.q.he.2 hg high.eq wax0 d7x0 d13x0 d15x0)
                ·rcases splitMultiple53 h.hd (by decide) (128) with d13x0|d13x0
                 ·exact False.elim (FQ.f4 lp23cb561303k3 1 wax0 d8x0 d13x0)
                 ·exact False.elim (FQ.f9 lp23cb561303k9 2 h.q.he.2 ya hg high.eq high.w5 wax0 d3x0 d7x0 d12x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 13 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d8x0 d10x0 d11x0
              ·exact False.elim (FQ.f7 lp23cb561303k5 9 h.q.he.2 hg high.eq wax0 d7x0 d9x0 d10x0)
           ·rcases splitMultiple53 hrp (by decide) (-188) with d8x0|d8x0
            ·rcases splitMultiple53 hkpe (by decide) (581) with d9x0|d9x0
             ·rcases splitMultiple53 htri (by decide) (459) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp23cb561303k7 5 h.q.hi g0x0 wax0 d0x1 d1x0 d7x0 d10x0 d11x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (270) with d12x0|d12x0
                ·rcases splitMultiple53 htri (by decide) (450) with d13x0|d13x0
                 ·rcases splitMultiple53 hkpe (by decide) (580) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 14 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d11x0 d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k20 15 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d13x0 d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d11x0 d12x0 d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 5 ζ h.q.hc h.q.hX h.cz ut ya high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d9x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 0 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d7x0 d9x0 d10x0
             ·rcases splitMultiple53 htri (by decide) (462) with d10x0|d10x0
              ·rcases splitGap53 h.q.hp (by decide) (837) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp23cb561303k5 10 h.q.he.2 hg high.eq wax0 d9x0 d10x0 d11x0)
               ·rcases step53 p (2840) with d12x0|d12x0
                ·rcases splitMultiple53 h.hd (by decide) (128) with d13x0|d13x0
                 ·exact False.elim (FQ.f4 lp23cb561303k3 3 g0x0 d8x0 d11x0 d13x0)
                 ·exact False.elim (FQ.f10 lp23cb561303k10 14 high.eq high.w5 g0x0 wax0 d0x1 d1x0 d2x3 d3x0 d4x0 d12x0 d13x0)
                ·rcases splitMultiple53 h.hd (by decide) (128) with d13x0|d13x0
                 ·exact False.elim (FQ.f4 lp23cb561303k3 3 g0x0 d8x0 d11x0 d13x0)
                 ·rcases step53 p (2910) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 1 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d13x0 d14x0
                  ·rcases splitMultiple53 h.hd (by decide) (129) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d9x0 d14x0 d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 3 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d15x0
              ·exact False.elim (FQ.f9 lp23cb561303k9 3 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d4x0 d8x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 4 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d4x0 d7x0 d8x0
        ·rcases splitMultiple53 hgre (by decide) (-465) with d5x0|d5x0
         ·rcases splitMultiple53 hkpe (by decide) (583) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 5 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d5x0 d6x0
          ·rcases splitMultiple53 htri (by decide) (466) with d7x0|d7x0
           ·rcases splitMultiple53 hgap (by decide) (187) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lp23cb561303k5 11 h.q.he.2 hg high.eq wax0 d6x0 d7x0 d8x0)
            ·rcases splitMultiple53 hwke (by decide) (2384) with d9x0|d9x0
             ·exact False.elim (FQ.f7 lp23cb561303k5 12 high.eq g0x0 wax0 d5x0 d8x0 d9x0)
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (279) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 6 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d5x0 d9x0 d10x0
              ·exact False.elim (FQ.f7 lp23cb561303k5 13 h.q.he.2 ya high.eq high.w5 d3x0 d7x0 d10x0)
           ·rcases splitMultiple53 hkpe (by decide) (584) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 6 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d7x0 d8x0
            ·rcases splitMultiple53 hgap (by decide) (187) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 7 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d8x0 d9x0
             ·rcases splitMultiple53 hkpe (by decide) (585) with d10x0|d10x0
              ·exact False.elim (FQ.f9 lp23cb561303k9 4 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d7x0 d9x0 d10x0)
              ·rcases splitMultiple53 hgre (by decide) (-467) with d11x0|d11x0
               ·rcases splitMultiple53 hwke (by decide) (2389) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lp23cb561303k5 14 high.eq g0x0 wax0 d9x0 d11x0 d12x0)
                ·rcases splitMultiple53 hkpe (by decide) (586) with d13x0|d13x0
                 ·exact False.elim (FQ.f9 lp23cb561303k9 5 h.q.hi high.eq g0x0 wax0 d0x1 d1x0 d11x0 d12x0 d13x0)
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 8 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d3x0 d13x0 d14x0
                  ·rcases splitMultiple53 hrp (by decide) (-190) with d15x0|d15x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (282) with d16x0|d16x0
                    ·rcases splitMultiple53 hgre (by decide) (-470) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 7 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d15x0 d16x0 d17x0
                     ·rcases splitMultiple53 hgap (by decide) (190) with d18x0|d18x0
                      ·exact False.elim (FQ.f6 lp23cb561303k4 4 hg high.eq d14x0 d17x0 d18x0)
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (280) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 8 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d11x0 d18x0 d19x0
                       ·rcases step53 p (2842) with d20x0|d20x0
                        ·rcases splitMultiple53 hwke (by decide) (2409) with d21x0|d21x0
                         ·exact False.elim (FQ.f10 lp23cb561303k10 15 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d18x0 d20x0 d21x0)
                         ·rcases splitMultiple53 htri (by decide) (468) with d22x0|d22x0
                          ·exact False.elim (FQ.f10 lp23cb561303k11 0 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d20x0 d21x0 d22x0)
                          ·rcases splitMultiple53 hwke (by decide) (2411) with d23x0|d23x0
                           ·exact False.elim (FQ.f7 lp23cb561303k5 15 h.q.he.2 high.eq g0x0 wax0 d18x0 d22x0 d23x0)
                           ·rcases splitMultiple53 h.hd (by decide) (130) with d24x0|d24x0
                            ·exact False.elim (FQ.f7 lp23cb561303k6 0 high.eq g0x0 wax0 d18x0 d23x0 d24x0)
                            ·exact False.elim (FQ.f11 lp23cb561303k12 0 h.q.he.2 ay high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d16x0 d20x0 d24x0)
                        ·rcases splitMultiple53 h.hd (by decide) (130) with d21x0|d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 9 ζ h.q.hc h.q.hX h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d11x0 d20x0 d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 10 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d17x0 d21x0
                    ·rcases splitMultiple53 hwke (by decide) (2410) with d17x0|d17x0
                     ·exact False.elim (FQ.f9 lp23cb561303k9 6 h.q.he.2 ya high.eq high.w5 g0x0 wax0 d3x0 d15x0 d16x0 d17x0)
                     ·rcases splitMultiple53 hgre (by decide) (-471) with d18x0|d18x0
                      ·rcases splitMultiple53 hwke (by decide) (2412) with d19x0|d19x0
                       ·exact False.elim (FQ.f7 lp23cb561303k6 1 high.eq g0x0 wax0 d15x0 d18x0 d19x0)
                       ·rcases splitMultiple53 h.hd (by decide) (130) with d20x0|d20x0
                        ·exact False.elim (FQ.f6 lp23cb561303k4 5 g0x0 wax0 d15x0 d19x0 d20x0)
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 11 ζ h.q.hc h.q.hX h.q.he.2 h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d20x0
                      ·exact False.elim (FQ.f7 lp23cb561303k6 2 h.q.he.2 ya high.eq high.w5 d3x0 d16x0 d18x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 12 ζ h.q.hc h.q.hX h.cz h.pay.floor ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d0x1 d1x0 d3x0 d14x0 d15x0
               ·rcases splitMultiple53 hgap (by decide) (188) with d12x0|d12x0
                ·exact False.elim (FQ.f7 lp23cb561303k6 3 h.q.he.2 hg high.eq wax0 d10x0 d11x0 d12x0)
                ·rcases splitMultiple53 hwke (by decide) (2393) with d13x0|d13x0
                 ·exact False.elim (FQ.f7 lp23cb561303k6 4 h.q.he.2 high.eq g0x0 wax0 d7x0 d12x0 d13x0)
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d14x0|d14x0
                  ·exact False.elim (FQ.f7 lp23cb561303k6 5 high.eq g0x0 wax0 d11x0 d13x0 d14x0)
                  ·rcases splitMultiple53 hkpe (by decide) (589) with d15x0|d15x0
                   ·exact False.elim (FQ.f7 lp23cb561303k6 6 high.eq g0x0 wax0 d7x0 d11x0 d14x0 d15x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 13 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d11x0 d15x0
         ·rcases splitGap53 h.q.hp (by decide) (838) with d6x0|d6x0
          ·exact False.elim (FQ.f7 lp23cb561303k6 7 h.q.he.2 hg high.eq wax0 d4x0 d5x0 d6x0)
          ·rcases splitMultiple53 hgap (by decide) (187) with d7x0|d7x0
           ·exact False.elim (FQ.f4 lp23cb561303k3 4 d5x0 d6x0 d7x0)
           ·rcases splitMultiple53 hwke (by decide) (2379) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lp23cb561303k6 8 high.eq g0x0 wax0 d6x0 d7x0 d8x0)
            ·rcases splitMultiple53 hkpe (by decide) (583) with d9x0|d9x0
             ·rcases step53 p (2814) with d10x0|d10x0
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp23cb561303k6 9 high.eq g0x0 wax0 d7x0 d8x0 d11x0)
               ·exact False.elim (FQ.f10 lp23cb561303k11 1 high.eq high.w5 g0x0 wax0 d0x1 d1x0 d2x3 d3x0 d9x0 d10x0 d11x0)
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp23cb561303k6 9 high.eq g0x0 wax0 d7x0 d8x0 d11x0)
               ·rcases step53 p (2884) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 14 ζ h.q.hc h.q.hX h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d9x0 d11x0 d12x0
                ·rcases splitMultiple53 h.hd (by decide) (129) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k21 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d4x0 d12x0 d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 0 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d9x0 d13x0
             ·rcases step53 p (2788) with d10x0|d10x0
              ·exact False.elim (FQ.f10 lp23cb561303k11 2 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d5x0 d7x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (128) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp23cb561303k6 9 high.eq g0x0 wax0 d7x0 d8x0 d11x0)
               ·rcases splitMultiple53 hgap (by decide) (189) with d12x0|d12x0
                ·exact False.elim (FQ.f6 lp23cb561303k4 6 hg high.eq d5x0 d11x0 d12x0)
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (277) with d13x0|d13x0
                 ·rcases splitMultiple53 hgap (by decide) (190) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 9 ζ h.q.hc h.q.hX h.q.hi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x3 d11x0 d13x0 d14x0
                  ·rcases step53 p (2858) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2389) with d16x0|d16x0
                    ·exact False.elim (FQ.f10 lp23cb561303k11 3 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d14x0 d15x0 d16x0)
                    ·rcases splitMultiple53 hgre (by decide) (-460) with d17x0|d17x0
                     ·rcases splitMultiple53 hwke (by decide) (2391) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lp23cb561303k6 10 high.eq g0x0 wax0 d14x0 d17x0 d18x0)
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (276) with d19x0|d19x0
                       ·exact False.elim (FQ.f11 lp23cb561303k12 1 ay high.eq high.w5 g0x0 wax0 d0x1 d1x0 d2x3 d15x0 d17x0 d18x0 d19x0)
                       ·rcases splitMultiple53 h.hd (by decide) (129) with d20x0|d20x0
                        ·exact False.elim (FQ.f7 lp23cb561303k6 11 high.eq g0x0 wax0 d14x0 d18x0 d20x0)
                        ·exact False.elim (FQ.f11 lp23cb561303k12 2 h.q.he.2 ay high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d13x0 d15x0 d20x0)
                     ·exact False.elim (FQ.f10 lp23cb561303k11 4 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d15x0 d16x0 d17x0)
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d9x0 d15x0 d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp23cb561303k23 10 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut ay high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d13x0 d16x0
                 ·rcases step53 p (2832) with d14x0|d14x0
                  ·rcases splitMultiple53 hwke (by decide) (2390) with d15x0|d15x0
                   ·exact False.elim (FQ.f10 lp23cb561303k11 5 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d12x0 d14x0 d15x0)
                   ·rcases splitMultiple53 hgre (by decide) (-463) with d16x0|d16x0
                    ·rcases splitMultiple53 hwke (by decide) (2392) with d17x0|d17x0
                     ·exact False.elim (FQ.f7 lp23cb561303k6 12 high.eq g0x0 wax0 d12x0 d16x0 d17x0)
                     ·rcases splitMultiple53 h.hd (by decide) (129) with d18x0|d18x0
                      ·exact False.elim (FQ.f7 lp23cb561303k6 13 high.eq g0x0 wax0 d12x0 d17x0 d18x0)
                      ·exact False.elim (FQ.f10 lp23cb561303k11 6 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d5x0 d14x0 d18x0)
                    ·exact False.elim (FQ.f10 lp23cb561303k11 7 h.q.he.2 high.eq high.w5 g0x0 wax0 d1x0 d2x3 d3x0 d14x0 d15x0 d16x0)
                  ·rcases step53 k (1781) with d15x0|d15x0
                   ·exact False.elim (FQ.f10 lp23cb561303k11 8 ya high.eq high.w5 g0x0 wax0 d0x1 d1x0 d3x0 d11x0 d13x0 d15x0)
                   ·rcases splitMultiple53 h.hd (by decide) (129) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x3 d12x0 d15x0 d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 3 ζ h.q.hc h.q.hX h.q.he.2 h.cz ut high.eq high.w5 g0x0 wax0 wax1 d0x0 d1x0 d2x3 d3x0 d5x0 d16x0
       ·exact False.elim (FQ.f3 lp23cb561303k2 1 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lp23cb561303k4 7 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz h.pay.floor av hmin lm high.eq high.w2 g0x0 wax0 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz ut hmin high.eq high.w2 g0x0 wax0 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.cz h.pay.floor ut uv hmin ie high.eq high.w5 g0x0 wax0 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz ut hmin ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.cz ut hmin ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 h.pay.floor av hmin lm high.eq g0x0 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 h.pay.floor av hmin lm high.w2 g0x0 g0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 h.pay.floor av cm hmin lm high.w2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp23cb561303k22 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 h.pay.floor av cm hmin lm high.w2 g0x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x417tr4

section ProofsLocalPay72PriceProofF12863x398
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp433ee7bf58r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp433ee7bf58r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp433ee7bf58r2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lp433ee7bf58r3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lp433ee7bf58r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp433ee7bf58r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp433ee7bf58r6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp433ee7bf58r7:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp433ee7bf58r8:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp433ee7bf58r9:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp433ee7bf58r10:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp433ee7bf58r11:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp433ee7bf58r12:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp433ee7bf58r13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp433ee7bf58r14:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp433ee7bf58r15:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp433ee7bf58r16:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp433ee7bf58r17:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp433ee7bf58r18:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp433ee7bf58r19:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp433ee7bf58r20:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def lp433ee7bf58r21:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp433ee7bf58r22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r23:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lp433ee7bf58r24:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 4)
private noncomputable def lp433ee7bf58r25:FQ.R:=.le (.v 3) (.k 684)
private noncomputable def lp433ee7bf58r26:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp433ee7bf58r27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp433ee7bf58r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 1024))
private noncomputable def lp433ee7bf58r29:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 127))
private noncomputable def lp433ee7bf58r30:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp433ee7bf58r31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp433ee7bf58r32:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lp433ee7bf58r33:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp433ee7bf58r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp433ee7bf58r35:FQ.R:=.le (.v 5) (.k 682)
private noncomputable def lp433ee7bf58r36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp433ee7bf58r37:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp433ee7bf58r38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp433ee7bf58r39:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp433ee7bf58r40:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp433ee7bf58r41:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp433ee7bf58r42:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp433ee7bf58r43:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp433ee7bf58r44:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp433ee7bf58r45:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp433ee7bf58r46:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lp433ee7bf58r47:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lp433ee7bf58r48:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp433ee7bf58r49:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp433ee7bf58r50:FQ.R:=.le (.v 6) (.k 684)
private noncomputable def lp433ee7bf58r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp433ee7bf58r52:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp433ee7bf58r53:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp433ee7bf58r54:FQ.R:=.le (.v 4) (.k 682)
private noncomputable def lp433ee7bf58r55:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp433ee7bf58r56:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp433ee7bf58r57:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp433ee7bf58r58:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp433ee7bf58r59:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp433ee7bf58r60:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp433ee7bf58r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp433ee7bf58r62:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp433ee7bf58r63:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp433ee7bf58r64:FQ.R:=.le (.k 1024) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp433ee7bf58r65:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp433ee7bf58r66:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp433ee7bf58r67:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lp433ee7bf58r68:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp433ee7bf58r69:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp433ee7bf58r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lp433ee7bf58r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lp433ee7bf58r72:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 1024))
private noncomputable def lp433ee7bf58r73:FQ.R:=.le (.v 7) (.k 716)
private noncomputable def lp433ee7bf58r74:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp433ee7bf58r75:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp433ee7bf58r76:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp433ee7bf58r77:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def lp433ee7bf58r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r79:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 341))
private noncomputable def lp433ee7bf58r80:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 7)
private noncomputable def lp433ee7bf58r81:FQ.R:=.le (.v 5) (.k 1310)
private noncomputable def lp433ee7bf58r82:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp433ee7bf58r83:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp433ee7bf58r84:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp433ee7bf58r85:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp433ee7bf58r86:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lp433ee7bf58r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r88:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def lp433ee7bf58r89:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp433ee7bf58r90:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp433ee7bf58r91:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def lp433ee7bf58r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r93:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp433ee7bf58r94:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp433ee7bf58r95:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def lp433ee7bf58r96:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp433ee7bf58r97:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def lp433ee7bf58r98:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp433ee7bf58r99:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp433ee7bf58r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 1024))
private noncomputable def lp433ee7bf58r101:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp433ee7bf58r102:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp433ee7bf58r103:FQ.R:=.le (.v 8) (.k 718)
private noncomputable def lp433ee7bf58r104:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp433ee7bf58r105:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp433ee7bf58r106:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp433ee7bf58r107:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp433ee7bf58r108:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r109:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp433ee7bf58r110:FQ.R:=.le (.v 8) (.k 853)
private noncomputable def lp433ee7bf58r111:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp433ee7bf58r112:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp433ee7bf58r113:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lp433ee7bf58r114:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp433ee7bf58r115:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp433ee7bf58r116:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def lp433ee7bf58r117:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r118:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp433ee7bf58r119:FQ.R:=.le (.v 10) (.k 1328)
private noncomputable def lp433ee7bf58r120:FQ.R:=.le (.v 9) (.k 1364)
private noncomputable def lp433ee7bf58r121:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (19521337131) (.sub (.v 0) (.v 1))) (.mul (19580484245) (.v 1))) (.mul (-21861169270) (.v 2))) (.mul (4277161411) (.v 3))) (.mul (13560663989) (.sub (.v 4) (.v 5)))) (.mul (-17837809400) (.v 6))) (.mul (-1398465390) (.sub (.v 7) (.v 5)))) (.mul (2960301495) (.v 8))) (.mul (396521403) (.v 9))) (.mul (593631317) (.v 10))) (.mul (30000000100) (.v 11))) (.mul (716985997) (.v 12))) (.mul (372491264) (.v 13))) (.mul (174808174) (.v 14))) (.k 0)
private noncomputable def lp433ee7bf58r122:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp433ee7bf58r123:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp433ee7bf58r124:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp433ee7bf58r125:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp433ee7bf58r126:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp433ee7bf58r127:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp433ee7bf58r128:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp433ee7bf58r129:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp433ee7bf58r130:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp433ee7bf58r131:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp433ee7bf58r132:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp433ee7bf58r133:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp433ee7bf58r134:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp433ee7bf58r135:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lp433ee7bf58r136:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def lp433ee7bf58r137:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp433ee7bf58r138:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp433ee7bf58r139:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp433ee7bf58r140:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp433ee7bf58r141:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp433ee7bf58r142:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp433ee7bf58r143:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.neg (.k 2)))
private noncomputable def lp433ee7bf58r144:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp433ee7bf58r145:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp433ee7bf58r146:FQ.R:=.le (.mul (1024) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp433ee7bf58r147:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp433ee7bf58r148:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp433ee7bf58r149:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp433ee7bf58r150:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp433ee7bf58r151:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp433ee7bf58r152:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp433ee7bf58r153:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp433ee7bf58r154:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp433ee7bf58r155:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp433ee7bf58r156:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp433ee7bf58r157:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp433ee7bf58r158:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp433ee7bf58r159:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp433ee7bf58r160:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp433ee7bf58r161:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp433ee7bf58r162:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp433ee7bf58r163:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp433ee7bf58r164:FQ.R:=.le (.k 1024) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp433ee7bf58r165:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp433ee7bf58r166:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp433ee7bf58r167:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp433ee7bf58r168:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp433ee7bf58r169:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp433ee7bf58r170:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp433ee7bf58r171:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp433ee7bf58r172:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r173:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp433ee7bf58r174:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp433ee7bf58r175:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp433ee7bf58r176:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp433ee7bf58r177:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp433ee7bf58r178:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp433ee7bf58r179:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp433ee7bf58r180:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp433ee7bf58r181:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp433ee7bf58r182:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r183:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp433ee7bf58r184:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp433ee7bf58r185:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp433ee7bf58r186:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp433ee7bf58r187:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp433ee7bf58r188:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp433ee7bf58r189:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp433ee7bf58r190:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r191:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r192:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp433ee7bf58r193:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r194:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp433ee7bf58r195:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp433ee7bf58r196:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp433ee7bf58r197:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (19521337131) (.sub (.v 0) (.v 1))) (.mul (19580484245) (.v 1))) (.mul (-21861169270) (.v 2))) (.mul (4277161411) (.v 3))) (.mul (13560663989) (.sub (.v 4) (.v 5)))) (.mul (-17837809400) (.v 6))) (.mul (-1398465390) (.sub (.v 7) (.v 5)))) (.mul (2960301495) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (396521403) (.v 9))) (.mul (593631317) (.v 10))) (.mul (-9229656991) (.v 11))) (.mul (30000000100) (.v 12))) (.mul (716985997) (.v 13))) (.mul (372491264) (.v 14))) (.mul (174808174) (.v 15))) (.k 0)
private noncomputable def lp433ee7bf58r198:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lp433ee7bf58r199:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lp433ee7bf58r200:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp433ee7bf58r201:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lp433ee7bf58r202:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lp433ee7bf58r203:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp433ee7bf58r204:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 15)
private noncomputable def lp433ee7bf58r205:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp433ee7bf58r206:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp433ee7bf58r207:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp433ee7bf58r208:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lp433ee7bf58r209:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp433ee7bf58r210:FQ.R:=.le (.mul (-15) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r211:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp433ee7bf58r212:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp433ee7bf58r213:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp433ee7bf58r214:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp433ee7bf58r215:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lp433ee7bf58r216:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lp433ee7bf58r217:FQ.R:=.le (.mul (3) (.k 1024)) (.v 14)
private noncomputable def lp433ee7bf58r218:FQ.R:=.le (.mul (30) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r219:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lp433ee7bf58r220:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r221:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp433ee7bf58r222:FQ.R:=.le (.add (.k 718) (.k 1)) (.v 4)
private noncomputable def lp433ee7bf58r223:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp433ee7bf58r224:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp433ee7bf58r225:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp433ee7bf58r226:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp433ee7bf58r227:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def lp433ee7bf58r228:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def lp433ee7bf58r229:FQ.R:=.le (.mul (-10) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r230:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp433ee7bf58r231:FQ.R:=.le (.v 16) (.mul (2) (.k 1024))
private noncomputable def lp433ee7bf58r232:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lp433ee7bf58r233:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r234:FQ.R:=.le (.v 16) (.mul (3) (.k 1024))
private noncomputable def lp433ee7bf58r235:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def lp433ee7bf58r236:FQ.R:=.le (.mul (6) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r237:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def lp433ee7bf58r238:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp433ee7bf58r239:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lp433ee7bf58r240:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp433ee7bf58r241:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp433ee7bf58r242:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp433ee7bf58r243:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp433ee7bf58r244:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp433ee7bf58r245:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lp433ee7bf58r246:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp433ee7bf58r247:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lp433ee7bf58r248:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp433ee7bf58r249:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp433ee7bf58r250:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lp433ee7bf58r251:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r252:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lp433ee7bf58r253:FQ.R:=.le (.mul (-13) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r254:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lp433ee7bf58r255:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp433ee7bf58r256:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 358))
private noncomputable def lp433ee7bf58r257:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def lp433ee7bf58r258:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp433ee7bf58r259:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp433ee7bf58r260:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r261:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp433ee7bf58r262:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 341))
private noncomputable def lp433ee7bf58r263:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def lp433ee7bf58r264:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 342))
private noncomputable def lp433ee7bf58r265:FQ.R:=.le (.v 9) (.k 1346)
private noncomputable def lp433ee7bf58r266:FQ.R:=.le (.add (.k 1346) (.k 1)) (.v 9)
private noncomputable def lp433ee7bf58r267:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 343))
private noncomputable def lp433ee7bf58r268:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def lp433ee7bf58r269:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def lp433ee7bf58r270:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp433ee7bf58r271:FQ.R:=.le (.v 10) (.k 1379)
private noncomputable def lp433ee7bf58r272:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp433ee7bf58r273:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lp433ee7bf58r274:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp433ee7bf58r275:FQ.R:=.le (.add (.k 1310) (.k 1)) (.v 9)
private noncomputable def lp433ee7bf58r276:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp433ee7bf58r277:FQ.R:=.le (.v 9) (.k 1328)
private noncomputable def lp433ee7bf58r278:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp433ee7bf58r279:FQ.R:=.le (.add (.k 1328) (.k 1)) (.v 9)
private noncomputable def lp433ee7bf58r280:FQ.R:=.le (.v 10) (.k 1371)
private noncomputable def lp433ee7bf58r281:FQ.R:=.le (.add (.k 1371) (.k 1)) (.v 10)
private noncomputable def lp433ee7bf58r282:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def lp433ee7bf58r283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 342))
private noncomputable def lp433ee7bf58r284:FQ.R:=.le (.mul (2) (.add (.k 342) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp433ee7bf58r285:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp433ee7bf58r286:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp433ee7bf58r287:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r288:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp433ee7bf58r289:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r290:FQ.R:=.le (.v 9) (.k 3389)
private noncomputable def lp433ee7bf58r291:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp433ee7bf58r292:FQ.R:=.le (.add (.k 3389) (.k 1)) (.v 9)
private noncomputable def lp433ee7bf58r293:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp433ee7bf58r294:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r295:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp433ee7bf58r296:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp433ee7bf58r297:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp433ee7bf58r298:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp433ee7bf58r299:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp433ee7bf58r300:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp433ee7bf58r301:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r302:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp433ee7bf58r303:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lp433ee7bf58r304:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def lp433ee7bf58r305:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lp433ee7bf58r306:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def lp433ee7bf58r307:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp433ee7bf58r308:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def lp433ee7bf58r309:FQ.R:=.le (.v 17) (.mul (3) (.k 1024))
private noncomputable def lp433ee7bf58r310:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp433ee7bf58r311:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def lp433ee7bf58r312:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp433ee7bf58r313:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (5) (.v 17))) (.v 15)
private noncomputable def lp433ee7bf58r314:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def lp433ee7bf58r315:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul (2) (.k 0))
@[reducible] private noncomputable def lp433ee7bf58c0:List FQ.C:=[⟨[lp433ee7bf58r0,lp433ee7bf58r1],[1,1]⟩,⟨[lp433ee7bf58r1,lp433ee7bf58r0],[1,1]⟩,⟨[lp433ee7bf58r2,lp433ee7bf58r3],[1,1]⟩]
private theorem lp433ee7bf58k0:FQ.allOk 1 lp433ee7bf58c0=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c1:List FQ.C:=[⟨[lp433ee7bf58r0,lp433ee7bf58r4,lp433ee7bf58r5],[1,2,1]⟩,⟨[lp433ee7bf58r6,lp433ee7bf58r7,lp433ee7bf58r8],[2,1,1]⟩,⟨[lp433ee7bf58r9,lp433ee7bf58r10,lp433ee7bf58r11],[2,1,1]⟩,⟨[lp433ee7bf58r6,lp433ee7bf58r12,lp433ee7bf58r13],[2,1,1]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r15,lp433ee7bf58r4],[2,1,1]⟩,⟨[lp433ee7bf58r16,lp433ee7bf58r0,lp433ee7bf58r17],[1,1,1]⟩]
private theorem lp433ee7bf58k1:FQ.allOk 2 lp433ee7bf58c1=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c2:List FQ.C:=[⟨[lp433ee7bf58r18,lp433ee7bf58r19],[1,1]⟩]
private theorem lp433ee7bf58k2:FQ.allOk 3 lp433ee7bf58c2=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c3:List FQ.C:=[⟨[lp433ee7bf58r20,lp433ee7bf58r21,lp433ee7bf58r22,lp433ee7bf58r23,lp433ee7bf58r24,lp433ee7bf58r25],[8,-4,1,4,4,8]⟩]
private theorem lp433ee7bf58k3:FQ.allOk 5 lp433ee7bf58c3=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c4:List FQ.C:=[⟨[lp433ee7bf58r14,lp433ee7bf58r26,lp433ee7bf58r27,lp433ee7bf58r28,lp433ee7bf58r29],[4,4,4,1,4]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r30,lp433ee7bf58r31,lp433ee7bf58r32,lp433ee7bf58r33,lp433ee7bf58r34,lp433ee7bf58r35],[3,2,3,4,1,1,6]⟩,⟨[lp433ee7bf58r6,lp433ee7bf58r36,lp433ee7bf58r37,lp433ee7bf58r32,lp433ee7bf58r38,lp433ee7bf58r39,lp433ee7bf58r40],[5,3,3,4,1,6,3]⟩,⟨[lp433ee7bf58r6,lp433ee7bf58r36,lp433ee7bf58r41,lp433ee7bf58r42,lp433ee7bf58r43,lp433ee7bf58r44],[2,1,1,1,-3,1]⟩]
private theorem lp433ee7bf58k4:FQ.allOk 6 lp433ee7bf58c4=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c5:List FQ.C:=[⟨[lp433ee7bf58r14,lp433ee7bf58r45,lp433ee7bf58r32,lp433ee7bf58r46,lp433ee7bf58r47,lp433ee7bf58r48,lp433ee7bf58r49,lp433ee7bf58r50],[3,3,4,3,1,2,3,8]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r30,lp433ee7bf58r31,lp433ee7bf58r32,lp433ee7bf58r51,lp433ee7bf58r52,lp433ee7bf58r53,lp433ee7bf58r54],[3,3,5,6,1,-1,1,9]⟩,⟨[lp433ee7bf58r6,lp433ee7bf58r55,lp433ee7bf58r32,lp433ee7bf58r56,lp433ee7bf58r57,lp433ee7bf58r58,lp433ee7bf58r59,lp433ee7bf58r44],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lp433ee7bf58k5:FQ.allOk 7 lp433ee7bf58c5=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c6:List FQ.C:=[⟨[lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r37,lp433ee7bf58r60,lp433ee7bf58r61,lp433ee7bf58r62,lp433ee7bf58r63,lp433ee7bf58r64,lp433ee7bf58r65],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r30,lp433ee7bf58r31,lp433ee7bf58r60,lp433ee7bf58r66,lp433ee7bf58r67,lp433ee7bf58r68,lp433ee7bf58r69,lp433ee7bf58r70],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r30,lp433ee7bf58r31,lp433ee7bf58r60,lp433ee7bf58r66,lp433ee7bf58r67,lp433ee7bf58r68,lp433ee7bf58r69,lp433ee7bf58r71],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r30,lp433ee7bf58r31,lp433ee7bf58r60,lp433ee7bf58r66,lp433ee7bf58r67,lp433ee7bf58r69,lp433ee7bf58r72,lp433ee7bf58r73],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp433ee7bf58r74,lp433ee7bf58r75,lp433ee7bf58r76,lp433ee7bf58r77,lp433ee7bf58r78,lp433ee7bf58r79,lp433ee7bf58r80,lp433ee7bf58r81,lp433ee7bf58r82],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r30,lp433ee7bf58r83,lp433ee7bf58r84,lp433ee7bf58r85,lp433ee7bf58r86,lp433ee7bf58r87,lp433ee7bf58r88],[12,8,4,4,12,8,-3,12]⟩,⟨[lp433ee7bf58r6,lp433ee7bf58r89,lp433ee7bf58r90,lp433ee7bf58r91,lp433ee7bf58r92,lp433ee7bf58r93,lp433ee7bf58r94,lp433ee7bf58r95],[14,4,12,8,-3,6,6,12]⟩]
private theorem lp433ee7bf58k6:FQ.allOk 8 lp433ee7bf58c6=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c7:List FQ.C:=[⟨[lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r96,lp433ee7bf58r97,lp433ee7bf58r98,lp433ee7bf58r99,lp433ee7bf58r100,lp433ee7bf58r101,lp433ee7bf58r102,lp433ee7bf58r103],[14,2,2,12,6,-6,1,6,6,16]⟩,⟨[lp433ee7bf58r14,lp433ee7bf58r104,lp433ee7bf58r105,lp433ee7bf58r106,lp433ee7bf58r107,lp433ee7bf58r77,lp433ee7bf58r108,lp433ee7bf58r109,lp433ee7bf58r110,lp433ee7bf58r111],[3,1,3,1,4,4,-1,2,4,1]⟩]
private theorem lp433ee7bf58k7:FQ.allOk 9 lp433ee7bf58c7=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c8:List FQ.C:=[⟨[lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r112,lp433ee7bf58r113,lp433ee7bf58r114,lp433ee7bf58r115,lp433ee7bf58r116,lp433ee7bf58r117,lp433ee7bf58r118,lp433ee7bf58r119,lp433ee7bf58r120,lp433ee7bf58r110],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lp433ee7bf58k8:FQ.allOk 11 lp433ee7bf58c8=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c9:List FQ.C:=[⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r127,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r130,lp433ee7bf58r131,lp433ee7bf58r132,lp433ee7bf58r133,lp433ee7bf58r134],[1,2960301495,6938469565,59147114,30000000100,396521403,593631317,5254957834,6907240765,5254957834,5675610801,16000,-4277145411,716985997,372491264,174808174]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r130,lp433ee7bf58r140,lp433ee7bf58r141,lp433ee7bf58r142,lp433ee7bf58r143],[4,11841205980,2867943988,1489965056,29311574928,48773709596,236588456,120000000400,1586085612,24324397198,42039662672,22702507204,48648794396,699232696,21949871930,5869104333]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r141,lp433ee7bf58r142,lp433ee7bf58r145,lp433ee7bf58r146,lp433ee7bf58r82],[12,35523617940,8603831964,4469895168,45404822408,166148523960,23412272572,22702507204,360000001200,4758256836,72973191594,2097698088,65849615790,168648890392,24554909599,171524002424]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r147,lp433ee7bf58r141,lp433ee7bf58r148,lp433ee7bf58r59,lp433ee7bf58r149,lp433ee7bf58r150,lp433ee7bf58r151],[4,11841205980,2867943988,1489965056,78085348524,236588456,120000000400,1586085612,2374525268,5869104333,699232696,84324445196,87444677080,35675650800,48648794396,71351237600]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r141,lp433ee7bf58r142,lp433ee7bf58r145,lp433ee7bf58r146,lp433ee7bf58r152,lp433ee7bf58r153],[2,5920602990,1433971994,744982528,60903827532,118294228,60000000200,793042806,12162198599,21861153270,349616348,10974935965,13814465530,519064216,11351253602,21861185270]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r139,lp433ee7bf58r140,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r154,lp433ee7bf58r143],[12,35523617940,8603831964,4469895168,211553346368,23412272572,22702507204,360000001200,4758256836,2500366432,168648890392,2097698088,169023635992,131699231580,7123575804,17607312999]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r145,lp433ee7bf58r154,lp433ee7bf58r146],[12,35523617940,8603831964,4469895168,45404822408,166148523960,23412272572,22702507204,360000001200,4758256836,2097698088,171524002424,131699231580,168648890392,7123575804,24554909599]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r155,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r156,lp433ee7bf58r145,lp433ee7bf58r148,lp433ee7bf58r157],[1,2960301495,716985997,372491264,11968705067,7552616064,59147114,30000000100,396521403,11968721067,174808174,21861169270,993785102,5869104333,6293094266,593631317]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r158,lp433ee7bf58r155,lp433ee7bf58r140,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r159,lp433ee7bf58r143],[4,11841205980,2867943988,1489965056,71351237600,6734046924,236588456,120000000400,1586085612,21197236656,22702507204,48648794396,699232696,87444677080,2374525268,5869104333]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r124,lp433ee7bf58r158,lp433ee7bf58r155,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r145,lp433ee7bf58r159,lp433ee7bf58r146],[2,5920602990,1433971994,744982528,11351221602,27691420660,118294228,60000000200,793042806,10598618328,11351253602,349616348,43722338540,24324397198,1187262634,3146547133]⟩]
private theorem lp433ee7bf58k9:FQ.allOk 15 lp433ee7bf58c9=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c10:List FQ.C:=[⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r162,lp433ee7bf58r163,lp433ee7bf58r127,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r166],[8,23682411960,5735887976,2979930112,42092801505,164445054166,29198322335,473176912,240000000800,1984908590,7921221760,11167461662,25246917755,140459675528,11810577814,1398465392,1187262634]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r163,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r168,lp433ee7bf58r166],[12,35523617940,8603831964,4469895168,62703240371,294305387409,7067710587,22399450899,709765368,360000001200,23791284180,28381795569,234508416372,21685683901,2097698088,992454295,1780893951]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r168,lp433ee7bf58r170],[1,2960301495,716985997,372491264,3512755694,1072925924,59147114,30000000100,11623447846,593631317,4231770539,5467200132,8196984569,4219268512,174808174,132173801,13606054861]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r172,lp433ee7bf58r173],[4,11841205980,2867943988,1489965056,6214187348,31466513940,236588456,120000000400,2374525268,16927082156,32787938276,34598085294,35686990270,5914495207,699232696,793042806,7930428060]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r174],[4,11841205980,2867943988,1489965056,38585978264,38980858640,1716240712,16927082156,236588456,120000000400,7930428060,24324397198,70285075564,5914495207,699232696,21949871930,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r175],[4,11841205980,2867943988,1489965056,5958989048,236588456,120000000400,7930428060,2374525268,16927082156,1716240712,32787938276,13055774432,25507588892,5914495207,699232696,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r176,lp433ee7bf58r177],[4,11841205980,2867943988,1489965056,14794694084,7259146400,1716240712,20892296186,236588456,120000000400,24324397198,46493791384,5914495207,699232696,21949871930,11895642090,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r178],[4,11841205980,2867943988,1489965056,672037008,236588456,120000000400,5286952040,2374525268,16927082156,1716240712,32787938276,10412298412,28151064912,5914495207,699232696,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r179],[8,23682411960,5735887976,2979930112,1300157352,3944388720,65575876552,473176912,240000000800,5286952040,48648794396,3432481424,87700630728,11828990414,1398465392,43899743860,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r180,lp433ee7bf58r173],[4,11841205980,2867943988,1489965056,19953669300,6214187348,236588456,120000000400,2374525268,16927082156,32787938276,18864828324,51420247240,5914495207,699232696,793042806,7930428060]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r167,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r174],[4,11841205980,2867943988,1489965056,19095548944,1716240712,236588456,120000000400,7930428060,7397315042,16927082156,33867564088,36417511476,5914495207,699232696,5022789774,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r175],[4,11841205980,2867943988,1489965056,1716240712,28487083416,236588456,120000000400,7930428060,20023542338,4300854860,38563363324,5914495207,699232696,17649017070,4695735236,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r176,lp433ee7bf58r182,lp433ee7bf58r177],[20,59206029900,14339719940,7449825280,46084558850,10552121320,125914489830,1182942280,600000002000,121621985990,223887753360,29572476035,3496163480,109749359650,46606405110,429060178,3536153852]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r178],[4,11841205980,2867943988,1489965056,1716240712,28487083416,236588456,120000000400,5286952040,20023542338,4300854860,38563363324,5914495207,699232696,17649017070,2052259216,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r179],[8,23682411960,5735887976,2979930112,3944388720,3432481424,65575876552,473176912,240000000800,5286952040,48648794396,87700630728,11828990414,1398465392,43899743860,2132324072,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r183,lp433ee7bf58r173],[4,11841205980,2867943988,1489965056,6214187348,43489819180,236588456,120000000400,19165421982,5158975216,38563363324,5914495207,699232696,16790896714,3837614880,793042806,7930428060]⟩]
private theorem lp433ee7bf58k10:FQ.allOk 16 lp433ee7bf58c10=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c11:List FQ.C:=[⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r179],[8,23682411960,5735887976,2979930112,3432481424,65575876552,473176912,240000000800,5286952040,48648794396,85728436368,1972194360,11828990414,1398465392,43899743860,4104518432,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r163,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r182,lp433ee7bf58r181,lp433ee7bf58r184],[220,651266328900,157736919340,81948078080,135421295500,1878381883360,13012365080,6600000022000,1105687961170,154769256480,2327343991460,325297236385,38457798280,975089071430,19229189557,281419890105,24388164773]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r185],[4,11841205980,2867943988,1489965056,1716240712,28487083416,236588456,120000000400,5286952040,20023542338,4300854860,38563363324,5914495207,699232696,17649017070,2052259216,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r181,lp433ee7bf58r186],[8,23682411960,5735887976,2979930112,3944388720,3432481424,65575876552,473176912,240000000800,5286952040,48648794396,87700630728,11828990414,1398465392,43899743860,2132324072,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r182,lp433ee7bf58r187,lp433ee7bf58r180],[68,201300501660,48755047796,25329405952,549745668276,542862573040,4022003752,2040000006800,40366929556,636700255292,731864880012,306637317868,100546418519,11886955832,11102612084,356869518700,2379115618]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r187,lp433ee7bf58r183],[4,11841205980,2867943988,1489965056,6214187348,7675229760,23791348180,236588456,120000000400,15327807102,8996590096,38563363324,5914495207,699232696,12953281834,7930428060,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r188,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r189,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r182,lp433ee7bf58r184],[80,236824119600,57358879760,29799301120,42208485280,571480181945,93212810220,4731769120,2400000008000,25390587595,486487943960,895551013440,118289904140,13984653920,438997438600,6376881223,9483974897]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r187,lp433ee7bf58r185],[4,11841205980,2867943988,1489965056,3570711328,2388277720,26434824200,236588456,120000000400,17971283122,6353114076,38563363324,5914495207,699232696,15596757854,5286952040,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r189,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r187,lp433ee7bf58r186],[8,23682411960,5735887976,2979930112,1854470616,511907296,63443552480,473176912,240000000800,2132324072,48648794396,87700630728,11828990414,1398465392,43899743860,5286952040,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r176,lp433ee7bf58r190],[4,11841205980,2867943988,1489965056,45611129348,1716304712,236588456,120000000400,5148405724,1716240712,19175991474,46493791384,5914495207,699232696,2773880456,11895642090,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r180,lp433ee7bf58r173],[4,11841205980,2867943988,1489965056,38585978264,6214187348,37264617928,32787938276,236588456,120000000400,24324397198,70285075564,5914495207,699232696,21949871930,793042806,7930428060]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r174],[4,11841205980,2867943988,1489965056,40302218976,38980858640,16927082156,236588456,120000000400,7930428060,24324397198,1716240712,70285075564,5914495207,699232696,21949871930,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r191,lp433ee7bf58r177],[44,130253265780,31547383868,16389615616,31889571934,4912636348,13389394208,360667321036,2602473016,1320000004400,267568369178,487640421044,65059447277,7691559656,241448591230,2379128418,6344342448]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r178],[4,11841205980,2867943988,1489965056,4104518432,1716240712,26434824200,236588456,120000000400,5286952040,17971283122,6353114076,38563363324,5914495207,699232696,15596757854,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r179],[8,23682411960,5735887976,2979930112,8209036864,3432481424,63443552480,473176912,240000000800,5286952040,46516470324,2132324072,87700630728,11828990414,1398465392,41767419788,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r183,lp433ee7bf58r173],[4,11841205980,2867943988,1489965056,6214187348,7675229760,39652204300,236588456,120000000400,15327807102,8996590096,38563363324,5914495207,699232696,12953281834,793042806,7930428060]⟩]
private theorem lp433ee7bf58k11:FQ.allOk 16 lp433ee7bf58c11=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c12:List FQ.C:=[⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r174],[4,11841205980,2867943988,1489965056,20811789656,236588456,120000000400,7930428060,7397315042,1716240712,16927082156,33867564088,36417511476,5914495207,699232696,5022789774,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r175],[4,11841205980,2867943988,1489965056,5958989048,25507588892,236588456,120000000400,7930428060,17044047814,1716240712,7280349384,38563363324,5914495207,699232696,14669522546,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r178],[4,11841205980,2867943988,1489965056,672037008,28151064912,236588456,120000000400,5286952040,19687523834,1716240712,4636873364,38563363324,5914495207,699232696,17312998566,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r191,lp433ee7bf58r184],[44,130253265780,31547383868,16389615616,31889571934,4912636348,13389394208,360667321036,2602473016,1320000004400,267568369178,487640421044,65059447277,7691559656,241448591230,2379128418,6344342448]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r185],[4,11841205980,2867943988,1489965056,672037008,28151064912,236588456,120000000400,5286952040,19687523834,1716240712,4636873364,38563363324,5914495207,699232696,17312998566,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r186],[8,23682411960,5735887976,2979930112,1300157352,3944388720,65575876552,473176912,240000000800,5286952040,48648794396,3432481424,87700630728,11828990414,1398465392,43899743860,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r192,lp433ee7bf58r175],[20,59206029900,14339719940,7449825280,38376148800,110375537340,1182942280,600000002000,48233343860,59476628390,62145357600,175654409500,29572476035,3496163480,47604002050,429060178,3536153852]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r193,lp433ee7bf58r177],[20,59206029900,14339719940,7449825280,10876418575,1182942280,600000002000,11872626340,84635410780,8581203560,163939691380,50381399540,182087557380,29572476035,3496163480,1189564209,2775649821]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r125,lp433ee7bf58r126,lp433ee7bf58r139,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r179],[8,23682411960,5735887976,2979930112,66876033904,135096141824,473176912,240000000800,5286952040,4749050536,33854164312,3432481424,65575876552,87700630728,11828990414,1398465392,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r171,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r174],[4,11841205980,2867943988,1489965056,19095548944,1716240712,16927082156,236588456,120000000400,7930428060,24324397198,50794646244,19490429320,5914495207,699232696,21949871930,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r175],[4,11841205980,2867943988,1489965056,9391470472,1716240712,23791348180,236588456,120000000400,7930428060,15327807102,8996590096,38563363324,5914495207,699232696,12953281834,793042806]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r193,lp433ee7bf58r177],[20,59206029900,14339719940,7449825280,20443081015,36295732000,8581203560,163939691380,1182942280,600000002000,121621985990,232468956920,29572476035,3496163480,109749359650,1189564209,2775649821]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r179],[8,23682411960,5735887976,2979930112,3944388720,1300157352,65575876552,473176912,240000000800,5286952040,48648794396,2132324072,87700630728,11828990414,1398465392,43899743860,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r138,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r193,lp433ee7bf58r184],[20,59206029900,14339719940,7449825280,20443081015,36295732000,8581203560,163939691380,1182942280,600000002000,121621985990,232468956920,29572476035,3496163480,109749359650,1189564209,2775649821]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r128,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r185],[4,11841205980,2867943988,1489965056,4104518432,1716240712,26434824200,236588456,120000000400,5286952040,17971283122,6353114076,38563363324,5914495207,699232696,15596757854,132173801]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r31,lp433ee7bf58r167,lp433ee7bf58r161,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r169,lp433ee7bf58r138,lp433ee7bf58r139,lp433ee7bf58r129,lp433ee7bf58r164,lp433ee7bf58r165,lp433ee7bf58r142,lp433ee7bf58r186],[8,23682411960,5735887976,2979930112,3944388720,1300157352,65575876552,473176912,240000000800,5286952040,48648794396,2132324072,87700630728,11828990414,1398465392,43899743860,132173801]⟩]
private theorem lp433ee7bf58k12:FQ.allOk 16 lp433ee7bf58c12=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c13:List FQ.C:=[⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r155,lp433ee7bf58r147,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r166,lp433ee7bf58r156,lp433ee7bf58r194,lp433ee7bf58r145,lp433ee7bf58r195],[2,5920602990,1433971994,744982528,23246863692,18174906988,118294228,60000000200,58933821962,818666897,349616348,43722338540,793042806,42539852824,3965214030,8463541078,1984908590]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r137,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r158,lp433ee7bf58r140,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r166,lp433ee7bf58r194,lp433ee7bf58r152,lp433ee7bf58r196,lp433ee7bf58r143],[4,11841205980,2867943988,1489965056,63420809540,19422731820,236588456,120000000400,40727572636,134794726080,699232696,87444677080,1586085612,7930428060,117867643924,3969817180,5869104333]⟩,⟨[lp433ee7bf58r121,lp433ee7bf58r122,lp433ee7bf58r135,lp433ee7bf58r136,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r123,lp433ee7bf58r158,lp433ee7bf58r140,lp433ee7bf58r141,lp433ee7bf58r82,lp433ee7bf58r166,lp433ee7bf58r194,lp433ee7bf58r145,lp433ee7bf58r152,lp433ee7bf58r196,lp433ee7bf58r146],[1,2960301495,716985997,372491264,20710885340,59147114,30000000100,10181893159,17843479135,174808174,21861169270,396521403,1982607015,15855202385,29466910981,992454295,2496524513]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r200,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r147,lp433ee7bf58r204,lp433ee7bf58r142,lp433ee7bf58r205],[12,8603831964,4469895168,143445980768,23412272572,22702507204,360000001200,4758256836,60184363982,25577655224,35523617940,262065514832,145946347200,59769535597,2097698088,53060788178,168648890392]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r158,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r147,lp433ee7bf58r204,lp433ee7bf58r206,lp433ee7bf58r82,lp433ee7bf58r205],[12,8603831964,4469895168,143445980768,23412272572,22702507204,360000001200,4758256836,145946383188,35523617940,262065514832,2500366432,59769535597,2097698088,7123575804,169023635992,168648890392]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r158,lp433ee7bf58r138,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r207,lp433ee7bf58r208,lp433ee7bf58r209,lp433ee7bf58r210],[12,8603831964,4469895168,337672526384,23412272572,22702507204,360000001200,4758256836,131699231580,7123575804,35523617940,67838969216,171524002424,143071235168,25577655224,1480230631,2097698088]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r211,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r212,lp433ee7bf58r213,lp433ee7bf58r214,lp433ee7bf58r215,lp433ee7bf58r216,lp433ee7bf58r217,lp433ee7bf58r218],[30,88809044850,364865868000,232938330915,4956848793,48616983844,46842570424,900000003000,11895642090,17808939510,182432978985,-14802306310,234232398202,276889709730,21509579910,11174737920,5244245220]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r198,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r203,lp433ee7bf58r215,lp433ee7bf58r219,lp433ee7bf58r134,lp433ee7bf58r220,lp433ee7bf58r221,lp433ee7bf58r150],[12,35523617940,8603831964,143071235168,337672526384,23412272572,22702507204,360000001200,4758256836,7123575804,171524002424,110755883892,-1480230631,4469895168,2097698088,168648890392,145946383188]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r198,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r200,lp433ee7bf58r215,lp433ee7bf58r219,lp433ee7bf58r134,lp433ee7bf58r220,lp433ee7bf58r156,lp433ee7bf58r206,lp433ee7bf58r222],[12,35523617940,8603831964,145946347200,166148523960,23412272572,22702507204,360000001200,4758256836,171524002424,110755883892,-1480230631,4469895168,2097698088,25577619236,7123575804,168648890392]⟩]
private theorem lp433ee7bf58k13:FQ.allOk 16 lp433ee7bf58c13=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c14:List FQ.C:=[⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r204,lp433ee7bf58r142,lp433ee7bf58r224,lp433ee7bf58r225],[10,7169859970,3724912640,44165046244,108113150528,49109819198,35880166876,35288695736,300000001000,3965214030,60810992995,29603014950,152908170096,77456909756,1748081740,54874679825,58691043330,49109819198]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r147,lp433ee7bf58r204,lp433ee7bf58r142,lp433ee7bf58r225],[20,14339719940,7449825280,182235761816,169273466392,168648890392,95236751084,94053808804,600000002000,7930428060,121621985990,59206029900,211910670864,61008150184,29345521665,3496163480,109749359650,168648890392]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r226,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r204,lp433ee7bf58r206,lp433ee7bf58r82,lp433ee7bf58r224,lp433ee7bf58r225],[15,10754789955,5587368960,182432934000,45984361158,12853735802,53820250314,52933043604,450000001500,5947821045,60810992995,44404522425,229362255144,2622122610,8904469755,55374371639,88036564995,73664728797]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r226,lp433ee7bf58r201,lp433ee7bf58r202,lp433ee7bf58r147,lp433ee7bf58r204,lp433ee7bf58r206,lp433ee7bf58r225],[60,43019159820,22349475840,729731736000,324795948624,60219521428,262702699196,285710253252,282161426412,1800000006000,23791284180,243243971980,177618089700,635732012592,88036564995,10488490440,35617879020,505946671176]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r200,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r213,lp433ee7bf58r133,lp433ee7bf58r227,lp433ee7bf58r228,lp433ee7bf58r229,lp433ee7bf58r230],[3,8880904485,26530394089,9331101103,5853068143,5675626801,90000000300,1189564209,1780893951,32924807895,56635474223,9956192711,-1480230631,2150957991,1117473792,21081111299,524424522,21081111299]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r200,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r213,lp433ee7bf58r231,lp433ee7bf58r232,lp433ee7bf58r134,lp433ee7bf58r233,lp433ee7bf58r230],[3,8880904485,26530394089,9331101103,5853068143,5675626801,90000000300,1189564209,1780893951,32924807895,56635474223,9956192711,-1480230631,21081111299,2150957991,1117473792,524424522,21081111299]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r200,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r213,lp433ee7bf58r234,lp433ee7bf58r232,lp433ee7bf58r235,lp433ee7bf58r236,lp433ee7bf58r230],[3,8880904485,26530394089,9331101103,5853068143,5675626801,90000000300,1189564209,1780893951,32924807895,56635474223,9956192711,-1480230631,21081111299,2150957991,1117473792,524424522,21081111299]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r200,lp433ee7bf58r201,lp433ee7bf58r203,lp433ee7bf58r213,lp433ee7bf58r237,lp433ee7bf58r238,lp433ee7bf58r239,lp433ee7bf58r240,lp433ee7bf58r230,lp433ee7bf58r241],[3,26530394089,9331101103,5853068143,5675626801,90000000300,1189564209,1780893951,32924807895,8880904485,9956192711,-1480230631,2150957991,1117473792,4754151084,524424522,21081111299,15190556906]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r211,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r212,lp433ee7bf58r213,lp433ee7bf58r214,lp433ee7bf58r238,lp433ee7bf58r239,lp433ee7bf58r240,lp433ee7bf58r242,lp433ee7bf58r243,lp433ee7bf58r244],[30,364865868000,232938330915,4956848793,48616983844,46842570424,900000003000,11895642090,17808939510,182432978985,-14802306310,234232398202,11174737920,47541510840,5244245220,21509579910,37395964020,-88809044850]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r211,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r212,lp433ee7bf58r213,lp433ee7bf58r214,lp433ee7bf58r238,lp433ee7bf58r240,lp433ee7bf58r242,lp433ee7bf58r243,lp433ee7bf58r245,lp433ee7bf58r246],[30,364865868000,232938330915,4956848793,48616983844,46842570424,900000003000,11895642090,17808939510,182432978985,-14802306310,234232398202,11174737920,5244245220,21509579910,37395964020,-17938495890,29603014950]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r212,lp433ee7bf58r201,lp433ee7bf58r203,lp433ee7bf58r213,lp433ee7bf58r214,lp433ee7bf58r238,lp433ee7bf58r240,lp433ee7bf58r230,lp433ee7bf58r242,lp433ee7bf58r247],[6,52970099970,51632354205,11706136286,11351253602,180000000600,2379128418,3561787902,36486595797,8253506802,20003073630,-2960461262,32879463791,2234947584,1048849044,7479192804,4301915982,9508302168]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r203,lp433ee7bf58r248,lp433ee7bf58r249,lp433ee7bf58r250,lp433ee7bf58r133,lp433ee7bf58r251],[12,35523617940,4469895168,439197634052,87691462660,127443896292,126734130924,360000001200,4758256836,7123575804,48648794396,161924630220,145946347200,175754614104,-136340257056,50535581229,8603831964,2097698088]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r249,lp433ee7bf58r252,lp433ee7bf58r253],[60,177618089700,43019159820,22349475840,729731736000,324795948624,60219521428,262702699196,285710253252,282161426412,1800000006000,23791284180,35617879020,243243971980,458113922892,-505946671176,76923292041,10488490440]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r249,lp433ee7bf58r254,lp433ee7bf58r133,lp433ee7bf58r227,lp433ee7bf58r233],[60,177618089700,729731736000,324795948624,60219521428,262702699196,285710253252,282161426412,1800000006000,23791284180,35617879020,243243971980,458113922892,-505946671176,76923292041,43019159820,22349475840,10488490440]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r198,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r138,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r255,lp433ee7bf58r249,lp433ee7bf58r219,lp433ee7bf58r134,lp433ee7bf58r220,lp433ee7bf58r256,lp433ee7bf58r257],[12,35523617940,8603831964,10241514628,5580243564,112717030840,360000001200,4758256836,7123575804,43899743860,89050869300,56003632736,-99903376596,15170332135,4469895168,2097698088,201949979936,204093242668]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r262,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r264,lp433ee7bf58r265],[28,82888441860,10429755392,1656119192,840000002800,1068324607676,3481888029628,2948908024300,-583768543077,20075607916,4894628872,55382841320,1685780291076,1472493438648,612112739560,196532524380,204909688404,44280242036]⟩]
private theorem lp433ee7bf58k14:FQ.allOk 17 lp433ee7bf58c14=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c15:List FQ.C:=[⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r262,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r266],[4,11841205980,1489965056,51227422101,236588456,120000000400,18450743213,58320386224,79756427560,-10213474581,2867943988,699232696,593631317,70067682198,112780163424,87444677080,42712481226,992454295]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r262,lp433ee7bf58r267,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r268],[1,2960301495,372491264,59147114,30000000100,12851454825,40536971490,38897780671,-7802019510,716985997,174808174,396521403,26996257440,992454295,35193242009,21861169270,10181893159,11070060509]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r262,lp433ee7bf58r267,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r269],[2,5920602990,744982528,77108728950,3965214030,118294228,60000000200,18459313982,4664446725,1433971994,349616348,793042806,28289605230,1984908590,36753146308,43722338540,20363786318,58933821962]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r203,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r263,lp433ee7bf58r150,lp433ee7bf58r270,lp433ee7bf58r271],[12,35523617940,4469895168,17340816004,709765368,360000001200,279674847244,109937215864,353602931772,378212883980,-60414052593,8603831964,2097698088,4758256836,98363814828,98363814828,412515573352,11909451540]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r270,lp433ee7bf58r273],[4,11841205980,1489965056,236588456,120000000400,992454295,52609393280,3960610880,44839849724,4368923550,2867943988,699232696,593631317,40727572636,34835283800,42712481226,128422961875,66269226884]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r262,lp433ee7bf58r274,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r1],[12,35523617940,4469895168,709765368,360000001200,4758256836,40149448936,125206603644,200571295436,-22347997905,8603831964,2097698088,190854052972,7123575804,327283922488,262334031240,131699231580,33698263152]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r203,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r274,lp433ee7bf58r263,lp433ee7bf58r82,lp433ee7bf58r150,lp433ee7bf58r275,lp433ee7bf58r270],[12,35523617940,4469895168,709765368,360000001200,168648854404,22702507204,68107521612,156160898300,-12831484233,8603831964,2097698088,7123575804,145946383188,93685176836,131699231580,4758256836,334797378364]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r203,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r276,lp433ee7bf58r150,lp433ee7bf58r268],[32,94729647840,11919720448,723740448732,1892707648,960000003200,7939634360,1423297865372,676602138044,2061491301172,1711923073880,-472500215133,22943551904,5593861568,4749050536,325820581088,341699849808,1499652599060]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r276,lp433ee7bf58r150,lp433ee7bf58r277,lp433ee7bf58r269],[512,1515674365440,190715527168,77610832964,30283322368,15360000051200,803636287804,11270529499204,1183560330684,7092705040760,1066673817933,367096830464,89501785088,75984808576,3859925021320,5467197596928,676602138044,15925084559636]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r278,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r276,lp433ee7bf58r150,lp433ee7bf58r279,lp433ee7bf58r268],[32,94729647840,11919720448,2465986808460,1892707648,960000003200,3165544225100,23745252680,803636287804,3557384680288,-975548697125,22943551904,5593861568,4749050536,1145336137612,341699849808,7939634360,3575363601908]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r276,lp433ee7bf58r150,lp433ee7bf58r269,lp433ee7bf58r280],[4,11841205980,1489965056,1922471656,241662134980,236588456,120000000400,87444677080,7930428060,52779484084,7346286435,2867943988,699232696,1586085612,32787938276,32787938276,109937215864,3969817180]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r276,lp433ee7bf58r150,lp433ee7bf58r269,lp433ee7bf58r281],[4,11841205980,1489965056,8266814104,116361371632,236588456,120000000400,1586085612,87444677080,1586085612,40090799188,2588029599,2867943988,699232696,45476623172,48648794396,40149448936,2374525268]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r158,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r278,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r268,lp433ee7bf58r282],[48,142094471760,17879580672,609360289400,2839061472,1440000004800,11909451540,512549774712,1658696414360,47527330560,513691847500,2592845586688,-589687726775,34415327856,8390792352,7123575804,1773228514892,1002422719132]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r200,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r156,lp433ee7bf58r269,lp433ee7bf58r282,lp433ee7bf58r283],[4,11841205980,1489965056,75813568595,236588456,120000000400,992454295,87444677080,3960610880,44839849724,4368923550,2867943988,699232696,593631317,44732195854,66269226884,93336965916,52609393280]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r200,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r156,lp433ee7bf58r269,lp433ee7bf58r284],[4,11841205980,1489965056,93336965916,75813568595,236588456,120000000400,992454295,87444677080,3960610880,44839849724,4368923550,2867943988,699232696,593631317,44732195854,66269226884,40727572636]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r285,lp433ee7bf58r286,lp433ee7bf58r287,lp433ee7bf58r262,lp433ee7bf58r263,lp433ee7bf58r82],[4,11841205980,1489965056,236588456,120000000400,24324397198,31177323752,99273275468,-12207589471,2867943988,699232696,21949871930,858120356,22388775336,793042806,92568212716,148603046684,65055901744]⟩]
private theorem lp433ee7bf58k15:FQ.allOk 17 lp433ee7bf58c15=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c16:List FQ.C:=[⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r287,lp433ee7bf58r276,lp433ee7bf58r82,lp433ee7bf58r288],[4,11841205980,1489965056,174424303444,44777550672,236588456,120000000400,24324397198,54424219444,145767066852,-12207589471,2867943988,699232696,21949871930,793042806,125775521044,87444677080,46493791384]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r285,lp433ee7bf58r276,lp433ee7bf58r82,lp433ee7bf58r289,lp433ee7bf58r290],[4,11841205980,1489965056,236588456,120000000400,24324397198,40722439596,82070175102,201058978168,-32564730011,2867943988,699232696,21949871930,53782606502,45856263698,46722237484,2828756860,4071428108]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r285,lp433ee7bf58r82,lp433ee7bf58r291,lp433ee7bf58r292],[12,35523617940,4469895168,51892538396,234256045572,709765368,360000001200,72973191594,-25946287192,58863309508,-12831484233,8603831964,2097698088,65849615790,94053808804,262334031240,120000095996,4758256836]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r285,lp433ee7bf58r276,lp433ee7bf58r82,lp433ee7bf58r293,lp433ee7bf58r294],[12,35523617940,4469895168,297206093368,709765368,360000001200,72973191594,93531971256,297819826404,-36622768413,8603831964,2097698088,65849615790,151177407752,168104501904,343770751916,33854152316,2379128418]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r125,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r287,lp433ee7bf58r276,lp433ee7bf58r59,lp433ee7bf58r295,lp433ee7bf58r150],[4,11841205980,1489965056,219201854116,236588456,120000000400,2374525268,174424303444,54424219444,145767066852,-12207589471,2867943988,699232696,793042806,125775521044,-86979626364,46493791384,48648794396]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r14,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r202,lp433ee7bf58r249,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r293,lp433ee7bf58r296,lp433ee7bf58r82,lp433ee7bf58r269],[8,23682411960,2979930112,186852666144,8463547076,473176912,240000000800,48648794396,8665690784,-41251473356,25271994719,5735887976,1398465392,43899743860,16927070160,1586085612,223538136560,198748694644]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r138,lp433ee7bf58r203,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r142,lp433ee7bf58r297,lp433ee7bf58r298],[12,35523617940,4469895168,217946902652,129872593992,709765368,360000001200,72973191594,392206625232,175513092416,451966746600,312637007428,-60414052593,8603831964,2097698088,65849615790,98363814828,4758256836]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r125,lp433ee7bf58r272,lp433ee7bf58r226,lp433ee7bf58r203,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r299,lp433ee7bf58r215,lp433ee7bf58r300,lp433ee7bf58r301],[84,248665325580,60226823748,31289266176,781754166536,25190943600,4968357576,2520000008400,49865030628,33307797852,340541560772,601620346436,328442284720,652902147640,223544077868,767326343644,156435985335,14683886616]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r125,lp433ee7bf58r272,lp433ee7bf58r226,lp433ee7bf58r203,lp433ee7bf58r258,lp433ee7bf58r249,lp433ee7bf58r299,lp433ee7bf58r215,lp433ee7bf58r210,lp433ee7bf58r302],[84,248665325580,60226823748,31289266176,781754166536,25190943600,4968357576,2520000008400,49865030628,33307797852,340541560772,601620346436,328442284720,652902147640,223544077868,767326343644,14683886616,156435985335]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r255,lp433ee7bf58r249,lp433ee7bf58r299,lp433ee7bf58r303,lp433ee7bf58r244,lp433ee7bf58r304],[6,4301915982,2234947584,78730565642,47235080698,47047707898,18943758959,7074092191,180000000600,2379128418,3561787902,24324397198,5757392042,-30081789240,25641097347,-22547445504,-17761808970,1048849044]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r255,lp433ee7bf58r249,lp433ee7bf58r299,lp433ee7bf58r245,lp433ee7bf58r246,lp433ee7bf58r304],[6,4301915982,2234947584,78730565642,47235080698,47047707898,18943758959,7074092191,180000000600,2379128418,3561787902,24324397198,5757392042,-30081789240,25641097347,-16626842514,5920602990,1048849044]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r198,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r258,lp433ee7bf58r255,lp433ee7bf58r249,lp433ee7bf58r299,lp433ee7bf58r305,lp433ee7bf58r247,lp433ee7bf58r304],[24,17207663928,8939790336,361969970466,141892614894,99298889785,4772514815,720000002400,9516513672,14247151608,97297588792,23523853949,46553422117,-73279449062,55516681490,19142546136,71047235880,4195396176]⟩]
private theorem lp433ee7bf58k16:FQ.allOk 17 lp433ee7bf58c16=true:=by decide +kernel
@[reducible] private noncomputable def lp433ee7bf58c17:List FQ.C:=[⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r213,lp433ee7bf58r133,lp433ee7bf58r227,lp433ee7bf58r306,lp433ee7bf58r229,lp433ee7bf58r307],[30,88809044850,364865868000,162397974312,30109760714,131351349598,142855126626,141080713206,900000003000,11895642090,17808939510,121621985990,229056961446,153846584082,21509579910,11174737920,63243333897,5244245220,63243333897]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r213,lp433ee7bf58r308,lp433ee7bf58r232,lp433ee7bf58r134,lp433ee7bf58r233,lp433ee7bf58r307],[30,88809044850,364865868000,162397974312,30109760714,131351349598,142855126626,141080713206,900000003000,11895642090,17808939510,121621985990,229056961446,153846584082,63243333897,21509579910,11174737920,5244245220,63243333897]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r202,lp433ee7bf58r213,lp433ee7bf58r309,lp433ee7bf58r232,lp433ee7bf58r235,lp433ee7bf58r236,lp433ee7bf58r307],[30,88809044850,364865868000,162397974312,30109760714,131351349598,142855126626,141080713206,900000003000,11895642090,17808939510,121621985990,229056961446,153846584082,63243333897,21509579910,11174737920,5244245220,63243333897]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r14,lp433ee7bf58r31,lp433ee7bf58r223,lp433ee7bf58r211,lp433ee7bf58r36,lp433ee7bf58r144,lp433ee7bf58r132,lp433ee7bf58r124,lp433ee7bf58r125,lp433ee7bf58r226,lp433ee7bf58r201,lp433ee7bf58r203,lp433ee7bf58r310,lp433ee7bf58r311,lp433ee7bf58r312,lp433ee7bf58r239,lp433ee7bf58r313,lp433ee7bf58r307],[6,108923000436,28098390130,22800037946,5783719956,1618927005,1264044321,180000000600,2379128418,3561787902,24324397198,17761808970,72973173600,14227914417,4301915982,2234947584,56632737312,1048849044,11781108786]⟩,⟨[lp433ee7bf58r197,lp433ee7bf58r122,lp433ee7bf58r199,lp433ee7bf58r160,lp433ee7bf58r14,lp433ee7bf58r36,lp433ee7bf58r132,lp433ee7bf58r272,lp433ee7bf58r314,lp433ee7bf58r203,lp433ee7bf58r249,lp433ee7bf58r215,lp433ee7bf58r259,lp433ee7bf58r133,lp433ee7bf58r260,lp433ee7bf58r261,lp433ee7bf58r276,lp433ee7bf58r150,lp433ee7bf58r315],[4,11841205980,1489965056,138430742604,163258245675,236588456,120000000400,992454295,66269226884,87444677080,70229837764,177378303492,-12198383171,2867943988,699232696,593631317,173266026404,42712481226,66269226884]⟩]
private theorem lp433ee7bf58k17:FQ.allOk 18 lp433ee7bf58c17=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x398:Rules53 .f 1024 ⟨19521337131,19580484245,-21861169270,4277161411,13560663989,-17837809400,-1398465390,0,2960301495,30000005000,396521403,593631317,-9229656991,30000000100,716985997,372491264,174808174⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp433ee7bf58k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp433ee7bf58k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ue ezr erz t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz av ezr erz t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut ezr erz hz.hw t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.b0 h.cz ut av erz t0 y0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz re ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz t0 y0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz ut ez ezr erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp433ee7bf58k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp433ee7bf58k4 0 h.q.hv.1 ez kwz tf d1x0)
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut ez kz kwz y0 d0x0 d2x0
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 tf y0 d3x0 d4x0 d4x3 d4x5 ve
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut ez y0 d0x0 d1x0 d2x0 d3x0 d3x1
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp433ee7bf58k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp433ee7bf58k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp433ee7bf58k1 0 d0x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ez kwz y0 d0x1 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x1 d2x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp433ee7bf58k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (15) with d4x0|d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases step53 T (10) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz uk tf y0 d0x1 d1x1 d2x0 d2x2 d3x0 d6x0
         ·rcases splitGap53 h.modT (by decide) (2) with d7x0|d7x0
          ·exact False.elim (FQ.f2 lp433ee7bf58k1 1 um d6x0 d7x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk y0 d0x1 d2x0 d3x0 d5x0 d7x0
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz um kwz y0 d0x1 d1x1 d2x2 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
         ·exact False.elim (FQ.f2 lp433ee7bf58k1 2 d2x0 d4x0 d6x0)
       ·rcases splitGap53 h.modT (by decide) (3) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp433ee7bf58k1 3 um d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk kwz y0 d0x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp433ee7bf58k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 3 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 3 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp433ee7bf58k0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 4 ζ h.q.hL h.q.hX h.q.he.1 h.b0 h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 4 ζ h.q.hL h.q.hX h.q.he.1 h.b0 h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 5 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp433ee7bf58k17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp433ee7bf58k17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp433ee7bf58k17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp433ee7bf58k17 3 ζ h.q.hi h.q.hv.1 h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 8 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 9 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 10 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp433ee7bf58k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp433ee7bf58k6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases step53 r (716) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp433ee7bf58k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases step53 r (718) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp433ee7bf58k7 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d0x0 d1x2 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp433ee7bf58k13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax1 wax2 d1x0 d1x1 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp433ee7bf58k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·rcases splitGap53 h.modT (by decide) (343) with d3x0|d3x0
       ·rcases step53 r (682) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lp433ee7bf58k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases splitGap53 h.modT (by decide) (342) with d7x0|d7x0
           ·rcases step53 p (1346) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k14 15 ζ h.q.hc h.q.hX h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 0 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d4x0 d5x0 d6x0 d8x0
           ·rcases step53 k (853) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 1 ζ h.q.hc h.q.hX h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 2 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0
          ·exact False.elim (FQ.f6 lp433ee7bf58k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (FQ.f1 lp433ee7bf58k0 0 d0x0 d5x4)
       ·rcases step53 r (682) with d4x0|d4x0
        ·exact False.elim (FQ.f6 lp433ee7bf58k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
          ·rcases step53 p (1310) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact False.elim (FQ.f8 lp433ee7bf58k6 4 h.pay.floor high.eq high.w5 g0x0 wax0 d2x0 d4x0 d7x0 d8x0)
            ·rcases step53 T (1379) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 3 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d4x0 d6x0 d8x0 d9x0
             ·rcases step53 k (852) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lp433ee7bf58k6 5 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 4 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d4x0 d5x0 d6x0 d8x0 d10x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 5 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 6 ζ h.q.hc h.q.hX h.b0 h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f6 lp433ee7bf58k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d2x0 d6x2)
         ·exact False.elim (FQ.f2 lp433ee7bf58k1 4 un d3x0 d5x4)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 p (1328) with d4x0|d4x0
        ·rcases step53 T (1364) with d5x0|d5x0
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact False.elim (FQ.f11 lp433ee7bf58k8 0 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d4x0 d5x0 d6x0)
          ·linarith only[h.q.hc,h.q.hX,h.b0,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 7 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 8 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (853) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 9 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp433ee7bf58k17 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d6x0
          ·rcases step53 T (1371) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d5x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d5x0 d7x0
       ·rcases step53 k (853) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp433ee7bf58k7 1 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d2x0 d4x0 d5x0)
         ·rcases step53 r (684) with d6x0|d6x0
          ·exact False.elim (FQ.f7 lp433ee7bf58k5 0 h.q.hv.1 ya hg ie lm d2x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d4x0 d6x0
        ·rcases step53 r (684) with d5x0|d5x0
         ·exact False.elim (FQ.f5 lp433ee7bf58k3 0 hg high.eq wax0 d3x2 d4x0 d5x0)
         ·rcases splitGap53 h.q.hp (by decide) (342) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 13 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d6x0
    ·rcases splitGap53 h.q.hp (by decide) (341) with d1x0|d1x0
     ·rcases step53 r (682) with d2x0|d2x0
      ·exact False.elim (FQ.f7 lp433ee7bf58k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k15 15 ζ h.q.hc h.q.hX h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f7 lp433ee7bf58k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact False.elim (FQ.f1 lp433ee7bf58k0 1 d0x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 0 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lp433ee7bf58k1 5 ay d3x1 d4x0)
        ·rcases step53 p (3389) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 1 ζ h.q.hc h.q.hX h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 3 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 4 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp433ee7bf58k6 6 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 5 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp433ee7bf58k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.b0 h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.ha h.b0 h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp433ee7bf58k16 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x398

section ProofsLocalPay72PriceProofF12863x399
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp0ecb5d1718r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp0ecb5d1718r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp0ecb5d1718r2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lp0ecb5d1718r3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lp0ecb5d1718r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp0ecb5d1718r5:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp0ecb5d1718r6:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp0ecb5d1718r7:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp0ecb5d1718r8:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp0ecb5d1718r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp0ecb5d1718r10:FQ.R:=.le (.v 1) (.k 1379)
private noncomputable def lp0ecb5d1718r11:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp0ecb5d1718r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp0ecb5d1718r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp0ecb5d1718r14:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp0ecb5d1718r15:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp0ecb5d1718r16:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp0ecb5d1718r17:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp0ecb5d1718r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.neg (.k 1024))
private noncomputable def lp0ecb5d1718r19:FQ.R:=.le (.v 1) (.add (.v 2) (.v 4))
private noncomputable def lp0ecb5d1718r20:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 127))
private noncomputable def lp0ecb5d1718r21:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 1024))
private noncomputable def lp0ecb5d1718r22:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp0ecb5d1718r23:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp0ecb5d1718r24:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp0ecb5d1718r25:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 128))
private noncomputable def lp0ecb5d1718r26:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp0ecb5d1718r27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp0ecb5d1718r28:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 1024))
private noncomputable def lp0ecb5d1718r29:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 127))
private noncomputable def lp0ecb5d1718r30:FQ.R:=.le (.k 1024) (.v 1)
private noncomputable def lp0ecb5d1718r31:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp0ecb5d1718r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 1024))
private noncomputable def lp0ecb5d1718r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 358))
private noncomputable def lp0ecb5d1718r34:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp0ecb5d1718r35:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp0ecb5d1718r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp0ecb5d1718r37:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def lp0ecb5d1718r38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp0ecb5d1718r39:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 340))
private noncomputable def lp0ecb5d1718r40:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lp0ecb5d1718r41:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp0ecb5d1718r42:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp0ecb5d1718r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp0ecb5d1718r44:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp0ecb5d1718r45:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp0ecb5d1718r46:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp0ecb5d1718r47:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp0ecb5d1718r48:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp0ecb5d1718r49:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp0ecb5d1718r50:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp0ecb5d1718r51:FQ.R:=.le (.k 1024) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp0ecb5d1718r52:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp0ecb5d1718r53:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp0ecb5d1718r54:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp0ecb5d1718r55:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp0ecb5d1718r56:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lp0ecb5d1718r57:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp0ecb5d1718r58:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp0ecb5d1718r59:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lp0ecb5d1718r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lp0ecb5d1718r61:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp0ecb5d1718r62:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp0ecb5d1718r63:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp0ecb5d1718r64:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lp0ecb5d1718r65:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def lp0ecb5d1718r66:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def lp0ecb5d1718r67:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp0ecb5d1718r68:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp0ecb5d1718r69:FQ.R:=.le (.k 1024) (.v 7)
private noncomputable def lp0ecb5d1718r70:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp0ecb5d1718r71:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 1024))
private noncomputable def lp0ecb5d1718r72:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 357))
private noncomputable def lp0ecb5d1718r73:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (16759677834) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (238605217) (.v 3))) (.mul (22511346043) (.sub (.v 4) (.v 5)))) (.mul (-22749935260) (.v 6))) (.mul (-878311790) (.sub (.v 7) (.v 5)))) (.mul (1427256256) (.v 8))) (.mul (1081651813) (.v 9))) (.mul (1615117639) (.v 10))) (.mul (100) (.v 11))) (.mul (1287216050) (.v 12))) (.mul (1564849632) (.v 13))) (.mul (109788943) (.v 14))) (.k 0)
private noncomputable def lp0ecb5d1718r74:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp0ecb5d1718r75:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp0ecb5d1718r76:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp0ecb5d1718r77:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp0ecb5d1718r78:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp0ecb5d1718r79:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp0ecb5d1718r80:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp0ecb5d1718r81:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp0ecb5d1718r82:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp0ecb5d1718r83:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp0ecb5d1718r84:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp0ecb5d1718r85:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp0ecb5d1718r86:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp0ecb5d1718r87:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lp0ecb5d1718r88:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 13)
private noncomputable def lp0ecb5d1718r89:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp0ecb5d1718r90:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp0ecb5d1718r91:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp0ecb5d1718r92:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp0ecb5d1718r93:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp0ecb5d1718r94:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp0ecb5d1718r95:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp0ecb5d1718r96:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.neg (.k 2)))
private noncomputable def lp0ecb5d1718r97:FQ.R:=.le (.mul (2) (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r98:FQ.R:=.le (.mul (1024) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0ecb5d1718r99:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp0ecb5d1718r100:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp0ecb5d1718r101:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp0ecb5d1718r102:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp0ecb5d1718r103:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp0ecb5d1718r104:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp0ecb5d1718r105:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp0ecb5d1718r106:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp0ecb5d1718r107:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp0ecb5d1718r108:FQ.R:=.le (.mul (2) (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r109:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp0ecb5d1718r110:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp0ecb5d1718r111:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp0ecb5d1718r112:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp0ecb5d1718r113:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp0ecb5d1718r114:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp0ecb5d1718r115:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp0ecb5d1718r116:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp0ecb5d1718r117:FQ.R:=.le (.k 1024) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0ecb5d1718r118:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp0ecb5d1718r119:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp0ecb5d1718r120:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp0ecb5d1718r121:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp0ecb5d1718r122:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp0ecb5d1718r123:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 514))
private noncomputable def lp0ecb5d1718r124:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp0ecb5d1718r125:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp0ecb5d1718r126:FQ.R:=.le (.mul (4) (.add (.k 514) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp0ecb5d1718r127:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp0ecb5d1718r128:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp0ecb5d1718r129:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp0ecb5d1718r130:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp0ecb5d1718r131:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp0ecb5d1718r132:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r133:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp0ecb5d1718r134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp0ecb5d1718r135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp0ecb5d1718r136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp0ecb5d1718r137:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp0ecb5d1718r138:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp0ecb5d1718r139:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp0ecb5d1718r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r141:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp0ecb5d1718r142:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp0ecb5d1718r143:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp0ecb5d1718r144:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp0ecb5d1718r145:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp0ecb5d1718r146:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp0ecb5d1718r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r150:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp0ecb5d1718r151:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp0ecb5d1718r152:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp0ecb5d1718r153:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (16759677834) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (238605217) (.v 3))) (.mul (22511346043) (.sub (.v 4) (.v 5)))) (.mul (-22749935260) (.v 6))) (.mul (-878311790) (.sub (.v 7) (.v 5)))) (.mul (1427256256) (.v 8))) (.mul (5000) (.v 6))) (.mul (1081651813) (.v 9))) (.mul (1615117639) (.v 10))) (.mul (-13137075376) (.v 11))) (.mul (100) (.v 12))) (.mul (1287216050) (.v 13))) (.mul (1564849632) (.v 14))) (.mul (109788943) (.v 15))) (.k 0)
private noncomputable def lp0ecb5d1718r154:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lp0ecb5d1718r155:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lp0ecb5d1718r156:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp0ecb5d1718r157:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lp0ecb5d1718r158:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp0ecb5d1718r159:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp0ecb5d1718r160:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lp0ecb5d1718r161:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp0ecb5d1718r162:FQ.R:=.le (.mul (-15) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r163:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp0ecb5d1718r164:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lp0ecb5d1718r165:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lp0ecb5d1718r166:FQ.R:=.le (.mul (3) (.k 1024)) (.v 14)
private noncomputable def lp0ecb5d1718r167:FQ.R:=.le (.mul (30) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r168:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp0ecb5d1718r169:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r170:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lp0ecb5d1718r171:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r172:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r173:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp0ecb5d1718r174:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp0ecb5d1718r175:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lp0ecb5d1718r176:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 15)
private noncomputable def lp0ecb5d1718r177:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp0ecb5d1718r178:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp0ecb5d1718r179:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp0ecb5d1718r180:FQ.R:=.le (.neg (.k 1024)) (.v 14)
private noncomputable def lp0ecb5d1718r181:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def lp0ecb5d1718r182:FQ.R:=.le (.mul (-10) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r183:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp0ecb5d1718r184:FQ.R:=.le (.v 16) (.mul (2) (.k 1024))
private noncomputable def lp0ecb5d1718r185:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lp0ecb5d1718r186:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r187:FQ.R:=.le (.v 16) (.mul (3) (.k 1024))
private noncomputable def lp0ecb5d1718r188:FQ.R:=.le (.k 1024) (.v 14)
private noncomputable def lp0ecb5d1718r189:FQ.R:=.le (.mul (6) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r190:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp0ecb5d1718r191:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp0ecb5d1718r192:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def lp0ecb5d1718r193:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp0ecb5d1718r194:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lp0ecb5d1718r195:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp0ecb5d1718r196:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp0ecb5d1718r197:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp0ecb5d1718r198:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp0ecb5d1718r199:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp0ecb5d1718r200:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp0ecb5d1718r201:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lp0ecb5d1718r202:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp0ecb5d1718r203:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lp0ecb5d1718r204:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lp0ecb5d1718r205:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp0ecb5d1718r206:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp0ecb5d1718r207:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp0ecb5d1718r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lp0ecb5d1718r209:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r210:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lp0ecb5d1718r211:FQ.R:=.le (.mul (-13) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r212:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lp0ecb5d1718r213:FQ.R:=.le (.mul (2) (.add (.k 357) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r214:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp0ecb5d1718r215:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp0ecb5d1718r216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp0ecb5d1718r217:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r218:FQ.R:=.le (.mul (2) (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r219:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp0ecb5d1718r220:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp0ecb5d1718r221:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp0ecb5d1718r222:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 344))
private noncomputable def lp0ecb5d1718r223:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp0ecb5d1718r224:FQ.R:=.le (.add (.k 1379) (.k 1)) (.v 10)
private noncomputable def lp0ecb5d1718r225:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lp0ecb5d1718r226:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp0ecb5d1718r227:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp0ecb5d1718r228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp0ecb5d1718r229:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r230:FQ.R:=.le (.v 9) (.k 3358)
private noncomputable def lp0ecb5d1718r231:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp0ecb5d1718r232:FQ.R:=.le (.add (.k 3358) (.k 1)) (.v 9)
private noncomputable def lp0ecb5d1718r233:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp0ecb5d1718r234:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp0ecb5d1718r235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r236:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp0ecb5d1718r237:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp0ecb5d1718r238:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp0ecb5d1718r239:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r240:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp0ecb5d1718r241:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp0ecb5d1718r242:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp0ecb5d1718r243:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0ecb5d1718r244:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r245:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp0ecb5d1718r246:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0ecb5d1718r247:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lp0ecb5d1718r248:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def lp0ecb5d1718r249:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 1024))
private noncomputable def lp0ecb5d1718r250:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 1024))
private noncomputable def lp0ecb5d1718r251:FQ.R:=.le (.mul (11) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp0ecb5d1718r252:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def lp0ecb5d1718r253:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp0ecb5d1718r254:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def lp0ecb5d1718r255:FQ.R:=.le (.v 17) (.mul (3) (.k 1024))
private noncomputable def lp0ecb5d1718r256:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def lp0ecb5d1718r257:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 1024))) (.v 14)
private noncomputable def lp0ecb5d1718r258:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (5) (.v 17))) (.v 15)
private noncomputable def lp0ecb5d1718r259:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp0ecb5d1718r260:FQ.R:=.le (.k 3) (.v 17)
@[reducible] private noncomputable def lp0ecb5d1718c0:List FQ.C:=[⟨[lp0ecb5d1718r0,lp0ecb5d1718r1],[1,1]⟩,⟨[lp0ecb5d1718r1,lp0ecb5d1718r0],[1,1]⟩,⟨[lp0ecb5d1718r2,lp0ecb5d1718r3],[1,1]⟩]
private theorem lp0ecb5d1718k0:FQ.allOk 1 lp0ecb5d1718c0=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c1:List FQ.C:=[⟨[lp0ecb5d1718r4,lp0ecb5d1718r5,lp0ecb5d1718r6],[2,1,1]⟩,⟨[lp0ecb5d1718r4,lp0ecb5d1718r7,lp0ecb5d1718r8],[1,1,1]⟩,⟨[lp0ecb5d1718r9,lp0ecb5d1718r10,lp0ecb5d1718r11],[2,1,1]⟩]
private theorem lp0ecb5d1718k1:FQ.allOk 2 lp0ecb5d1718c1=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c2:List FQ.C:=[⟨[lp0ecb5d1718r12,lp0ecb5d1718r13],[1,1]⟩,⟨[lp0ecb5d1718r4,lp0ecb5d1718r14,lp0ecb5d1718r15,lp0ecb5d1718r16],[3,1,1,2]⟩]
private theorem lp0ecb5d1718k2:FQ.allOk 3 lp0ecb5d1718c2=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c3:List FQ.C:=[⟨[lp0ecb5d1718r4,lp0ecb5d1718r17,lp0ecb5d1718r18,lp0ecb5d1718r19,lp0ecb5d1718r20],[4,4,1,4,4]⟩,⟨[lp0ecb5d1718r21,lp0ecb5d1718r22,lp0ecb5d1718r23,lp0ecb5d1718r24,lp0ecb5d1718r25],[1,4,-4,4,4]⟩]
private theorem lp0ecb5d1718k3:FQ.allOk 5 lp0ecb5d1718c3=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c4:List FQ.C:=[⟨[lp0ecb5d1718r9,lp0ecb5d1718r26,lp0ecb5d1718r27,lp0ecb5d1718r28,lp0ecb5d1718r29],[4,4,4,1,4]⟩,⟨[lp0ecb5d1718r4,lp0ecb5d1718r30,lp0ecb5d1718r31,lp0ecb5d1718r32,lp0ecb5d1718r33,lp0ecb5d1718r23,lp0ecb5d1718r34],[10,12,-6,1,10,-6,2]⟩,⟨[lp0ecb5d1718r4,lp0ecb5d1718r17,lp0ecb5d1718r35,lp0ecb5d1718r36,lp0ecb5d1718r37,lp0ecb5d1718r38,lp0ecb5d1718r39],[5,3,3,3,4,1,6]⟩,⟨[lp0ecb5d1718r4,lp0ecb5d1718r17,lp0ecb5d1718r35,lp0ecb5d1718r40,lp0ecb5d1718r41,lp0ecb5d1718r42,lp0ecb5d1718r43],[5,3,3,4,1,3,6]⟩,⟨[lp0ecb5d1718r4,lp0ecb5d1718r17,lp0ecb5d1718r44,lp0ecb5d1718r45,lp0ecb5d1718r46,lp0ecb5d1718r47],[2,1,1,1,-3,1]⟩]
private theorem lp0ecb5d1718k4:FQ.allOk 6 lp0ecb5d1718c4=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c5:List FQ.C:=[⟨[lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r35,lp0ecb5d1718r36,lp0ecb5d1718r48,lp0ecb5d1718r49,lp0ecb5d1718r50,lp0ecb5d1718r51,lp0ecb5d1718r52],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp0ecb5d1718r9,lp0ecb5d1718r53,lp0ecb5d1718r54,lp0ecb5d1718r36,lp0ecb5d1718r55,lp0ecb5d1718r56,lp0ecb5d1718r57,lp0ecb5d1718r58,lp0ecb5d1718r59],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp0ecb5d1718r9,lp0ecb5d1718r53,lp0ecb5d1718r54,lp0ecb5d1718r36,lp0ecb5d1718r55,lp0ecb5d1718r56,lp0ecb5d1718r57,lp0ecb5d1718r58,lp0ecb5d1718r60],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp0ecb5d1718r9,lp0ecb5d1718r53,lp0ecb5d1718r61,lp0ecb5d1718r62,lp0ecb5d1718r63,lp0ecb5d1718r64,lp0ecb5d1718r65,lp0ecb5d1718r66],[12,8,4,4,12,8,-3,12]⟩]
private theorem lp0ecb5d1718k5:FQ.allOk 8 lp0ecb5d1718c5=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c6:List FQ.C:=[⟨[lp0ecb5d1718r4,lp0ecb5d1718r17,lp0ecb5d1718r35,lp0ecb5d1718r36,lp0ecb5d1718r67,lp0ecb5d1718r68,lp0ecb5d1718r69,lp0ecb5d1718r70,lp0ecb5d1718r71,lp0ecb5d1718r72],[10,14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp0ecb5d1718k6:FQ.allOk 9 lp0ecb5d1718c6=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c7:List FQ.C:=[⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r79,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r82,lp0ecb5d1718r83,lp0ecb5d1718r84,lp0ecb5d1718r85,lp0ecb5d1718r86],[1,1427256256,7892808067,13240325166,100,1081651813,1615117639,13883065493,7749936760,13883081493,1116917007,16000,-238589217,1287216050,1564849632,109788943]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r82,lp0ecb5d1718r93,lp0ecb5d1718r94,lp0ecb5d1718r95,lp0ecb5d1718r96],[4,5709025024,5148864200,6259398528,65549424660,54450523340,1489222676,400,4326607252,43266068506,25450316380,88021359688,439155772,36805597950,88592780916,17680632551]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r93,lp0ecb5d1718r94,lp0ecb5d1718r97,lp0ecb5d1718r95,lp0ecb5d1718r98],[4,5709025024,5148864200,6259398528,2978381352,62571043308,54450523340,1489222676,400,4326607252,43266068506,439155772,36805597950,88021359688,114043097296,4324707371]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r99,lp0ecb5d1718r93,lp0ecb5d1718r100,lp0ecb5d1718r101,lp0ecb5d1718r102,lp0ecb5d1718r103,lp0ecb5d1718r104],[4,5709025024,5148864200,6259398528,67038711336,52961300664,400,4326607252,6460470556,17680632551,439155772,132032039532,119999988000,45499902520,86532137012,90999741040]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r82,lp0ecb5d1718r93,lp0ecb5d1718r94,lp0ecb5d1718r105,lp0ecb5d1718r95,lp0ecb5d1718r96],[4,5709025024,5148864200,6259398528,67038647336,52961300664,400,4326607252,43266068506,23961093704,90999805040,439155772,36805597950,4467668028,96038894296,17680632551]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r82,lp0ecb5d1718r93,lp0ecb5d1718r94,lp0ecb5d1718r105,lp0ecb5d1718r97,lp0ecb5d1718r95,lp0ecb5d1718r98],[4,5709025024,5148864200,6259398528,67038647336,52961300664,400,4326607252,43266068506,64000,439155772,36805597950,4467668028,90999741040,119999988000,5069302709]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r106,lp0ecb5d1718r93,lp0ecb5d1718r107,lp0ecb5d1718r101,lp0ecb5d1718r103,lp0ecb5d1718r104,lp0ecb5d1718r108],[1,1427256256,1287216050,1564849632,15642760827,13240325166,100,1081651813,1615117639,1116917007,109788943,3952401702,23813761284,21633034253,5069302709,17680632551]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r82,lp0ecb5d1718r93,lp0ecb5d1718r109,lp0ecb5d1718r95,lp0ecb5d1718r103,lp0ecb5d1718r97],[1,1427256256,1287216050,1564849632,5069302709,11318053456,13612630835,372305669,100,1081651813,4324707371,109788943,1615117639,28510774324,21633034253,17680632551]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r110,lp0ecb5d1718r111,lp0ecb5d1718r93,lp0ecb5d1718r95,lp0ecb5d1718r97,lp0ecb5d1718r100,lp0ecb5d1718r112],[1,1427256256,1287216050,1564849632,5069302709,11690359125,13240325166,100,1081651813,13333480266,5069318709,109788943,29999997000,17680632551,3952401702,1615117639]⟩]
private theorem lp0ecb5d1718k7:FQ.allOk 15 lp0ecb5d1718c7=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c8:List FQ.C:=[⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r113,lp0ecb5d1718r114,lp0ecb5d1718r115,lp0ecb5d1718r116,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r119,lp0ecb5d1718r120],[4,5709025024,5148864200,6259398528,84627970018,52961300664,400,2711489613,25606208136,10787077808,12455794254,6554069345,48052385751,17860358885,439155772,1615117639,85860215973]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r115,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r122,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r119,lp0ecb5d1718r123,lp0ecb5d1718r124],[4,5709025024,5148864200,6259398528,194697390340,408398837260,52961300664,400,270635020,32073038168,231991056952,21362401240,39552275789,439155772,4326607252,10845958452,10651756284]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r113,lp0ecb5d1718r115,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r126],[4,5709025024,5148864200,6259398528,29508336,181204972028,123473068528,38910020932,52961300664,400,4326607252,4326607252,30315687072,56386955052,4939417773,439155772,6460470556]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r115,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r122,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r127,lp0ecb5d1718r119],[4,5709025024,5148864200,6259398528,77199507110,302456540185,95096338623,52961300664,400,16151168362,10963727768,144640782832,5481867898,21475678369,439155772,903829871,1615117639]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r127,lp0ecb5d1718r94,lp0ecb5d1718r129],[6,8563537536,7723296300,9389097792,24679353426,78996241996,64899096738,79441950996,600,104050165212,64899102759,125683093430,50187271064,658733658,2163303626,55208396925,136499719602]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r131,lp0ecb5d1718r132,lp0ecb5d1718r133],[4,5709025024,5148864200,6259398528,1449807350,68963706488,52961300664,400,6460470556,76733923508,81633030260,62712104084,17919239529,439155772,35776890752,2163303626,93186817764]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r113,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r134],[4,5709025024,5148864200,6259398528,244618127556,198452519500,52961300664,400,21633033584,446,43266068506,93186820440,134265877560,17919238191,439155772,36805597950,2163303403]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r135,lp0ecb5d1718r136],[40,57090250240,51488642000,62593985280,15212240100,693199474900,410323025060,529613006640,4000,454999065340,171654362460,261006322600,179192395290,4391557720,107049656900,11933435137,9699601123]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r131,lp0ecb5d1718r137],[4,5709025024,5148864200,6259398528,86532217068,111920383380,93186817764,10816510102,52961300664,400,43266068506,69366776808,17919239529,439155772,36805597950,32449554390,2163303626]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r138],[12,17127075072,15446592600,18778195584,86532361124,205962932580,279560453292,129798193476,158883901992,1200,43266072520,129798205518,143201221644,53757718587,1317467316,110416793850,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r139],[24,34254150144,30893185200,37556391168,259596867288,584990155240,559120906584,259596386952,317767803984,2400,43266072520,259596411036,372934588328,107515437174,2634934632,220833587700,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r140,lp0ecb5d1718r141,lp0ecb5d1718r133],[80,114180500480,102977284000,125187970560,174021870665,2297851497470,1059226013280,8000,129209411120,774932268020,88416774200,1252787504130,358384790580,8783115440,33566471397,9699601123,1103990153140]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r140,lp0ecb5d1718r134],[40,57090250240,51488642000,62593985280,2446181145105,1984524963080,529613006640,4000,216330402740,432660685060,931868137500,1342658695320,179192395290,4391557720,368055979500,2007,21633034253]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r136],[4,5709025024,5148864200,6259398528,80492770622,29859479374,52961300664,400,21633036260,29859483388,93186817764,13406585118,47733740548,17919239529,439155772,23399012832,2163303626]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r140,lp0ecb5d1718r137],[4,5709025024,5148864200,6259398528,87778630727,47021274600,64899100752,52961300664,400,43266068506,71553781504,47733740548,17919239529,439155772,36805597950,1081651813,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r138],[12,17127075072,15446592600,18778195584,263111348126,89578438122,158883901992,1200,43266072520,89578450164,279560453292,40219755354,143201221644,53757718587,1317467316,70197038496,1081651813]⟩]
private theorem lp0ecb5d1718k8:FQ.allOk 16 lp0ecb5d1718c8=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c9:List FQ.C:=[⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r139],[24,34254150144,30893185200,37556391168,526222696252,179156876244,317767803984,2400,43266072520,179156900328,559120906584,80439510708,372934588328,107515437174,2634934632,140394076992,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r140,lp0ecb5d1718r142,lp0ecb5d1718r133],[40,57090250240,51488642000,62593985280,159757943755,1100427743120,529613006640,4000,64604705560,96478100320,78442465805,480899735220,179192395290,4391557720,11933435137,9699601123,454999065340]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r143,lp0ecb5d1718r134],[40,57090250240,51488642000,62593985280,1453918713740,529613006640,4000,216330402740,432660685060,931868137500,350396213780,992262481540,179192395290,4391557720,368055979500,2007,21633034253]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r136],[4,5709025024,5148864200,6259398528,21633108288,68654310860,93186817764,43266064492,52961300664,400,21633036260,43266068506,47733740548,17919239529,439155772,36805597950,2163303626]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r140,lp0ecb5d1718r137],[4,5709025024,5148864200,6259398528,16224849223,47021274600,71553781504,64899100752,52961300664,400,43266068506,47733740548,17919239529,439155772,36805597950,1081651813,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r140,lp0ecb5d1718r144],[4,5709025024,5148864200,6259398528,16224849223,47021274600,71553781504,64899100752,52961300664,400,43266068506,47733740548,17919239529,439155772,36805597950,1081651813,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r140,lp0ecb5d1718r145,lp0ecb5d1718r133],[240,342541501440,308931852000,375563911680,1249535696220,6311578425030,3177678039840,24000,387628233360,384876579460,373658783600,2788402400090,1075154371740,26349346320,71600610822,9699601123,2536002369580]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r140,lp0ecb5d1718r134],[40,57090250240,51488642000,62593985280,1453918663565,529613006640,4000,216330402740,432660685060,931868137500,350396213780,992262481540,179192395290,4391557720,368055979500,2007,21633034253]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r140,lp0ecb5d1718r146,lp0ecb5d1718r133],[560,799263503360,720840988000,876315793920,2139615201340,15018004358760,7414582092960,56000,904465877840,1350693404480,1195190532500,6732596293080,2508693534060,61481808080,186467294164,9699601123,5982002869840]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r146,lp0ecb5d1718r134],[80,114180500480,102977284000,125187970560,2907837373960,1059226013280,8000,432660671680,865321370120,1863736355280,700792347280,1984525096880,358384790580,8783115440,736111959000,669,43266064492]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r131,lp0ecb5d1718r147],[4,5709025024,5148864200,6259398528,111920383380,82370371662,10816510102,52961300664,400,43266068506,10816446102,69366776808,17919239529,439155772,36805597950,32449554390,2163303626]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r148,lp0ecb5d1718r141,lp0ecb5d1718r133],[20,28545125120,25744321000,31296992640,248026228680,703100166300,264806503320,2000,32302352780,24875257340,228767971200,134676066660,89596197645,2195778860,4472111344,6344406786,421212975380]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r148,lp0ecb5d1718r134],[20,28545125120,25744321000,31296992640,757156298085,992262180490,465934068750,264806503320,2000,108165321790,216330342530,671329187100,89596197645,2195778860,184027989750,2007,10816516123]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r135,lp0ecb5d1718r136],[40,57090250240,51488642000,62593985280,685593354850,417929145110,529613006640,4000,454999065340,179260482510,693199474900,253400202550,179192395290,4391557720,114655776950,11933435137,9699601123]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r148,lp0ecb5d1718r137],[4,5709025024,5148864200,6259398528,141369561462,94220626440,43266064492,52961300664,400,43266068506,87286898784,63466857828,17919239529,439155772,36805597950,589991898,1573311728]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r139],[24,34254150144,30893185200,37556391168,818717773872,584990155240,259596386952,317767803984,2400,43266072520,259596411036,559120906584,372934588328,107515437174,2634934632,220833587700,1081651813]⟩]
private theorem lp0ecb5d1718k9:FQ.allOk 16 lp0ecb5d1718c9=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c10:List FQ.C:=[⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r143,lp0ecb5d1718r142,lp0ecb5d1718r133],[40,57090250240,51488642000,62593985280,219893412620,238200409560,1100427743120,529613006640,4000,64604705560,96478100320,480899735220,179192395290,4391557720,11933435137,9699601123,454999065340]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r135,lp0ecb5d1718r136],[20,28545125120,25744321000,31296992640,72857700700,411851318100,270413093180,264806503320,2000,162247952020,216330342530,130503161300,89596197645,2195778860,184027989750,2704138536,8112379594]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r148,lp0ecb5d1718r137],[4,5709025024,5148864200,6259398528,54082662678,94220626440,87286898784,43266064492,52961300664,400,43266068506,63466857828,17919239529,439155772,36805597950,589991898,1573311728]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r148,lp0ecb5d1718r144],[4,5709025024,5148864200,6259398528,54082662678,94220626440,87286898784,43266064492,52961300664,400,43266068506,63466857828,17919239529,439155772,36805597950,589991898,1573311728]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r148,lp0ecb5d1718r145,lp0ecb5d1718r133],[160,228361000960,205954568000,250375941120,387344018240,1161685887460,4565722004130,2118452026560,16000,258418822240,177028152060,1819156816270,716769581160,17566230880,23866870274,10444212461,2327118120360]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r145,lp0ecb5d1718r134],[40,57090250240,51488642000,62593985280,1453918686980,529613006640,4000,216330349220,432660685060,931868177640,350396173640,992262521680,179192395290,4391557720,368055979500,669,21633032246]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r138],[12,17127075072,15446592600,18778195584,32898210332,279560453292,129798193476,158883901992,1200,43266072520,129798205518,56668860520,86532361124,53757718587,1317467316,110416793850,1081651813]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r148,lp0ecb5d1718r146,lp0ecb5d1718r133],[1040,1484346506240,1338704692000,1627443617280,2308851869340,6193210648560,31087161709080,13769938172640,104000,1679722344560,2508430608320,12503393115720,4659002277540,114180500720,186467294164,31332637383,16170689028440]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r146,lp0ecb5d1718r134],[80,114180500480,102977284000,125187970560,4892362470840,3969050193760,1059226013280,8000,432660671680,865321370120,1863736355280,2685317444160,358384790580,8783115440,736111959000,669,43266064492]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r135,lp0ecb5d1718r136],[20,28545125120,25744321000,31296992640,368136697680,284984633320,264806503320,2000,176819492160,216330342530,29143080280,101360081020,89596197645,2195778860,184027989750,3432715543,7383802587]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r149,lp0ecb5d1718r141,lp0ecb5d1718r133],[60,85635375360,77232963000,93890977920,498112562120,2332906066100,794419509960,6000,96907058340,342952452660,820467253920,225143746220,268788592935,6587336580,17888445376,14561109014,1397802266460]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r128,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r149,lp0ecb5d1718r134],[20,28545125120,25744321000,31296992640,757156338225,992262280840,465934088820,264806503320,2000,108165301720,216330342530,671329227240,89596197645,2195778860,184027989750,2007,10816516123]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r92,lp0ecb5d1718r80,lp0ecb5d1718r130,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r149,lp0ecb5d1718r137],[20,28545125120,25744321000,31296992640,472771220955,149297396870,264806503320,2000,149297416940,465934088820,67032925590,346833884040,89596197645,2195778860,116995064160,3244955439,7571562691]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r149,lp0ecb5d1718r142,lp0ecb5d1718r133],[60,85635375360,77232963000,93890977920,31504240505,357300614340,2008644668790,794419509960,6000,96907058340,144717150480,721349602830,268788592935,6587336580,11933435137,20516119253,1040501652120]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r149,lp0ecb5d1718r137],[20,28545125120,25744321000,31296992640,286638090585,559601916900,465934088820,216330322460,264806503320,2000,216330342530,346833884040,89596197645,2195778860,184027989750,3244955439,7571562691]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r91,lp0ecb5d1718r81,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r94,lp0ecb5d1718r149,lp0ecb5d1718r144],[20,28545125120,25744321000,31296992640,286638090585,559601916900,465934088820,216330322460,264806503320,2000,216330342530,346833884040,89596197645,2195778860,184027989750,3244955439,7571562691]⟩]
private theorem lp0ecb5d1718k10:FQ.allOk 16 lp0ecb5d1718c10=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c11:List FQ.C:=[⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r149,lp0ecb5d1718r145,lp0ecb5d1718r133],[360,513812252160,463397778000,563345867520,394186635560,2554126071100,11436384435150,4766517059760,36000,581442350040,457980517820,4122936424450,1612731557610,39524019480,71600610822,20516119253,5832687527660]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r121,lp0ecb5d1718r125,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r80,lp0ecb5d1718r117,lp0ecb5d1718r118,lp0ecb5d1718r149,lp0ecb5d1718r146,lp0ecb5d1718r133],[800,1141805004800,1029772840000,1251879705600,556830668420,4764008191200,26781928917200,10592260132800,80000,1292094111200,1929562006400,9617994704400,3583847905800,87831154400,186467294164,20516119253,13873355361600]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r111,lp0ecb5d1718r99,lp0ecb5d1718r93,lp0ecb5d1718r95,lp0ecb5d1718r119,lp0ecb5d1718r150,lp0ecb5d1718r151,lp0ecb5d1718r152],[20,28545125120,25744321000,31296992640,346833533935,53258805504,264806503320,2000,2007,1320320395320,88403162755,2195778860,599999940000,21633034253,1103990052790,108165171265,54229784232]⟩,⟨[lp0ecb5d1718r73,lp0ecb5d1718r74,lp0ecb5d1718r87,lp0ecb5d1718r88,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r75,lp0ecb5d1718r76,lp0ecb5d1718r110,lp0ecb5d1718r82,lp0ecb5d1718r93,lp0ecb5d1718r95,lp0ecb5d1718r119,lp0ecb5d1718r151,lp0ecb5d1718r97,lp0ecb5d1718r105],[4,5709025024,5148864200,6259398528,12201622641,59682377612,52961300664,400,2711489613,70380960622,84881980396,439155772,119999988000,1615117639,8075588195,70722530204,101374726368]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r156,lp0ecb5d1718r157,lp0ecb5d1718r158,lp0ecb5d1718r159,lp0ecb5d1718r160,lp0ecb5d1718r161,lp0ecb5d1718r162],[2,2574432100,3129699264,25176219820,48344439426,15779504626,26719255549,200,2163303626,3230235278,43266068506,2854512512,238605217,23419638240,20085035483,1279413146,219577886]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r9,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r114,lp0ecb5d1718r91,lp0ecb5d1718r163,lp0ecb5d1718r164,lp0ecb5d1718r165,lp0ecb5d1718r166,lp0ecb5d1718r167,lp0ecb5d1718r95,lp0ecb5d1718r94,lp0ecb5d1718r120],[2,2854512512,33519355668,42000,26480650332,200,2163303626,45499860520,21633034253,-477210434,26274150752,2574432100,3129699264,219577886,59999994000,18402798975,2233834014]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r114,lp0ecb5d1718r91,lp0ecb5d1718r168,lp0ecb5d1718r164,lp0ecb5d1718r165,lp0ecb5d1718r166,lp0ecb5d1718r167,lp0ecb5d1718r95,lp0ecb5d1718r94,lp0ecb5d1718r124],[2,2854512512,22346195112,26719255549,238605217,200,2163303626,23153665408,21633034253,10934513339,26274150752,2574432100,3129699264,219577886,15307519776,18402798975,31285521654]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r114,lp0ecb5d1718r79,lp0ecb5d1718r168,lp0ecb5d1718r164,lp0ecb5d1718r165,lp0ecb5d1718r166,lp0ecb5d1718r167,lp0ecb5d1718r95,lp0ecb5d1718r109,lp0ecb5d1718r103],[2,2854512512,1489180676,26719255549,238605217,200,2163303626,12725158190,31285521654,506006121,26274150752,2574432100,3129699264,219577886,57021548648,3230235278,11980546852]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r168,lp0ecb5d1718r164,lp0ecb5d1718r165,lp0ecb5d1718r166,lp0ecb5d1718r167,lp0ecb5d1718r101,lp0ecb5d1718r103,lp0ecb5d1718r169],[2,2854512512,1489180676,31285521654,26719255549,238605217,200,2163303626,3230235278,506006121,26274150752,2574432100,3129699264,219577886,57021548648,43266068506,44010679844]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r156,lp0ecb5d1718r164,lp0ecb5d1718r170,lp0ecb5d1718r86,lp0ecb5d1718r171,lp0ecb5d1718r172],[4,5709025024,5148864200,2978361352,90082003592,27510960284,54450523340,1489222676,400,4326607252,6460470556,86532137012,52548301504,506006121,6259398528,439155772,88021359688]⟩]
private theorem lp0ecb5d1718k11:FQ.allOk 16 lp0ecb5d1718c11=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c12:List FQ.C:=[⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r173,lp0ecb5d1718r110,lp0ecb5d1718r91,lp0ecb5d1718r174,lp0ecb5d1718r111,lp0ecb5d1718r157,lp0ecb5d1718r175,lp0ecb5d1718r176,lp0ecb5d1718r177],[2,2574432100,3129699264,43523659669,31028586892,89052380041,26480650332,200,187102775,1976200851,4928751171,3230235278,1976200851,25948244226,2854512512,47302891964,219577886,35361265102]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r178,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r157,lp0ecb5d1718r175,lp0ecb5d1718r99,lp0ecb5d1718r176,lp0ecb5d1718r179],[20,25744321000,31296992640,454998605200,48791137476,45934031336,360273976388,95467473068,2000,21633036260,32302352780,221729458124,218130047728,28545125120,293931775728,22387142989,2195778860,264064079064]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r156,lp0ecb5d1718r175,lp0ecb5d1718r168,lp0ecb5d1718r85,lp0ecb5d1718r180,lp0ecb5d1718r181,lp0ecb5d1718r182,lp0ecb5d1718r183],[2,2854512512,45499860520,1030321952,13755480142,26719255549,238605217,200,2163303626,3230235278,43266068506,61747208936,506006121,2574432100,3129699264,22005339922,219577886,22005339922]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r156,lp0ecb5d1718r175,lp0ecb5d1718r168,lp0ecb5d1718r184,lp0ecb5d1718r185,lp0ecb5d1718r86,lp0ecb5d1718r186,lp0ecb5d1718r183],[2,2854512512,45499860520,1030321952,13755480142,26719255549,238605217,200,2163303626,3230235278,43266068506,61747208936,506006121,22005339922,2574432100,3129699264,219577886,22005339922]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r156,lp0ecb5d1718r175,lp0ecb5d1718r168,lp0ecb5d1718r187,lp0ecb5d1718r185,lp0ecb5d1718r188,lp0ecb5d1718r189,lp0ecb5d1718r183],[2,2854512512,45499860520,1030321952,13755480142,26719255549,238605217,200,2163303626,3230235278,43266068506,61747208936,506006121,22005339922,2574432100,3129699264,219577886,22005339922]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r111,lp0ecb5d1718r116,lp0ecb5d1718r163,lp0ecb5d1718r164,lp0ecb5d1718r165,lp0ecb5d1718r166,lp0ecb5d1718r167,lp0ecb5d1718r95,lp0ecb5d1718r190,lp0ecb5d1718r150,lp0ecb5d1718r191],[4,5709025024,82924132845,11040152592,52961300664,400,2711489613,101374726368,54229784232,35815599940,52548301504,5148864200,6259398528,439155772,108959835408,1615117639,139453334210,8075588195]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r156,lp0ecb5d1718r157,lp0ecb5d1718r168,lp0ecb5d1718r192,lp0ecb5d1718r193,lp0ecb5d1718r194,lp0ecb5d1718r195,lp0ecb5d1718r183,lp0ecb5d1718r196],[2,45499860520,1030321952,13755480142,26719255549,238605217,200,2163303626,3230235278,43266068506,2854512512,506006121,2574432100,3129699264,3788444936,219577886,22005339922,15203319128]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r9,lp0ecb5d1718r67,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r114,lp0ecb5d1718r91,lp0ecb5d1718r163,lp0ecb5d1718r193,lp0ecb5d1718r194,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r199,lp0ecb5d1718r95,lp0ecb5d1718r94,lp0ecb5d1718r120],[2,33519355668,42000,26480650332,200,2163303626,45499860520,21633034253,-477210434,3129699264,3788444936,219577886,2574432100,4227588694,-2854512512,59999994000,18402798975,2233834014]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r114,lp0ecb5d1718r91,lp0ecb5d1718r168,lp0ecb5d1718r193,lp0ecb5d1718r194,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r199,lp0ecb5d1718r95,lp0ecb5d1718r94,lp0ecb5d1718r124],[2,22346195112,26719255549,238605217,200,2163303626,23153665408,21633034253,10934513339,3129699264,3788444936,219577886,2574432100,4227588694,-2854512512,15307519776,18402798975,31285521654]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r114,lp0ecb5d1718r79,lp0ecb5d1718r168,lp0ecb5d1718r193,lp0ecb5d1718r194,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r199,lp0ecb5d1718r95,lp0ecb5d1718r109,lp0ecb5d1718r103],[2,1489180676,26719255549,238605217,200,2163303626,12725158190,31285521654,506006121,3129699264,3788444936,219577886,2574432100,4227588694,-2854512512,57021548648,3230235278,11980546852]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r168,lp0ecb5d1718r193,lp0ecb5d1718r194,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r199,lp0ecb5d1718r101,lp0ecb5d1718r103,lp0ecb5d1718r169],[2,1489180676,31285521654,26719255549,238605217,200,2163303626,3230235278,506006121,3129699264,3788444936,219577886,2574432100,4227588694,-2854512512,57021548648,43266068506,44010679844]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r156,lp0ecb5d1718r79,lp0ecb5d1718r168,lp0ecb5d1718r200,lp0ecb5d1718r193,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r201,lp0ecb5d1718r202],[6,68694172570,26051155972,80157766647,715815651,600,6489910878,9690705834,42611384860,67805408990,1518018363,64226630542,9389097792,658733658,7723296300,12682766082,-8510822296,2854512512]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r156,lp0ecb5d1718r79,lp0ecb5d1718r168,lp0ecb5d1718r200,lp0ecb5d1718r193,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r203,lp0ecb5d1718r204],[6,68694172570,26051155972,80157766647,715815651,600,6489910878,9690705834,42611384860,67805408990,1518018363,64226630542,9389097792,658733658,7723296300,12682766082,2801797272,8563537536]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r205,lp0ecb5d1718r206,lp0ecb5d1718r207,lp0ecb5d1718r208,lp0ecb5d1718r85,lp0ecb5d1718r209],[12,17127075072,18778195584,215490110788,28920075320,273902006656,1200,12979821756,19381411668,43534627020,101043679352,159460558856,57509052332,571421228,-158552731684,28038710515,15446592600,1317467316]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r210,lp0ecb5d1718r211],[20,28545125120,25744321000,31296992640,359531132132,2857106140,49533441732,455741449456,2000,21633036260,32302352780,73129132928,168596605996,265386650608,95467473068,-264064079064,46540710449,2195778860]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r212,lp0ecb5d1718r85,lp0ecb5d1718r180,lp0ecb5d1718r186],[20,28545125120,359531132132,2857106140,49533441732,455741449456,2000,21633036260,32302352780,73129132928,168596605996,265386650608,95467473068,-264064079064,46540710449,25744321000,31296992640,2195778860]⟩]
private theorem lp0ecb5d1718k12:FQ.allOk 17 lp0ecb5d1718c12=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c13:List FQ.C:=[⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r91,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r170,lp0ecb5d1718r86,lp0ecb5d1718r171,lp0ecb5d1718r95,lp0ecb5d1718r213],[4,5709025024,5148864200,53541714628,9029244680,81966033992,400,4326607252,6460470556,24537065300,25530562424,14502366664,-39039431964,7012578115,6259398528,439155772,37453456044,22955639748]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r218,lp0ecb5d1718r95,lp0ecb5d1718r103,lp0ecb5d1718r219,lp0ecb5d1718r220],[8,11418050048,12518797056,105922601328,800,8653214504,155352520085,7060097711,112773910104,302404032372,-17783639442,10297728400,878311544,321638649950,84647455915,147222391800,82940402467,12920941112]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r190,lp0ecb5d1718r95,lp0ecb5d1718r103,lp0ecb5d1718r221,lp0ecb5d1718r1],[4,5709025024,6259398528,28344471694,52961300664,400,2711489613,51868171538,133912601724,112900818800,-21812760833,5148864200,439155772,1615117639,119999988000,70380960622,32478990698,95096334609]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r190,lp0ecb5d1718r218,lp0ecb5d1718r95,lp0ecb5d1718r103,lp0ecb5d1718r222,lp0ecb5d1718r223],[12,17127075072,18778195584,158883901992,1200,164129206024,242431066888,792192309444,772305255848,-130514033211,15446592600,1317467316,12979821756,129798193476,195870757976,194873944188,32537875356,260983583656]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r190,lp0ecb5d1718r218,lp0ecb5d1718r95,lp0ecb5d1718r103,lp0ecb5d1718r224,lp0ecb5d1718r225],[316,451012976896,494492483712,963085565024,4183942752456,31600,274715859432,610146426812,5371608672440,526996451519,406760271800,34693305988,67086113476,5615745970324,9479999052000,6165177689188,242032720020,7064556469144]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r110,lp0ecb5d1718r214,lp0ecb5d1718r207,lp0ecb5d1718r226,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r190,lp0ecb5d1718r95,lp0ecb5d1718r227],[20,28545125120,31296992640,19983456987,264806503320,2000,13557448065,351904803110,293103262568,53935389040,123125523916,863114381264,-109063804165,25744321000,2195778860,8075588195,286913220445,447915430896]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r228,lp0ecb5d1718r229,lp0ecb5d1718r230],[20,28545125120,31296992640,1797657340660,2792977286412,3392977226412,264806503320,2000,216330342530,2230318445720,4723378398960,-888852736345,25744321000,2195778860,184027989750,1342658735460,88765971026,155898905792]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r229,lp0ecb5d1718r218,lp0ecb5d1718r95,lp0ecb5d1718r219],[4,5709025024,6259398528,52961300664,400,43266068506,49012486998,8397482014,90999813068,200957999584,-21871641477,5148864200,439155772,36805597950,2163303626,131614726024,70987501002,44174330766]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r231,lp0ecb5d1718r229,lp0ecb5d1718r232,lp0ecb5d1718r95,lp0ecb5d1718r221],[412,588029577472,644718048384,2681788944824,5455013968392,41200,4456405056118,-2681797596824,48879861264,-75482276711,530333012600,45233044516,3790976588850,3345591161148,5090593936,435459359084,9014407602852,6078294697332]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r77,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r229,lp0ecb5d1718r101,lp0ecb5d1718r234,lp0ecb5d1718r103],[12,17127075072,18778195584,272999163120,253459740976,158883901992,1200,19381411668,90999821096,181999618108,339644546704,-65614924431,15446592600,1317467316,6489910878,-621458249408,26100712316,259596411036]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r235,lp0ecb5d1718r95,lp0ecb5d1718r236,lp0ecb5d1718r1],[12,17127075072,18778195584,376696680406,158883901992,1200,129798205518,155898917834,402797656764,339644546704,-65614924431,15446592600,1317467316,110416793850,6489910878,489798181560,12042,279560441250]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r237,lp0ecb5d1718r95,lp0ecb5d1718r238,lp0ecb5d1718r231,lp0ecb5d1718r239],[12,17127075072,18778195584,562188965530,158883901992,1200,129798205518,90999821096,339644546704,-65614924431,15446592600,1317467316,110416793850,217729679542,395730025434,155898905792,181999618108,6489910878]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r226,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r237,lp0ecb5d1718r95,lp0ecb5d1718r240],[12,17127075072,18778195584,796037348302,158883901992,1200,129798205518,155898881708,402797536344,24084,339644546704,-65614924431,15446592600,1317467316,110416793850,139780226646,629578408206,6489910878]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r241,lp0ecb5d1718r242],[4,5709025024,6259398528,232783248828,117798204672,52961300664,400,43266068506,234985032156,109654398624,307330167640,228591042288,-43504677737,5148864200,439155772,36805597950,43266064492,4326607252]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r216,lp0ecb5d1718r85,lp0ecb5d1718r217,lp0ecb5d1718r94,lp0ecb5d1718r241,lp0ecb5d1718r242],[4,5709025024,6259398528,117798204672,232783248828,52961300664,400,43266068506,352783236828,109654398624,307330167640,228591042288,-43504677737,5148864200,439155772,36805597950,43266064492,4326607252]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r174,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r164,lp0ecb5d1718r243,lp0ecb5d1718r244,lp0ecb5d1718r245],[108,154143675648,139019333400,169003760256,1619319306528,3724833716502,4089420510622,1429955117928,10800,107127689970,746486880328,682091942412,1455370166048,532231500388,1601176703056,317604779139,11857205844,9690705834]⟩]
private theorem lp0ecb5d1718k13:FQ.allOk 17 lp0ecb5d1718c13=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c14:List FQ.C:=[⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r125,lp0ecb5d1718r178,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r164,lp0ecb5d1718r243,lp0ecb5d1718r244,lp0ecb5d1718r94,lp0ecb5d1718r228,lp0ecb5d1718r229],[60,85635375360,77232963000,93890977920,1986454065008,645840455472,490954687828,794419509960,6000,648991027590,454999105480,288539841132,1698222733520,328074622155,6587336580,552083969250,621458249408,32449554390]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r226,lp0ecb5d1718r164,lp0ecb5d1718r243,lp0ecb5d1718r244,lp0ecb5d1718r94,lp0ecb5d1718r235],[12,17127075072,15446592600,18778195584,656257121656,158883901992,1200,129798205518,279560453292,50780017574,87440943942,52559432067,52559456151,339644546704,65614924431,1317467316,110416793850,6489910878]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r243,lp0ecb5d1718r244,lp0ecb5d1718r94,lp0ecb5d1718r241,lp0ecb5d1718r242],[4,5709025024,5148864200,6259398528,232783248828,117798204672,52961300664,400,43266068506,234985032156,109654398624,307330167640,228591042288,43504677737,439155772,36805597950,43266064492,4326607252]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r91,lp0ecb5d1718r214,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r164,lp0ecb5d1718r243,lp0ecb5d1718r244,lp0ecb5d1718r94,lp0ecb5d1718r241,lp0ecb5d1718r242],[4,5709025024,5148864200,6259398528,117798204672,232783248828,52961300664,400,43266068506,352783236828,109654398624,307330167640,228591042288,43504677737,439155772,36805597950,43266064492,4326607252]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r91,lp0ecb5d1718r174,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r164,lp0ecb5d1718r162,lp0ecb5d1718r246],[12,17127075072,15446592600,18778195584,212226720172,490319314524,431050579728,158883901992,1200,12979821756,19381411668,73611195900,47792621192,82746489432,86414375724,131967398608,1317467316,26675459163]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r247,lp0ecb5d1718r199,lp0ecb5d1718r248,lp0ecb5d1718r249],[20,25744321000,31296992640,359531132132,2857106140,49533441732,455741449456,2000,21633036260,32302352780,73129132928,168596605996,95467473068,-264064079064,-293931775728,-28545125120,2195778860,46540710449]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r247,lp0ecb5d1718r199,lp0ecb5d1718r248,lp0ecb5d1718r250,lp0ecb5d1718r85],[20,31296992640,359531132132,2857106140,49533441732,455741449456,2000,21633036260,32302352780,73129132928,168596605996,95467473068,-264064079064,-293931775728,-28545125120,2195778860,46540710449,25744321000]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r54,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r173,lp0ecb5d1718r91,lp0ecb5d1718r174,lp0ecb5d1718r215,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r247,lp0ecb5d1718r199,lp0ecb5d1718r248,lp0ecb5d1718r251],[12,15446592600,18778195584,212226720172,490319314524,431050579728,158883901992,1200,12979821756,19381411668,73611195900,47792621192,82746489432,86414375724,114840323536,-17127075072,1317467316,26675459163]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r215,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r201,lp0ecb5d1718r202,lp0ecb5d1718r248],[42,54063074100,65723684544,900189399254,307781695548,566115076086,4200,45429376146,67834940838,108991081590,339192840072,50296962109,5010709557,-193312663302,225191048925,-76019184416,19981587584,4611135606]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r154,lp0ecb5d1718r155,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r215,lp0ecb5d1718r205,lp0ecb5d1718r207,lp0ecb5d1718r233,lp0ecb5d1718r203,lp0ecb5d1718r204,lp0ecb5d1718r248],[42,54063074100,65723684544,900189399254,307781695548,566115076086,4200,45429376146,67834940838,108991081590,339192840072,50296962109,5010709557,-193312663302,225191048925,36056009248,59944762752,4611135606]⟩]
private theorem lp0ecb5d1718k14:FQ.allOk 17 lp0ecb5d1718c14=true:=by decide +kernel
@[reducible] private noncomputable def lp0ecb5d1718c15:List FQ.C:=[⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r178,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r168,lp0ecb5d1718r85,lp0ecb5d1718r180,lp0ecb5d1718r252,lp0ecb5d1718r182,lp0ecb5d1718r253],[10,14272562560,227499302600,24395568738,22967015668,133596277745,1193026085,1000,10816518130,16151176390,110864729062,109065023864,132693325304,46540710449,12872160500,15648496320,33008009883,1097889430,33008009883]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r178,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r168,lp0ecb5d1718r254,lp0ecb5d1718r185,lp0ecb5d1718r86,lp0ecb5d1718r186,lp0ecb5d1718r253],[10,14272562560,227499302600,24395568738,22967015668,133596277745,1193026085,1000,10816518130,16151176390,110864729062,109065023864,132693325304,46540710449,33008009883,12872160500,15648496320,1097889430,33008009883]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r74,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r178,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r175,lp0ecb5d1718r168,lp0ecb5d1718r255,lp0ecb5d1718r185,lp0ecb5d1718r188,lp0ecb5d1718r189,lp0ecb5d1718r253],[10,14272562560,227499302600,24395568738,22967015668,133596277745,1193026085,1000,10816518130,16151176390,110864729062,109065023864,132693325304,46540710449,33008009883,12872160500,15648496320,1097889430,33008009883]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r9,lp0ecb5d1718r178,lp0ecb5d1718r17,lp0ecb5d1718r90,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r77,lp0ecb5d1718r78,lp0ecb5d1718r174,lp0ecb5d1718r157,lp0ecb5d1718r168,lp0ecb5d1718r180,lp0ecb5d1718r256,lp0ecb5d1718r257,lp0ecb5d1718r194,lp0ecb5d1718r258,lp0ecb5d1718r253],[10,227499302600,24395568738,22967015668,133596277745,1193026085,1000,10816518130,16151176390,110864729062,109065023864,14272562560,46540710449,1002094087,12872160500,14646402233,146965887864,1097889430,33008009883]⟩,⟨[lp0ecb5d1718r153,lp0ecb5d1718r89,lp0ecb5d1718r125,lp0ecb5d1718r17,lp0ecb5d1718r84,lp0ecb5d1718r76,lp0ecb5d1718r111,lp0ecb5d1718r116,lp0ecb5d1718r163,lp0ecb5d1718r193,lp0ecb5d1718r194,lp0ecb5d1718r195,lp0ecb5d1718r197,lp0ecb5d1718r198,lp0ecb5d1718r199,lp0ecb5d1718r95,lp0ecb5d1718r259,lp0ecb5d1718r150,lp0ecb5d1718r260],[4,82924132845,11040152592,52961300664,400,2711489613,101374726368,54229784232,35815599940,6259398528,7576889872,439155772,5148864200,8455177388,-5709025024,108959835408,1615117639,139453334210,8075588195]⟩]
private theorem lp0ecb5d1718k15:FQ.allOk 18 lp0ecb5d1718c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x399:Rules53 .f 1024 ⟨16759677834,30000003000,-29999997000,238605217,22511346043,-22749935260,-878311790,0,1427256256,5000,1081651813,1615117639,-13137075376,100,1287216050,1564849632,109788943⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp0ecb5d1718k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp0ecb5d1718k0 0 d0x0 d1x0)
    ·rcases splitGap53 h.modT (by decide) (514) with d2x0|d2x0
     ·rcases step53 w (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.b0 h.cz h.pay.floor re av ur ezr erz t0 y0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz av ezr erz az t0 y0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz t0 y0 d2x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz av ezr erz az t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.floor ut ez erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ezr t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz ut ez ezr hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.b0 h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp0ecb5d1718k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut ez erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut erz t0 y0 d1x0 d3x0
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp0ecb5d1718k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ut ez kwz y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut y0 d0x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d3x3 d3x5 ve
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lp0ecb5d1718k3 0 h.q.he.2 h.q.hv.1 tf d1x1 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (-2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos ut ez kwz y0 d0x0 d1x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp0ecb5d1718k3 1 tf d1x1 d3x0 ve d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz y0 d1x1 d3x0 d3x5 ve d4x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp0ecb5d1718k0 0 d0x0 d1x0)
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp0ecb5d1718k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos kwz y0 d0x0 d0x1 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (127) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp0ecb5d1718k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases step53 T (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk tf y0 d0x1 d1x1 d2x0 d2x2 d4x0
       ·rcases h.neg hz with d5x0|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp0ecb5d1718k1 0 um d4x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp0ecb5d1718k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk y0 d0x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um kwz y0 d0x1 d1x1 d2x2 d3x0 d5x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.floor um ut av uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 uv cm ef gr her hw z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0ecb5d1718k15 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0ecb5d1718k15 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0ecb5d1718k15 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·rcases step53 w (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 5 ζ h.q.hc h.q.hi h.q.hr h.b0 h.cz h.pay.pos re ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 6 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos re ut hs g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 7 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos re ue hs g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d1x1 d2x0 d2x2
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lp0ecb5d1718k1 1 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0ecb5d1718k15 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs hX lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 6 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hs lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 2 g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 7 ζ h.q.hi h.q.hr h.b0 h.cz h.pay.pos re ut hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 8 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos re ut hs xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0 d5x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 9 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos re ue hs xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp0ecb5d1718k15 4 ζ h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos uk ur hk xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d4x1 d5x0 d5x2
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp0ecb5d1718k1 1 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs xmu g0x0 y d1x0 d1x1 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hs rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue hs rv xmu y d1x0 d1x1 d2x0 d2x1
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
   ·exact False.elim (FQ.f8 lp0ecb5d1718k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp0ecb5d1718k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k12 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (358) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (357) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp0ecb5d1718k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp0ecb5d1718k4 1 h.q.he.2 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp0ecb5d1718k11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv g0x0 wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp0ecb5d1718k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp0ecb5d1718k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 T (1379) with d5x0|d5x0
         ·rcases step53 p (1295) with d6x0|d6x0
          ·rcases step53 k (852) with d7x0|d7x0
           ·exact False.elim (FQ.f8 lp0ecb5d1718k5 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d7x0)
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.b0,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d5x0,d6x0,d7x0]
          ·rcases splitGap53 h.modT (by decide) (344) with d7x0|d7x0
           ·rcases step53 a (0) with d8x0|d8x0
            ·rcases splitGap53 h.modT (by decide) (343) with d9x0|d9x0
             ·linarith only[h.q.hc,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.floor,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x1,d3x0,d4x0,d9x0]
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 1 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.floor ie lm high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d8x0 d9x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 2 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 3 ζ h.q.hc h.q.hX h.b0 h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d7x0 d9x0
           ·exact False.elim (FQ.f2 lp0ecb5d1718k1 2 un d5x0 d7x0)
         ·rcases step53 k (852) with d6x0|d6x0
          ·exact False.elim (FQ.f8 lp0ecb5d1718k5 3 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 4 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp0ecb5d1718k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d4x2 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 5 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d3x0 d5x0
       ·exact False.elim (FQ.f1 lp0ecb5d1718k0 0 d0x0 d3x4)
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·exact False.elim (FQ.f6 lp0ecb5d1718k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
     ·rcases step53 p (3358) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 7 ζ h.q.hc h.q.hX h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 8 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact False.elim (FQ.f1 lp0ecb5d1718k0 1 d0x0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 10 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f3 lp0ecb5d1718k2 1 h.q.he.2 d0x1 d1x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 11 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x1 d2x2 d2x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 12 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x3
     ·exact False.elim (FQ.f6 lp0ecb5d1718k4 4 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 6 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp0ecb5d1718k14 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x399

section ProofsLocalPay72PriceProofF12863x411tr11
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpd6801aaec8r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpd6801aaec8r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpd6801aaec8r2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpd6801aaec8r3:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpd6801aaec8r4:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpd6801aaec8r5:FQ.R:=.le (.k 2048) (.v 0)
private noncomputable def lpd6801aaec8r6:FQ.R:=.le (.mul (2) (.v 0)) (.v 1)
private noncomputable def lpd6801aaec8r7:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def lpd6801aaec8r8:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpd6801aaec8r9:FQ.R:=.le (.mul (4) (.add (.k 686) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r10:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpd6801aaec8r11:FQ.R:=.le (.mul (4) (.add (.k 702) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r12:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpd6801aaec8r13:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpd6801aaec8r14:FQ.R:=.eq (.v 0) (.v 1)
private noncomputable def lpd6801aaec8r15:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.mul (6) (.v 1))
private noncomputable def lpd6801aaec8r16:FQ.R:=.le (.sub (.sub (.v 3) (.v 0)) (.v 5)) (.mul (2) (.neg (.k 349)))
private noncomputable def lpd6801aaec8r17:FQ.R:=.le (.mul (2) (.add (.k 2263) (.k 1))) (.sub (.add (.v 2) (.v 4)) (.v 5))
private noncomputable def lpd6801aaec8r18:FQ.R:=.le (.v 1) (.mul (16) (.k 130))
private noncomputable def lpd6801aaec8r19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpd6801aaec8r20:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpd6801aaec8r21:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpd6801aaec8r22:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpd6801aaec8r23:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpd6801aaec8r24:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpd6801aaec8r25:FQ.R:=.eq (.v 1) (.v 4)
private noncomputable def lpd6801aaec8r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 3)) (.v 0))) (.mul (6) (.v 4))
private noncomputable def lpd6801aaec8r27:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r28:FQ.R:=.le (.mul (2) (.add (.k 2237) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpd6801aaec8r29:FQ.R:=.le (.v 4) (.mul (16) (.k 129))
private noncomputable def lpd6801aaec8r30:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpd6801aaec8r31:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 4)) (.v 5))
private noncomputable def lpd6801aaec8r32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 3))) (.mul (6) (.v 1))
private noncomputable def lpd6801aaec8r33:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 6) (.v 5)) (.v 3))
private noncomputable def lpd6801aaec8r34:FQ.R:=.le (.mul (4) (.add (.k 437) (.k 1))) (.add (.add (.v 6) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r35:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 699))
private noncomputable def lpd6801aaec8r36:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 0) (.v 3)) (.v 2)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r37:FQ.R:=.le (.mul (2) (.add (.k 2289) (.k 1))) (.sub (.add (.v 5) (.v 0)) (.v 6))
private noncomputable def lpd6801aaec8r38:FQ.R:=.le (.v 4) (.mul (16) (.k 132))
private noncomputable def lpd6801aaec8r39:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpd6801aaec8r40:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpd6801aaec8r41:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd6801aaec8r42:FQ.R:=.le (.k 2048) (.v 6)
private noncomputable def lpd6801aaec8r43:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 7)
private noncomputable def lpd6801aaec8r44:FQ.R:=.le (.v 5) (.add (.v 8) (.v 2))
private noncomputable def lpd6801aaec8r45:FQ.R:=.le (.v 6) (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5)))
private noncomputable def lpd6801aaec8r46:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 7)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpd6801aaec8r47:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpd6801aaec8r48:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpd6801aaec8r49:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd6801aaec8r50:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def lpd6801aaec8r51:FQ.R:=.le (.add (.v 8) (.k 1)) (.v 5)
private noncomputable def lpd6801aaec8r52:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 8))
private noncomputable def lpd6801aaec8r53:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (0) (.v 6))
private noncomputable def lpd6801aaec8r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (1) (.v 6))
private noncomputable def lpd6801aaec8r55:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpd6801aaec8r56:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 3)) (.v 4))
private noncomputable def lpd6801aaec8r57:FQ.R:=.eq (.v 5) (.v 7)
private noncomputable def lpd6801aaec8r58:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 6))) (.mul (6) (.v 7))
private noncomputable def lpd6801aaec8r59:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r60:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2224))
private noncomputable def lpd6801aaec8r61:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpd6801aaec8r62:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 1) (.v 2))) (.v 3))
private noncomputable def lpd6801aaec8r63:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 1)) (.v 4))
private noncomputable def lpd6801aaec8r64:FQ.R:=.le (.mul (4) (.add (.k 342) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 1)) (.mul (2) (.v 3)))
private noncomputable def lpd6801aaec8r65:FQ.R:=.le (.mul (2) (.add (.k 2224) (.k 1))) (.sub (.add (.v 8) (.v 6)) (.v 3))
private noncomputable def lpd6801aaec8r66:FQ.R:=.le (.add (.add (.v 8) (.v 1)) (.mul (2) (.v 3))) (.mul (4) (.k 428))
private noncomputable def lpd6801aaec8r67:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpd6801aaec8r68:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 3))
private noncomputable def lpd6801aaec8r69:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 5)) (.v 2)) (.v 4))
private noncomputable def lpd6801aaec8r70:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lpd6801aaec8r71:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 429))
private noncomputable def lpd6801aaec8r72:FQ.R:=.le (.mul (4) (.add (.k 344) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r73:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2237))
private noncomputable def lpd6801aaec8r74:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lpd6801aaec8r75:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 0))
private noncomputable def lpd6801aaec8r76:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 7)
private noncomputable def lpd6801aaec8r77:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 433))
private noncomputable def lpd6801aaec8r78:FQ.R:=.le (.mul (4) (.add (.k 347) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lpd6801aaec8r79:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 434))
private noncomputable def lpd6801aaec8r80:FQ.R:=.eq (.v 5) (.v 6)
private noncomputable def lpd6801aaec8r81:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 8))) (.mul (6) (.v 6))
private noncomputable def lpd6801aaec8r82:FQ.R:=.le (.sub (.sub (.v 4) (.v 5)) (.v 0)) (.mul (2) (.neg (.k 349)))
private noncomputable def lpd6801aaec8r83:FQ.R:=.le (.sub (.add (.v 7) (.v 8)) (.v 0)) (.mul (2) (.k 2263))
private noncomputable def lpd6801aaec8r84:FQ.R:=.le (.mul (4) (.add (.k 786) (.k 1))) (.add (.sub (.v 8) (.v 4)) (.v 6))
private noncomputable def lpd6801aaec8r85:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 0))) (.mul (4) (.k 437))
private noncomputable def lpd6801aaec8r86:FQ.R:=.le (.mul (4) (.add (.k 351) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 2)) (.mul (2) (.v 3)))
private noncomputable def lpd6801aaec8r87:FQ.R:=.le (.add (.add (.v 8) (.v 2)) (.mul (2) (.v 3))) (.mul (4) (.k 439))
private noncomputable def lpd6801aaec8r88:FQ.R:=.le (.mul (4) (.add (.k 352) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 3)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r89:FQ.R:=.le (.sub (.add (.v 8) (.v 6)) (.v 0)) (.mul (2) (.k 2289))
private noncomputable def lpd6801aaec8r90:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38232596897) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (2093377763) (.v 3))) (.mul (29229907099) (.sub (.v 4) (.v 5)))) (.mul (-31323284462) (.v 6))) (.mul (2093377563) (.sub (.v 7) (.v 5)))) (.mul (12000000000) (.v 8))) (.mul (1131735298) (.v 9))) (.mul (1694568883) (.v 10))) (.mul (40000000010) (.v 11))) (.mul (1461993951) (.v 12))) (.mul (521807209) (.v 13))) (.k 0)
private noncomputable def lpd6801aaec8r91:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpd6801aaec8r92:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def lpd6801aaec8r93:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpd6801aaec8r94:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpd6801aaec8r95:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpd6801aaec8r96:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpd6801aaec8r97:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpd6801aaec8r98:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpd6801aaec8r99:FQ.R:=.le (.k 2048) (.v 14)
private noncomputable def lpd6801aaec8r100:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpd6801aaec8r101:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpd6801aaec8r102:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def lpd6801aaec8r103:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpd6801aaec8r104:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpd6801aaec8r105:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpd6801aaec8r106:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r107:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpd6801aaec8r108:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd6801aaec8r109:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def lpd6801aaec8r110:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpd6801aaec8r111:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpd6801aaec8r112:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpd6801aaec8r113:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpd6801aaec8r114:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpd6801aaec8r115:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpd6801aaec8r116:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd6801aaec8r117:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpd6801aaec8r118:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpd6801aaec8r119:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpd6801aaec8r120:FQ.R:=.le (.v 14) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd6801aaec8r121:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpd6801aaec8r122:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd6801aaec8r123:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpd6801aaec8r124:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpd6801aaec8r125:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpd6801aaec8r126:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpd6801aaec8r127:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpd6801aaec8r128:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpd6801aaec8r129:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r130:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpd6801aaec8r131:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpd6801aaec8r132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd6801aaec8r133:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpd6801aaec8r134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd6801aaec8r135:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpd6801aaec8r136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd6801aaec8r137:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd6801aaec8r138:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd6801aaec8r139:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd6801aaec8r140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r141:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd6801aaec8r142:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd6801aaec8r143:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd6801aaec8r144:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd6801aaec8r145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r146:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r148:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (38232596897) (.sub (.v 0) (.v 1))) (.mul (40000003000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (2093377763) (.v 3))) (.mul (29229907099) (.sub (.v 4) (.v 5)))) (.mul (-31323284462) (.v 6))) (.mul (2093377563) (.sub (.v 7) (.v 5)))) (.mul (12000000000) (.v 8))) (.mul (120) (.v 6))) (.mul (1131735298) (.v 9))) (.mul (1694568883) (.v 10))) (.mul (-21502191878) (.v 11))) (.mul (40000000010) (.v 12))) (.mul (1461993951) (.v 13))) (.mul (521807209) (.v 14))) (.k 0)
private noncomputable def lpd6801aaec8r149:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def lpd6801aaec8r150:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpd6801aaec8r151:FQ.R:=.le (.k 2048) (.v 15)
private noncomputable def lpd6801aaec8r152:FQ.R:=.le (.v 15) (.v 11)
private noncomputable def lpd6801aaec8r153:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def lpd6801aaec8r154:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.v 15))) (.v 14)
private noncomputable def lpd6801aaec8r155:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lpd6801aaec8r156:FQ.R:=.le (.sub (.v 11) (.v 15)) (.v 8)
private noncomputable def lpd6801aaec8r157:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpd6801aaec8r158:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpd6801aaec8r159:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def lpd6801aaec8r160:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd6801aaec8r161:FQ.R:=.le (.mul (-15) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r162:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpd6801aaec8r163:FQ.R:=.eq (.v 11) (.v 15)
private noncomputable def lpd6801aaec8r164:FQ.R:=.le (.mul (4) (.v 15)) (.v 13)
private noncomputable def lpd6801aaec8r165:FQ.R:=.le (.mul (30) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r166:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpd6801aaec8r167:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpd6801aaec8r168:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd6801aaec8r169:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.v 15))
private noncomputable def lpd6801aaec8r170:FQ.R:=.le (.mul (-13) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r171:FQ.R:=.le (.mul (2) (.add (.k 922) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd6801aaec8r172:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 384))
private noncomputable def lpd6801aaec8r173:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpd6801aaec8r174:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpd6801aaec8r175:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lpd6801aaec8r176:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpd6801aaec8r177:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 13)
private noncomputable def lpd6801aaec8r178:FQ.R:=.le (.v 16) (.v 15)
private noncomputable def lpd6801aaec8r179:FQ.R:=.le (.mul (-10) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r180:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpd6801aaec8r181:FQ.R:=.le (.v 16) (.mul (2) (.v 15))
private noncomputable def lpd6801aaec8r182:FQ.R:=.le (.mul (2) (.v 15)) (.v 13)
private noncomputable def lpd6801aaec8r183:FQ.R:=.le (.mul (-2) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r184:FQ.R:=.le (.v 16) (.mul (3) (.v 15))
private noncomputable def lpd6801aaec8r185:FQ.R:=.le (.mul (6) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r186:FQ.R:=.le (.mul (2) (.v 15)) (.v 11)
private noncomputable def lpd6801aaec8r187:FQ.R:=.le (.add (.mul (-6) (.v 15)) (.mul (5) (.v 16))) (.v 14)
private noncomputable def lpd6801aaec8r188:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.v 15))
private noncomputable def lpd6801aaec8r189:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpd6801aaec8r190:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpd6801aaec8r191:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpd6801aaec8r192:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpd6801aaec8r193:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpd6801aaec8r194:FQ.R:=.le (.k 2048) (.v 16)
private noncomputable def lpd6801aaec8r195:FQ.R:=.le (.v 16) (.v 11)
private noncomputable def lpd6801aaec8r196:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpd6801aaec8r197:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpd6801aaec8r198:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpd6801aaec8r199:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.v 16))
private noncomputable def lpd6801aaec8r200:FQ.R:=.le (.mul (0) (.v 16)) (.v 14)
private noncomputable def lpd6801aaec8r201:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpd6801aaec8r202:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6))) (.mul (2) (.neg (.k 718)))
private noncomputable def lpd6801aaec8r203:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 922))
private noncomputable def lpd6801aaec8r204:FQ.R:=.le (.mul (4) (.add (.k 384) (.k 1))) (.add (.sub (.v 3) (.v 4)) (.v 7))
private noncomputable def lpd6801aaec8r205:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6))) (.mul (4) (.k 102))
private noncomputable def lpd6801aaec8r206:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpd6801aaec8r207:FQ.R:=.le (.mul (4) (.add (.k 102) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r208:FQ.R:=.le (.mul (2) (.add (.neg (.k 718)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul (2) (.v 4))) (.v 16)) (.mul (3) (.v 6)))
private noncomputable def lpd6801aaec8r209:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.v 16))
private noncomputable def lpd6801aaec8r210:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def lpd6801aaec8r211:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.v 15))
private noncomputable def lpd6801aaec8r212:FQ.R:=.le (.mul (-3) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r213:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpd6801aaec8r214:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpd6801aaec8r215:FQ.R:=.eq (.v 11) (.v 16)
private noncomputable def lpd6801aaec8r216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 16))
private noncomputable def lpd6801aaec8r217:FQ.R:=.le (.mul (-12) (.v 16)) (.v 14)
private noncomputable def lpd6801aaec8r218:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 686))
private noncomputable def lpd6801aaec8r219:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpd6801aaec8r220:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpd6801aaec8r221:FQ.R:=.le (.mul (4) (.add (.k 686) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd6801aaec8r222:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 768))
private noncomputable def lpd6801aaec8r223:FQ.R:=.le (.mul (4) (.add (.k 768) (.k 1))) (.add (.sub (.v 3) (.v 4)) (.v 7))
private noncomputable def lpd6801aaec8r224:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 342))
private noncomputable def lpd6801aaec8r225:FQ.R:=.le (.mul (4) (.add (.k 428) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r226:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 343))
private noncomputable def lpd6801aaec8r227:FQ.R:=.le (.mul (4) (.add (.k 429) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r228:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 344))
private noncomputable def lpd6801aaec8r229:FQ.R:=.le (.mul (16) (.add (.k 129) (.k 1))) (.v 16)
private noncomputable def lpd6801aaec8r230:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 347))
private noncomputable def lpd6801aaec8r231:FQ.R:=.le (.mul (16) (.add (.k 130) (.k 1))) (.v 16)
private noncomputable def lpd6801aaec8r232:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 702))
private noncomputable def lpd6801aaec8r233:FQ.R:=.le (.mul (4) (.add (.k 702) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd6801aaec8r234:FQ.R:=.le (.add (.sub (.v 3) (.v 4)) (.v 7)) (.mul (4) (.k 786))
private noncomputable def lpd6801aaec8r235:FQ.R:=.le (.mul (2) (.add (.k 699) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd6801aaec8r236:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul (2) (.k 2276))
private noncomputable def lpd6801aaec8r237:FQ.R:=.le (.mul (2) (.add (.k 2276) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def lpd6801aaec8r238:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 438))
private noncomputable def lpd6801aaec8r239:FQ.R:=.le (.mul (4) (.add (.k 438) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r240:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 351))
private noncomputable def lpd6801aaec8r241:FQ.R:=.le (.mul (4) (.add (.k 439) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r242:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 352))
private noncomputable def lpd6801aaec8r243:FQ.R:=.le (.mul (16) (.add (.k 132) (.k 1))) (.v 16)
private noncomputable def lpd6801aaec8r244:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 355))
private noncomputable def lpd6801aaec8r245:FQ.R:=.le (.mul (4) (.add (.k 355) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r246:FQ.R:=.le (.mul (4) (.add (.k 434) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r247:FQ.R:=.le (.mul (2) (.add (.neg (.k 349)) (.k 1))) (.sub (.sub (.v 4) (.v 11)) (.v 6))
private noncomputable def lpd6801aaec8r248:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.v 15))
private noncomputable def lpd6801aaec8r249:FQ.R:=.le (.mul (-12) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r250:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpd6801aaec8r251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r252:FQ.R:=.le (.v 9) (.k 6773)
private noncomputable def lpd6801aaec8r253:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpd6801aaec8r254:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r255:FQ.R:=.le (.add (.k 6773) (.k 1)) (.v 9)
private noncomputable def lpd6801aaec8r256:FQ.R:=.le (.v 16) (.mul (16) (.k 128))
private noncomputable def lpd6801aaec8r257:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpd6801aaec8r258:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpd6801aaec8r259:FQ.R:=.le (.mul (16) (.add (.k 128) (.k 1))) (.v 16)
private noncomputable def lpd6801aaec8r260:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6))) (.mul (4) (.k 430))
private noncomputable def lpd6801aaec8r261:FQ.R:=.le (.mul (4) (.add (.k 430) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul (2) (.v 6)))
private noncomputable def lpd6801aaec8r262:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r263:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd6801aaec8r264:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpd6801aaec8r265:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpd6801aaec8r266:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpd6801aaec8r267:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpd6801aaec8r268:FQ.R:=.le (.mul (7) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd6801aaec8r269:FQ.R:=.le (.mul (-9) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r270:FQ.R:=.le (.mul (8) (.v 15)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd6801aaec8r271:FQ.R:=.eq (.v 11) (.mul (2) (.v 15))
private noncomputable def lpd6801aaec8r272:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def lpd6801aaec8r273:FQ.R:=.eq (.v 11) (.mul (3) (.v 15))
private noncomputable def lpd6801aaec8r274:FQ.R:=.le (.mul (4) (.v 15)) (.v 11)
private noncomputable def lpd6801aaec8r275:FQ.R:=.le (.mul (4) (.v 15)) (.v 8)
private noncomputable def lpd6801aaec8r276:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 13)
private noncomputable def lpd6801aaec8r277:FQ.R:=.le (.v 17) (.v 16)
private noncomputable def lpd6801aaec8r278:FQ.R:=.le (.mul (-10) (.v 16)) (.v 14)
private noncomputable def lpd6801aaec8r279:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpd6801aaec8r280:FQ.R:=.le (.v 17) (.mul (2) (.v 16))
private noncomputable def lpd6801aaec8r281:FQ.R:=.le (.mul (2) (.v 16)) (.v 13)
private noncomputable def lpd6801aaec8r282:FQ.R:=.le (.v 17) (.mul (3) (.v 16))
private noncomputable def lpd6801aaec8r283:FQ.R:=.le (.mul (6) (.v 16)) (.v 14)
private noncomputable def lpd6801aaec8r284:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul (2) (.v 4)) (.mul (2) (.v 0)))
private noncomputable def lpd6801aaec8r285:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def lpd6801aaec8r286:FQ.R:=.le (.k 2048) (.v 17)
private noncomputable def lpd6801aaec8r287:FQ.R:=.eq (.v 11) (.v 17)
private noncomputable def lpd6801aaec8r288:FQ.R:=.le (.mul (4) (.v 17)) (.v 13)
private noncomputable def lpd6801aaec8r289:FQ.R:=.le (.mul (30) (.v 17)) (.v 14)
private noncomputable def lpd6801aaec8r290:FQ.R:=.le (.sub (.v 11) (.v 16)) (.v 8)
private noncomputable def lpd6801aaec8r291:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpd6801aaec8r292:FQ.R:=.le (.mul (2) (.v 16)) (.v 11)
private noncomputable def lpd6801aaec8r293:FQ.R:=.le (.add (.mul (-6) (.v 16)) (.mul (5) (.v 17))) (.v 14)
private noncomputable def lpd6801aaec8r294:FQ.R:=.le (.mul (4) (.v 11)) (.v 17)
private noncomputable def lpd6801aaec8r295:FQ.R:=.eq (.v 11) (.mul (3) (.v 16))
private noncomputable def lpd6801aaec8r296:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpd6801aaec8r297:FQ.R:=.le (.mul (4) (.v 16)) (.v 8)
@[reducible] private noncomputable def lpd6801aaec8c0:List FQ.C:=[⟨[lpd6801aaec8r0,lpd6801aaec8r1],[1,1]⟩,⟨[lpd6801aaec8r1,lpd6801aaec8r0],[1,1]⟩]
private theorem lpd6801aaec8k0:FQ.allOk 1 lpd6801aaec8c0=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c1:List FQ.C:=[⟨[lpd6801aaec8r2,lpd6801aaec8r3,lpd6801aaec8r4],[1,1,1]⟩,⟨[lpd6801aaec8r5,lpd6801aaec8r6,lpd6801aaec8r7],[1,1,1]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r9,lpd6801aaec8r10],[2,1,1]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r11,lpd6801aaec8r10],[2,1,1]⟩]
private theorem lpd6801aaec8k1:FQ.allOk 2 lpd6801aaec8c1=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c2:List FQ.C:=[⟨[lpd6801aaec8r12,lpd6801aaec8r13],[1,1]⟩]
private theorem lpd6801aaec8k2:FQ.allOk 3 lpd6801aaec8c2=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c3:List FQ.C:=[⟨[lpd6801aaec8r14,lpd6801aaec8r15,lpd6801aaec8r16,lpd6801aaec8r17,lpd6801aaec8r18],[4,1,4,4,10]⟩,⟨[lpd6801aaec8r2,lpd6801aaec8r19,lpd6801aaec8r20,lpd6801aaec8r21,lpd6801aaec8r22,lpd6801aaec8r23],[2,1,1,1,-3,1]⟩]
private theorem lpd6801aaec8k3:FQ.allOk 6 lpd6801aaec8c3=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c4:List FQ.C:=[⟨[lpd6801aaec8r24,lpd6801aaec8r25,lpd6801aaec8r26,lpd6801aaec8r27,lpd6801aaec8r28,lpd6801aaec8r29],[2,4,1,2,4,10]⟩,⟨[lpd6801aaec8r2,lpd6801aaec8r30,lpd6801aaec8r31,lpd6801aaec8r32,lpd6801aaec8r33,lpd6801aaec8r34,lpd6801aaec8r35],[12,6,-3,1,1,3,6]⟩,⟨[lpd6801aaec8r24,lpd6801aaec8r25,lpd6801aaec8r26,lpd6801aaec8r36,lpd6801aaec8r37,lpd6801aaec8r38],[2,4,1,2,4,10]⟩]
private theorem lpd6801aaec8k4:FQ.allOk 7 lpd6801aaec8c4=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c5:List FQ.C:=[⟨[lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r39,lpd6801aaec8r40,lpd6801aaec8r41,lpd6801aaec8r42,lpd6801aaec8r43,lpd6801aaec8r44,lpd6801aaec8r45,lpd6801aaec8r46],[1,51,43,2,2,1,1,4,1,1]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r47,lpd6801aaec8r48,lpd6801aaec8r40,lpd6801aaec8r49,lpd6801aaec8r42,lpd6801aaec8r50,lpd6801aaec8r51,lpd6801aaec8r52,lpd6801aaec8r53],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r47,lpd6801aaec8r48,lpd6801aaec8r40,lpd6801aaec8r49,lpd6801aaec8r42,lpd6801aaec8r50,lpd6801aaec8r51,lpd6801aaec8r52,lpd6801aaec8r54],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[lpd6801aaec8r2,lpd6801aaec8r19,lpd6801aaec8r39,lpd6801aaec8r40,lpd6801aaec8r55,lpd6801aaec8r56,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r59,lpd6801aaec8r60],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r61,lpd6801aaec8r62,lpd6801aaec8r63,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r64,lpd6801aaec8r65,lpd6801aaec8r66],[15,15,15,5,16,12,-2,6,2,10]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r47,lpd6801aaec8r48,lpd6801aaec8r67,lpd6801aaec8r68,lpd6801aaec8r69,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r70,lpd6801aaec8r71],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lpd6801aaec8r2,lpd6801aaec8r19,lpd6801aaec8r39,lpd6801aaec8r40,lpd6801aaec8r55,lpd6801aaec8r56,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r72,lpd6801aaec8r73],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r48,lpd6801aaec8r74,lpd6801aaec8r75,lpd6801aaec8r69,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r76,lpd6801aaec8r77],[16,12,12,12,4,12,8,-3,10,12]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r47,lpd6801aaec8r48,lpd6801aaec8r67,lpd6801aaec8r68,lpd6801aaec8r69,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r78,lpd6801aaec8r79],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lpd6801aaec8r2,lpd6801aaec8r19,lpd6801aaec8r39,lpd6801aaec8r40,lpd6801aaec8r55,lpd6801aaec8r80,lpd6801aaec8r81,lpd6801aaec8r82,lpd6801aaec8r83],[25,15,15,15,5,6,-1,26,4]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r48,lpd6801aaec8r74,lpd6801aaec8r75,lpd6801aaec8r69,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r84,lpd6801aaec8r85],[12,9,9,9,3,9,6,-1,5,9]⟩,⟨[lpd6801aaec8r8,lpd6801aaec8r47,lpd6801aaec8r48,lpd6801aaec8r67,lpd6801aaec8r68,lpd6801aaec8r69,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r86,lpd6801aaec8r87],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[lpd6801aaec8r2,lpd6801aaec8r19,lpd6801aaec8r39,lpd6801aaec8r40,lpd6801aaec8r55,lpd6801aaec8r56,lpd6801aaec8r57,lpd6801aaec8r58,lpd6801aaec8r88,lpd6801aaec8r89],[25,15,15,15,5,13,6,-1,13,4]⟩]
private theorem lpd6801aaec8k5:FQ.allOk 9 lpd6801aaec8c5=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c6:List FQ.C:=[⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r95,lpd6801aaec8r96,lpd6801aaec8r97,lpd6801aaec8r98,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r101,lpd6801aaec8r102,lpd6801aaec8r103],[4,48000000000,5847975804,77029736632,75900649356,7069624412,160000000040,4526941192,6778275532,111736586784,800,422414099,48263401216,125293138648,6270389903,2087228836]⟩]
private theorem lpd6801aaec8k6:FQ.allOk 15 lpd6801aaec8c6=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c7:List FQ.C:=[⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r8,lpd6801aaec8r104,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r106,lpd6801aaec8r107,lpd6801aaec8r108,lpd6801aaec8r109,lpd6801aaec8r110,lpd6801aaec8r111,lpd6801aaec8r112,lpd6801aaec8r113],[1,12000000000,26909310535,200,1767406103,40000000010,1131735298,1694568883,100,19999998300,11323285962,100,19999998500,-2093377563,1461993951,521807209]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r114,lpd6801aaec8r115,lpd6801aaec8r107,lpd6801aaec8r116,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r118,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r122],[4,48000000000,5847975804,7069624412,160000000040,2832372309,33987927124,29042106334,10803550905,70775883,57891227171,22108766829,11305216724,90943401211,5918751687,2087228836,1694568883]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r118,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r123,lpd6801aaec8r122],[4,48000000000,5847975804,52343930269,7069624412,160000000040,51700003638,3847272295,11855427567,80023726728,20220518623,22634705960,92831649417,9695248099,2087228836,944124103,1694568883]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r48,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r123,lpd6801aaec8r126],[12,144000000000,17543927412,60562727036,52753196732,21208873236,480000000120,203712356040,19713102076,621724520,45554557705,165926724132,187317983452,63098485117,6261686508,4526941192,271616473920]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r8,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r115,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r129,lpd6801aaec8r130],[4,48000000000,5847975804,101856178420,12595209836,66347073200,7069624412,160000000040,80023726728,62646569324,95048395,135808236560,5943024199,2087228836,55868293792,2263470596,22634705960]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r48,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r132],[4,48000000000,5847975804,123688628512,76386569324,10039496124,34754314808,7069624412,160000000040,22634705960,62646569324,95048395,135808236560,5943024199,2087228836,55868293792,2263470596]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r133,lpd6801aaec8r134],[20,240000000000,29239879020,113054870160,50316144260,35348122060,800000000200,163371010420,33891377660,173534246760,475241975,399999970000,125952102360,29715120995,10436144180,2509874031,8807478949]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r135,lpd6801aaec8r136],[4,48000000000,5847975804,62860637890,10039496124,38995540530,7069624412,160000000040,55570442066,95048395,7076127258,67904118680,5943024199,2087228836,48792166534,33952058940,2263470596]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r137],[12,144000000000,17543927412,75408383870,30118488372,150938680530,21208873236,480000000120,45269411920,98807208318,285145185,89132499654,135808238160,17829072597,6261686508,78472381722,1131735298]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r138],[12,144000000000,17543927412,105526872242,15130442370,21208873236,480000000120,22634705960,20334826596,74002059684,285145185,30118488372,224940737814,181077650080,17829072597,6261686508,565867649]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r115,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r117,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r139,lpd6801aaec8r130],[4,48000000000,5847975804,170538818640,12595209836,7069624412,160000000040,80023726728,62646569324,95048395,102634699960,33173536600,5943024199,2087228836,55868293792,2263470596,22634705960]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r132],[4,48000000000,5847975804,85495343850,10039496124,7069624412,160000000040,22634705960,27892254516,95048395,34754314808,62860637090,72947599470,5943024199,2087228836,21113978984,2263470596]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r135,lpd6801aaec8r140,lpd6801aaec8r136],[20,240000000000,29239879020,226457598365,35348122060,800000000200,33891377660,85238387740,475241975,355852040490,44147929510,245175183270,29715120995,10436144180,94464073770,2509874031,8807478949]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r137],[12,144000000000,17543927412,75408383870,30118488372,15130442370,21208873236,480000000120,45269411920,20334826596,74002059684,285145185,224940737814,135808238160,17829072597,6261686508,1131735298]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r115,lpd6801aaec8r107,lpd6801aaec8r108,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r141,lpd6801aaec8r130],[4,48000000000,5847975804,67904118680,7069624412,160000000040,6778275532,32697934812,47302059188,12595209836,95048395,79999994000,45269412720,5943024199,2087228836,2263470596,22634705960]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r138],[12,144000000000,17543927412,75408383870,30118488372,15130442370,21208873236,480000000120,22634705960,20334826596,74002059684,285145185,224940737814,181077650080,17829072597,6261686508,565867649]⟩]
private theorem lpd6801aaec8k7:FQ.allOk 16 lpd6801aaec8c7=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c8:List FQ.C:=[⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r8,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r140,lpd6801aaec8r142],[4,48000000000,5847975804,16952297542,12595209836,22658438688,7069624412,160000000040,6778275532,34706849352,95048395,79999994000,45269412720,5943024199,2087228836,1131735298,1131735298]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r115,lpd6801aaec8r96,lpd6801aaec8r108,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r143,lpd6801aaec8r130],[12,144000000000,17543927412,316885888240,21208873236,480000000120,211267336636,76172502358,15150923548,285145185,104191743840,135808238160,17829072597,6261686508,55837675762,1131735298,45269411920]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r144],[12,144000000000,17543927412,75408383870,30118488372,15130442370,21208873236,480000000120,22634705960,20334826596,74002059684,285145185,224940737814,181077650080,17829072597,6261686508,565867649]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r48,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r135,lpd6801aaec8r145],[4,48000000000,5847975804,57912085612,10039497724,7069624412,160000000040,26614399260,95048395,10039496124,36032170064,67904118680,5943024199,2087228836,19836123728,33952058940,2263470596]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r115,lpd6801aaec8r96,lpd6801aaec8r108,lpd6801aaec8r99,lpd6801aaec8r117,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r139,lpd6801aaec8r130],[4,48000000000,5847975804,170538818640,7069624412,160000000040,67428516892,56348964406,12595209836,95048395,102634699960,33173536600,5943024199,2087228836,49570688874,2263470596,22634705960]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r132],[4,48000000000,5847975804,168482439444,145895198940,7069624412,160000000040,22634705960,27892254516,95048395,10039496124,34754314808,135808236560,5943024199,2087228836,21113978984,2263470596]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r133,lpd6801aaec8r134],[20,240000000000,29239879020,289323116780,352536493240,35348122060,800000000200,163371010420,33891377660,274166535280,475241975,450316114260,125952102360,29715120995,10436144180,2509874031,8807478949]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r146,lpd6801aaec8r136],[44,528000000000,64327733844,483907114504,43052459500,77765868532,1760000000440,74561030852,382297462888,1045532345,42530339484,880260994008,679041187600,65373266189,22959517196,6790411788,18107764768]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r137],[12,144000000000,17543927412,256465552772,301877361060,21208873236,480000000120,45269411920,20334826596,104262944424,285145185,30118488372,240071180184,135808238160,17829072597,6261686508,1131735298]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r138],[12,144000000000,17543927412,120657314612,30260884740,21208873236,480000000120,22634705960,20334826596,104262944424,285145185,30118488372,240071180184,181077650080,17829072597,6261686508,565867649]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r115,lpd6801aaec8r96,lpd6801aaec8r108,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r141,lpd6801aaec8r130],[4,48000000000,5847975804,113173531400,7069624412,160000000040,77967347532,21618383126,12595209836,95048395,34730581280,45269412720,5943024199,2087228836,14840107594,2263470596,22634705960]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r146,lpd6801aaec8r136],[44,528000000000,64327733844,419850545270,42530339484,21526229750,77765868532,1760000000440,74561030852,339245003388,1045532345,858734764258,679041187600,65373266189,22959517196,6790411788,18107764768]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r146,lpd6801aaec8r142],[44,528000000000,64327733844,419850545270,42530339484,21526229750,77765868532,1760000000440,74561030852,339245003388,1045532345,858734764258,679041187600,65373266189,22959517196,6790411788,18107764768]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r115,lpd6801aaec8r107,lpd6801aaec8r108,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r143,lpd6801aaec8r130],[12,144000000000,17543927412,181077650080,21208873236,480000000120,20334826596,75459098476,119271471604,15150923548,285145185,239999982000,135808238160,17829072597,6261686508,1131735298,45269411920]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r139,lpd6801aaec8r130],[4,48000000000,5847975804,90515091912,12595209836,7069624412,160000000040,6778275532,34754314808,95048395,80023726728,22610973232,113197263328,5943024199,2087228836,2263470596,22634705960]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r147,lpd6801aaec8r136],[20,240000000000,29239879020,161518924220,50197480620,25217403950,35348122060,800000000200,33891377660,123336766140,475241975,374901229690,339520593400,29715120995,10436144180,3395205894,7922147086]⟩]
private theorem lpd6801aaec8k8:FQ.allOk 16 lpd6801aaec8c8=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c9:List FQ.C:=[⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r125,lpd6801aaec8r96,lpd6801aaec8r99,lpd6801aaec8r100,lpd6801aaec8r110,lpd6801aaec8r117,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r128,lpd6801aaec8r132],[4,48000000000,5847975804,95534839974,7069624412,160000000040,22634705960,27892254516,95048395,10039496124,34754314808,62860637090,72947599470,5943024199,2087228836,21113978984,2263470596]⟩,⟨[lpd6801aaec8r90,lpd6801aaec8r91,lpd6801aaec8r92,lpd6801aaec8r127,lpd6801aaec8r131,lpd6801aaec8r124,lpd6801aaec8r19,lpd6801aaec8r94,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r99,lpd6801aaec8r110,lpd6801aaec8r119,lpd6801aaec8r120,lpd6801aaec8r121,lpd6801aaec8r147,lpd6801aaec8r142],[20,240000000000,29239879020,161518924220,50197480620,25217403950,35348122060,800000000200,33891377660,123336766140,475241975,374901229690,339520593400,29715120995,10436144180,3395205894,7922147086]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r97,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r153,lpd6801aaec8r154,lpd6801aaec8r155],[12,144000000000,17543927412,375879412104,187032288476,104120544856,21208874036,800,480000000120,13580823576,20334826596,375879415944,495044329815,493732530952,112781023895,6261686508,375879416744]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r97,lpd6801aaec8r156,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r158,lpd6801aaec8r159,lpd6801aaec8r160,lpd6801aaec8r161],[12,17543927412,218146842752,562911705220,21208874036,800,480000000120,13580823576,20334826596,375879415944,144000000000,6383889176,104120544856,114026302536,261853114208,6280132889,6261686508]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r162,lpd6801aaec8r163,lpd6801aaec8r164,lpd6801aaec8r165,lpd6801aaec8r166,lpd6801aaec8r167,lpd6801aaec8r168],[3,36000000000,114697791251,5302218509,200,120000000030,3395205894,5083706649,588,1160,-6280132889,64506575634,4385981853,1565421627,119999989040,93969853986,93969854186]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r157,lpd6801aaec8r163,lpd6801aaec8r169,lpd6801aaec8r170,lpd6801aaec8r171,lpd6801aaec8r172],[3,36000000000,4385981853,114697791251,5302218509,200,120000000030,3395205894,5083706649,26030135054,119999989040,1160,64506575634,-29747679546,1565421627,93969854186,112710585295]⟩]
private theorem lpd6801aaec8k9:FQ.allOk 16 lpd6801aaec8c9=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c10:List FQ.C:=[⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r173,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r153,lpd6801aaec8r154,lpd6801aaec8r175],[20,240000000000,29239879020,626465686840,388772517196,77052037736,160641262308,125293140248,800000000200,22634705960,33891377660,270016443784,298827379008,167284903723,321714995928,31351949515,10436144180,375879416744]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r162,lpd6801aaec8r176,lpd6801aaec8r177,lpd6801aaec8r178,lpd6801aaec8r179,lpd6801aaec8r180],[3,36000000000,93969853026,20727935905,5302218309,120000000030,3395205894,5083706649,26030136214,119999990200,60793989375,123433132738,-6280133289,200,4385981853,42598945240,1565421627,46984927093]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r162,lpd6801aaec8r176,lpd6801aaec8r181,lpd6801aaec8r182,lpd6801aaec8r183,lpd6801aaec8r180],[3,36000000000,93969853026,20727935905,5302218309,120000000030,3395205894,5083706649,26030136214,119999990200,35104399004,123433132738,-6280133289,200,46984927093,4385981853,1565421627,46984927093]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r162,lpd6801aaec8r176,lpd6801aaec8r177,lpd6801aaec8r184,lpd6801aaec8r185,lpd6801aaec8r180],[3,36000000000,93969853026,20727935905,5302218309,120000000030,3395205894,5083706649,26030136214,119999990200,642844927,123433132738,-6280133289,200,4385981853,42598945240,1565421627,46984927093]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r156,lpd6801aaec8r151,lpd6801aaec8r162,lpd6801aaec8r176,lpd6801aaec8r177,lpd6801aaec8r186,lpd6801aaec8r187,lpd6801aaec8r180,lpd6801aaec8r188],[3,93969853026,20727935905,5302218309,120000000030,3395205894,5083706649,26030136214,119999990200,36000000000,25684894126,-6280133289,200,4385981853,20345784318,1565421627,46984927093,34771837105]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r8,lpd6801aaec8r104,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r116,lpd6801aaec8r108,lpd6801aaec8r151,lpd6801aaec8r162,lpd6801aaec8r186,lpd6801aaec8r187,lpd6801aaec8r180,lpd6801aaec8r189,lpd6801aaec8r190,lpd6801aaec8r191,lpd6801aaec8r192],[1,6909312035,200,1767406103,40000000010,1131735298,1694568883,160,31323284342,10433012958,-2093377563,6781928106,521807209,80,1461993951,2609035965,-12000000000,39999997000]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r162,lpd6801aaec8r186,lpd6801aaec8r187,lpd6801aaec8r189,lpd6801aaec8r190,lpd6801aaec8r191,lpd6801aaec8r166,lpd6801aaec8r167,lpd6801aaec8r168],[3,114697791251,5302218509,200,120000000030,3395205894,5083706649,31299038874,1160,-6280132889,20345784318,1565421627,4385981853,7827108135,-36000000000,119999989040,93969853986,93969854186]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r195,lpd6801aaec8r196,lpd6801aaec8r197,lpd6801aaec8r198,lpd6801aaec8r199,lpd6801aaec8r113,lpd6801aaec8r200],[8,96000000000,174121080942,72921340927,167069636412,320000000080,9053882384,13556551064,10595347957,87060541751,86942253324,155033936066,76465193794,65869844237,-163525735545,34045841371,11695951608,4174457672]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r152,lpd6801aaec8r157,lpd6801aaec8r201,lpd6801aaec8r169,lpd6801aaec8r170,lpd6801aaec8r202,lpd6801aaec8r203],[24,288000000000,35087854824,917582330008,42417748072,1600,960000000240,27161647152,40669653192,208241080432,959999912320,160210906698,9280,-338131755885,-12560265778,12523373016,338131755885,262636434167]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r8,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r97,lpd6801aaec8r152,lpd6801aaec8r157,lpd6801aaec8r201,lpd6801aaec8r169,lpd6801aaec8r170,lpd6801aaec8r204,lpd6801aaec8r205],[9,108000000000,13157945559,422183778915,78090405162,15906655527,600,360000000090,10185617682,15251119947,281909561958,88389835656,3480,-140954781279,4726815548,4696264881,37747660859,140954781279]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r174,lpd6801aaec8r152,lpd6801aaec8r206,lpd6801aaec8r201,lpd6801aaec8r169,lpd6801aaec8r170,lpd6801aaec8r207],[4,48000000000,5847975804,100660427144,52269957564,57399839424,160000000040,4526941192,6778275532,34706847752,9009343764,50330214212,64449478642,25165107506,-75229123077,10489175990,2087228836,266198641]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r206,lpd6801aaec8r201,lpd6801aaec8r169,lpd6801aaec8r170,lpd6801aaec8r208],[12,144000000000,17543927412,319999968960,138791185164,181208862036,480000000120,13580823576,20334826596,104120543256,159999986400,5787847811,205893291560,79999994400,-231959797048,33719863911,6261686508,8040183752]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r97,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r195,lpd6801aaec8r196,lpd6801aaec8r198,lpd6801aaec8r209,lpd6801aaec8r113,lpd6801aaec8r210],[20,240000000000,501172546592,263479376948,285934402556,800000000200,22634705960,33891377660,173534238760,48241102512,250586276496,92123982332,321714995928,125293140248,-375879416744,52179681309,29239879020,10436144180]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r152,lpd6801aaec8r206,lpd6801aaec8r201,lpd6801aaec8r211,lpd6801aaec8r212],[20,240000000000,29239879020,549413649104,311720479460,237693300044,48241102512,800000000200,22634705960,33891377660,270016443784,298827379008,268277823,321714995928,77052037736,-375879416744,52179681309,10436144180]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r192,lpd6801aaec8r1],[4,48000000000,55421674856,15225535994,7069624412,160000000040,2832372309,36115816606,107133898,58566245788,135662601488,123068987336,-24703811211,5847975804,2087228836,1694568883,123884171394,29232584971]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r218,lpd6801aaec8r192,lpd6801aaec8r219],[4,48000000000,6327221500,5784294964,7069624412,160000000040,34227568400,15213119546,96331209908,271616472320,243916872520,-47362789683,5847975804,2087228836,4526941192,11329489236,125772419600,81229935080]⟩]
private theorem lpd6801aaec8k10:FQ.allOk 17 lpd6801aaec8c10=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c11:List FQ.C:=[⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r48,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r221,lpd6801aaec8r222],[9,108000000000,237753677472,267041261619,167505013059,15906654927,360000000090,10185617682,83802440688,33970263924,28293968766,93933445218,114226608738,-28430297885,13157945559,4696264881,15251119947,13395850217]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r221,lpd6801aaec8r223,lpd6801aaec8r224],[72,864000000000,1189919388792,1340040104472,127253239416,2880000000720,81484941456,670419525504,449789619138,493393011747,217385038506,735785362158,-197771131789,105263564472,37570119048,122008959576,11518203428,267041261619]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r225,lpd6801aaec8r226,lpd6801aaec8r192],[36,432000000000,516591823250,126063440793,63626619708,1440000000360,25491350781,325042349454,481419604110,1083933589446,1016267670060,-206948064058,52631782236,18785059524,15251119947,61544947364,75484876582,988894101753]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r227,lpd6801aaec8r228,lpd6801aaec8r192],[36,432000000000,516591823250,126063440793,63626619708,1440000000360,25491350781,325042349454,481419604110,1083933589446,1016267670060,-206948064058,52631782236,18785059524,15251119947,61544947364,75484876582,988894101753]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r229,lpd6801aaec8r230,lpd6801aaec8r192],[12,144000000000,90137344598,42021146931,21208873236,480000000120,8497116927,108347449818,160473201370,361311196482,338755890020,-74111433633,17543927412,6261686508,5083706649,30772473682,45676607982,329631367251]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r231,lpd6801aaec8r232,lpd6801aaec8r192],[468,5616000000000,4964241539660,1489061861588,827146056204,18720000004680,243689805240,4167085372960,8021554156036,20082016609920,18140842394600,-3591927950991,684213169068,244205773812,285962314224,480256025602,350791019652,14552913223040]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r157,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r233,lpd6801aaec8r234],[9,108000000000,405258690531,267041261619,15906654927,360000000090,10185617682,83802440688,167505013059,33970263924,28293968766,93933445218,114226608738,-28430297885,13157945559,4696264881,15251119947,13395850217]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r235,lpd6801aaec8r236,lpd6801aaec8r192],[36,432000000000,270412033794,126063440793,63626619708,1440000000360,25491350781,325042349454,481419604110,1220963413392,1290327317952,-252624672040,52631782236,18785059524,15251119947,395221132456,121161484564,988894101753]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r107,lpd6801aaec8r193,lpd6801aaec8r157,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r233,lpd6801aaec8r237,lpd6801aaec8r238],[24,288000000000,3254008277982,42417746472,960000000240,27161647152,727424900715,465948142073,689155001729,164448302802,764726265545,844949210676,-165871614478,35087854824,12523373016,40669653192,207282583339,603234797723]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r239,lpd6801aaec8r240,lpd6801aaec8r192],[36,432000000000,516591823250,126063440793,63626619708,1440000000360,25491350781,325042349454,481419604110,1083933589446,1016267670060,-206948064058,52631782236,18785059524,15251119947,61544947364,75484876582,988894101753]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r241,lpd6801aaec8r242,lpd6801aaec8r192],[36,432000000000,516591823250,126063440793,63626619708,1440000000360,25491350781,325042349454,481419604110,1083933589446,1016267670060,-206948064058,52631782236,18785059524,15251119947,61544947364,75484876582,988894101753]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r243,lpd6801aaec8r244],[32,384000000000,533371912040,112056391816,56556995296,1280000000320,22658978472,288926532848,354677122042,853619401535,219754244834,976600454998,-197630489688,46783806432,16697830688,13556551064,8808514874,11927165535]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r157,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r245],[4,48000000000,85082795419,13212772311,7069624412,160000000040,2832372309,36115816606,14007048977,43233575896,105050828653,30772473682,123176121234,-24703811211,5847975804,2087228836,1694568883,160700847]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r114,lpd6801aaec8r193,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r122,lpd6801aaec8r246,lpd6801aaec8r247,lpd6801aaec8r192],[36,432000000000,516591823250,126063440793,63626619708,1440000000360,25491350781,325042349454,481419604110,1159418466028,1016267670060,-206948064058,52631782236,18785059524,15251119947,61544947364,150969753164,988894101753]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r48,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r201,lpd6801aaec8r163,lpd6801aaec8r248,lpd6801aaec8r113,lpd6801aaec8r249,lpd6801aaec8r128,lpd6801aaec8r250,lpd6801aaec8r251,lpd6801aaec8r252],[20,240000000000,9335851225236,5124125588916,35348122060,800000000200,313232846620,760455151650,3132328488600,3132328478200,6694700793960,-1263398279295,29239879020,10436144180,279341468960,1879397087720,125293139048,227951572136]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r194,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r128,lpd6801aaec8r253,lpd6801aaec8r254,lpd6801aaec8r192,lpd6801aaec8r1],[36,432000000000,628070200336,63626619708,1440000000360,563819123916,1109840154,55784516072,278922561640,1108785966600,-222552753507,52631782236,18785059524,502814644128,535926860120,20371235364,904073031880,718425665452]⟩]
private theorem lpd6801aaec8k11:FQ.allOk 17 lpd6801aaec8c11=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c12:List FQ.C:=[⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r128,lpd6801aaec8r255,lpd6801aaec8r256,lpd6801aaec8r192,lpd6801aaec8r219],[12,144000000000,313232841980,187939707972,21208873236,480000000120,187939707972,62646570124,2400,7440026840,-6280133289,17543927412,6261686508,167604881376,13580823576,44899465202,479999964000,270851452392]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r105,lpd6801aaec8r151,lpd6801aaec8r201,lpd6801aaec8r220,lpd6801aaec8r163,lpd6801aaec8r248,lpd6801aaec8r113,lpd6801aaec8r249,lpd6801aaec8r251,lpd6801aaec8r166,lpd6801aaec8r257,lpd6801aaec8r167],[12,144000000000,375879412104,42238096420,21208873236,480000000120,20334826596,369946718,55784509832,215831964088,369595322200,-74184251169,17543927412,6261686508,6790411788,-425565988772,-12119608048,375879415944]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r48,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r128,lpd6801aaec8r258,lpd6801aaec8r254,lpd6801aaec8r259,lpd6801aaec8r260],[16,192000000000,285834008896,629966950656,28278497648,640000000160,250586277296,213751849284,231458490224,771538768616,-203441712023,23391903216,8348915344,223473175168,335062467576,9053882384,348924519394,418117508524]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r48,lpd6801aaec8r131,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r198,lpd6801aaec8r220,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r128,lpd6801aaec8r253,lpd6801aaec8r254,lpd6801aaec8r261],[5,60000000000,19716215697,95969075483,83419705328,8837030515,200000000050,78308211655,23181887977,11313485250,153874735344,-30863861314,7309969755,2609036045,69835367240,78493184214,2829338245,184973359]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r194,lpd6801aaec8r214,lpd6801aaec8r198,lpd6801aaec8r215,lpd6801aaec8r216,lpd6801aaec8r113,lpd6801aaec8r217,lpd6801aaec8r128,lpd6801aaec8r262,lpd6801aaec8r263,lpd6801aaec8r192],[12,144000000000,595050724576,52131472212,21208873236,480000000120,187939707972,369946718,175820099924,407424709680,369595322200,-74184251169,17543927412,6261686508,167604881376,41124980292,6790411788,656933180052]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r48,lpd6801aaec8r131,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r96,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r264,lpd6801aaec8r201,lpd6801aaec8r163,lpd6801aaec8r248,lpd6801aaec8r113,lpd6801aaec8r249,lpd6801aaec8r128,lpd6801aaec8r265,lpd6801aaec8r266],[4,48000000000,191164609260,79013286948,7069624412,160000000040,62646569324,15213119546,272151310312,136343073272,351640199048,243916872520,-47362789683,5847975804,2087228836,55868293792,80023726728,4526941192]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r267,lpd6801aaec8r96,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r264,lpd6801aaec8r201,lpd6801aaec8r220,lpd6801aaec8r163,lpd6801aaec8r268,lpd6801aaec8r269],[12,144000000000,17543927412,540344920708,356055015492,21208873236,480000000120,13580823576,20334826596,111736587584,7891212119,223340017412,45293685232,37725291688,125244593624,152302144984,33441780441,6261686508]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r48,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r267,lpd6801aaec8r96,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r157,lpd6801aaec8r264,lpd6801aaec8r201,lpd6801aaec8r220,lpd6801aaec8r163,lpd6801aaec8r161,lpd6801aaec8r270],[12,144000000000,17543927412,540344920708,356055015492,21208873236,480000000120,13580823576,20334826596,111736587584,3762873512,223340017412,45293685232,37725291688,125244593624,152302144984,6261686508,33441780441]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r264,lpd6801aaec8r206,lpd6801aaec8r201,lpd6801aaec8r220,lpd6801aaec8r271,lpd6801aaec8r191,lpd6801aaec8r272],[14,20467915314,404345928754,335362781780,54050974124,560000000140,15844294172,23723964362,73232864620,170586283296,332492986322,19526407693,14653644341,-126660704558,82699774335,-198396353596,-168000000000,7305300926]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r174,lpd6801aaec8r156,lpd6801aaec8r151,lpd6801aaec8r264,lpd6801aaec8r206,lpd6801aaec8r201,lpd6801aaec8r220,lpd6801aaec8r273,lpd6801aaec8r272],[14,20467915314,404345928754,335362781780,54050974124,560000000140,15844294172,23723964362,73232864620,170586283296,168000000000,362889339918,19526407693,14653644341,-126660704558,82699774335,-198396353596,7305300926]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r149,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r174,lpd6801aaec8r151,lpd6801aaec8r264,lpd6801aaec8r206,lpd6801aaec8r201,lpd6801aaec8r220,lpd6801aaec8r274,lpd6801aaec8r275,lpd6801aaec8r272],[14,20467915314,404345928754,335362781780,54050974124,560000000140,15844294172,23723964362,73232864620,170586283296,729285693514,19526407693,14653644341,-126660704558,82699774335,30396353596,168000000000,7305300926]⟩]
private theorem lpd6801aaec8k12:FQ.allOk 17 lpd6801aaec8c12=true:=by decide +kernel
@[reducible] private noncomputable def lpd6801aaec8c13:List FQ.C:=[⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r195,lpd6801aaec8r176,lpd6801aaec8r276,lpd6801aaec8r277,lpd6801aaec8r278,lpd6801aaec8r279],[10,120000000000,313232843420,194386258598,38526018868,28140949845,10466888815,400000000100,11317352980,16945688830,135008221892,149413689504,61691849971,160857497964,52179681309,14619939510,32364987583,5218072090,46984927093]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r195,lpd6801aaec8r176,lpd6801aaec8r280,lpd6801aaec8r281,lpd6801aaec8r210,lpd6801aaec8r279],[10,120000000000,313232843420,194386258598,38526018868,28140949845,10466888815,400000000100,11317352980,16945688830,135008221892,149413689504,85691378618,160857497964,52179681309,46984927093,14619939510,5218072090,46984927093]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r213,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r107,lpd6801aaec8r193,lpd6801aaec8r194,lpd6801aaec8r195,lpd6801aaec8r176,lpd6801aaec8r276,lpd6801aaec8r282,lpd6801aaec8r283,lpd6801aaec8r279],[10,120000000000,313232843420,194386258598,38526018868,28140949845,10466888815,400000000100,11317352980,16945688830,135008221892,149413689504,80451028245,160857497964,52179681309,14619939510,32364987583,5218072090,46984927093]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r91,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r105,lpd6801aaec8r284,lpd6801aaec8r116,lpd6801aaec8r108,lpd6801aaec8r285,lpd6801aaec8r286,lpd6801aaec8r162,lpd6801aaec8r287,lpd6801aaec8r288,lpd6801aaec8r289,lpd6801aaec8r192],[3,36000000000,20727935905,5302218509,200,120000000030,3395205894,5083706649,340,480,93969853026,340,588,-6280132889,64506575634,4385981853,1565421627,119999990200]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r93,lpd6801aaec8r8,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r107,lpd6801aaec8r96,lpd6801aaec8r193,lpd6801aaec8r108,lpd6801aaec8r290,lpd6801aaec8r194,lpd6801aaec8r176,lpd6801aaec8r291,lpd6801aaec8r276,lpd6801aaec8r292,lpd6801aaec8r293,lpd6801aaec8r279],[6,168852347832,112603502058,16884569907,6280133289,240000000060,6790411788,144596636556,10167413298,97704719904,19087358220,72000000000,177235553850,26288107079,6011150312,8771963706,138396288540,3130843254,24426179976]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r93,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r114,lpd6801aaec8r96,lpd6801aaec8r97,lpd6801aaec8r193,lpd6801aaec8r108,lpd6801aaec8r194,lpd6801aaec8r162,lpd6801aaec8r291,lpd6801aaec8r293,lpd6801aaec8r189,lpd6801aaec8r294,lpd6801aaec8r295,lpd6801aaec8r296],[429,5114655879051,1527622092439,769404874252,17160000004290,293163231429,192351211413,726970050807,3276013491891,192351211413,8130681892254,2237209716456,-898059003127,5307007256344,223855292661,627195404979,1119276463305,-1193447157474,1716000000000]⟩,⟨[lpd6801aaec8r148,lpd6801aaec8r93,lpd6801aaec8r19,lpd6801aaec8r150,lpd6801aaec8r112,lpd6801aaec8r95,lpd6801aaec8r114,lpd6801aaec8r96,lpd6801aaec8r97,lpd6801aaec8r193,lpd6801aaec8r108,lpd6801aaec8r290,lpd6801aaec8r194,lpd6801aaec8r162,lpd6801aaec8r291,lpd6801aaec8r293,lpd6801aaec8r189,lpd6801aaec8r294,lpd6801aaec8r297],[429,5114655879051,1527622092439,769404874252,17160000004290,293163231429,192351211413,726970050807,3276013491891,192351211413,8130681892254,2238552842526,8056104031404,-898059003127,5307007256344,223855292661,627195404979,1119276463305,2909447157474]⟩]
private theorem lpd6801aaec8k13:FQ.allOk 18 lpd6801aaec8c13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x411tr11 {P:ℤ} (hp0:2048≤P):Rules53 .f P ⟨38232596897,40000003000,-39999997000,2093377763,29229907099,-31323284462,2093377563,0,12000000000,120,1131735298,1694568883,-21502191878,40000000010,1461993951,0,521807209⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -H ∨ 0≤4*(k-r+w):=by simpa using splitMultiple53 hb0 (by omega) (-1)
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 0 ζ h.q.hc h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 h.oddLimit un ue yn ezr t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f9 lpd6801aaec8k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so hmin az hz.hw t0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd6801aaec8k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 1 ζ h.q.hc h.q.hL h.b0 h.cz h.pay.floor re un ur hmin ezr erz az hz.hw t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd6801aaec8k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 2 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz un hmin ez ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 ut hmin ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz re ut hmin erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut hmin erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz ut hmin ezr erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut hmin ezr erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ez ezr hz.hw t0 y0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz re ut hmin erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut hmin ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 12 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un hmin ezr erz hz.hw t0 y0 d1x2 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ez ezr hz.hw t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 14 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 re un ue hmin ezr hz.hw t0 y0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut hmin ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 12 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un hmin ezr erz hz.hw t0 y0 d1x2 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 1 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz re ut ue hmin ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut hmin ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 12 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 un hmin ezr erz hz.hw t0 y0 d1x2 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ut hmin ez ezr erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 4 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz re ut ue hmin erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut hmin ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr erz t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.pole.1 un hmin ez ezr hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un hmin ez ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un hmin ez ezr hz.hw t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 10 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz re ut ue hmin ezr erz t0 y0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut hmin ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 13 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 re un ue hmin ezr hz.hw t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit ut hmin ez ezr erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 un hmin ezr erz hz.hw t0 y0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut hmin ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 14 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.pay.pole.1 re un ue hmin ezr hz.hw t0 y0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 0 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz h.limit ut hmin ez ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd6801aaec8k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd6801aaec8k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 1 ζ h.q.hc h.q.hL h.q.he.1 h.b0 h.cz re ut ue hmin ezr erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.b0 h.cz h.limit ut hmin ezr erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.pole.1 un hmin ezr hz.hw t0 y0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k7 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.b0 h.cz h.limit h.pay.pole.1 un hmin ezr hz.hw t0 y0 d2x0
  ·have tf:4*(k-r+w)≤ -H:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f15 lpd6801aaec8k6 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uv uk hmin ez kwz tf y0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hmin hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hmin hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hmin ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg hs lmu wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk hs lmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk hs wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg hs lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hmin hg hk hs lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 3 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 h.oddLimit ur ue yn hmin hk g0x0 wax0 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact False.elim (FQ.f2 lpd6801aaec8k1 0 h.q.he.2 vr d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin ie hk g0x0 wax0 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 4 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut av ue cm hmin hs rv lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 4 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv cm hmin hk hs lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f2 lpd6801aaec8k1 1 hmin g0x0 d2x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 5 ζ h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 ur ue hmin hk g0x0 y d0x0 d1x0 d1x1 d2x1 d3x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lpd6801aaec8k1 0 h.q.he.2 vr d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hmin ie hk g0x0 y d1x0 d1x1 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 5 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.floor ut uv av ue hmin hk rv y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd6801aaec8k13 6 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.floor ut uv av ue cm hmin hk rv y d1x0 d1x1 d2x1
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
   ·exact False.elim (FQ.f9 lpd6801aaec8k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact False.elim (FQ.f9 lpd6801aaec8k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-718) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (922) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg ie high.eq wax0 wax1 d0x0 d1x0
     ·rcases splitMultiple53 h4 (by decide) (384) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd6801aaec8k9 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv ie g0x0 wax0 wax1 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (102) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 9 ζ h.q.hc h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie high.eq wax0 wax1 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv av hg la high.eq wax0 wax1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hmin hg la high.eq wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv av hmin hg la high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hmin hg la high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpd6801aaec8k0 0 d0x0 d1x0)
     ·rcases splitGap53 h.modT (by decide) (686) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 14 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz h.pay.floor av hmin lm high.eq g0x0 wax0 wax1 wax2 d1x1 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k10 15 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz av hmin lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x0 d3x0 d4x0
       ·exact False.elim (FQ.f1 lpd6801aaec8k0 0 d0x0 d3x4)
      ·rcases splitMultiple53 h4 (by decide) (768) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d3x0
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 hwke (by decide) (2224) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpd6801aaec8k5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d4x0 d5x0)
         ·rcases splitMultiple53 hkpe (by decide) (428) with d6x0|d6x0
          ·exact False.elim (FQ.f9 lpd6801aaec8k5 4 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d4x0 d5x0 d6x0)
          ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
           ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 2 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d6x0 d7x0 d8x0
            ·exact False.elim (FQ.f2 lpd6801aaec8k1 2 un d2x0 d8x4)
           ·rcases splitMultiple53 hkpe (by decide) (429) with d8x0|d8x0
            ·exact False.elim (FQ.f9 lpd6801aaec8k5 5 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d7x0 d8x0)
            ·rcases splitMultiple53 hgap (by decide) (344) with d9x0|d9x0
             ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d8x0 d9x0 d10x0
              ·exact False.elim (FQ.f2 lpd6801aaec8k1 2 un d2x0 d10x4)
             ·rcases splitMultiple53 hwke (by decide) (2237) with d10x0|d10x0
              ·exact False.elim (FQ.f9 lpd6801aaec8k5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d9x0 d10x0)
              ·rcases splitMultiple53 h.hd (by decide) (129) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lpd6801aaec8k4 0 high.eq g0x0 wax0 d9x0 d10x0 d11x0)
               ·rcases splitMultiple53 hkpe (by decide) (433) with d12x0|d12x0
                ·exact False.elim (FQ.f9 lpd6801aaec8k5 7 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d11x0 d12x0)
                ·rcases splitMultiple53 hgap (by decide) (347) with d13x0|d13x0
                 ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d11x0 d13x0 d14x0
                  ·exact False.elim (FQ.f2 lpd6801aaec8k1 2 un d2x0 d14x4)
                 ·rcases splitMultiple53 hkpe (by decide) (434) with d14x0|d14x0
                  ·exact False.elim (FQ.f9 lpd6801aaec8k5 8 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d13x0 d14x0)
                  ·rcases splitMultiple53 hrp (by decide) (-349) with d15x0|d15x0
                   ·rcases splitMultiple53 hwke (by decide) (2263) with d16x0|d16x0
                    ·exact False.elim (FQ.f9 lpd6801aaec8k5 9 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 wax0 d15x0 d16x0)
                    ·rcases splitMultiple53 h.hd (by decide) (130) with d17x0|d17x0
                     ·exact False.elim (FQ.f6 lpd6801aaec8k3 0 g0x0 wax0 d15x0 d16x0 d17x0)
                     ·rcases splitGap53 h.modT (by decide) (702) with d18x0|d18x0
                      ·rcases h.vCases with d19x0|⟨d19x0,d19x1,d19x2,d19x3,d19x4,d19x5⟩
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 5 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d17x0 d18x0 d19x0
                       ·exact False.elim (FQ.f2 lpd6801aaec8k1 2 un d2x0 d19x4)
                      ·rcases splitMultiple53 h4 (by decide) (786) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d18x0 d19x0
                       ·rcases splitMultiple53 hkpe (by decide) (437) with d20x0|d20x0
                        ·exact False.elim (FQ.f9 lpd6801aaec8k5 10 h.q.he.1 h.q.hv.1 h.q.ha ie lm high.eq g0x0 wax0 d19x0 d20x0)
                        ·rcases splitGap53 h.q.hp (by decide) (699) with d21x0|d21x0
                         ·exact False.elim (FQ.f7 lpd6801aaec8k4 1 h.q.he.2 hg high.eq wax0 d19x0 d20x0 d21x0)
                         ·rcases splitMultiple53 hwke (by decide) (2276) with d22x0|d22x0
                          ·rcases h.vCases with d23x0|⟨d23x0,d23x1,d23x2,d23x3,d23x4,d23x5⟩
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d21x0 d22x0 d23x0
                           ·exact False.elim (FQ.f2 lpd6801aaec8k1 3 un d18x0 d23x4)
                          ·rcases splitMultiple53 hkpe (by decide) (438) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 8 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor un av ie high.eq high.w2 g0x0 wax0 wax1 wax2 d18x0 d22x0 d23x0
                           ·rcases splitMultiple53 hgap (by decide) (351) with d24x0|d24x0
                            ·rcases h.vCases with d25x0|⟨d25x0,d25x1,d25x2,d25x3,d25x4,d25x5⟩
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d23x0 d24x0 d25x0
                             ·exact False.elim (FQ.f2 lpd6801aaec8k1 3 un d18x0 d25x4)
                            ·rcases splitMultiple53 hkpe (by decide) (439) with d25x0|d25x0
                             ·exact False.elim (FQ.f9 lpd6801aaec8k5 11 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.eq g0x0 wax0 d24x0 d25x0)
                             ·rcases splitMultiple53 hgap (by decide) (352) with d26x0|d26x0
                              ·rcases h.vCases with d27x0|⟨d27x0,d27x1,d27x2,d27x3,d27x4,d27x5⟩
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d25x0 d26x0 d27x0
                               ·exact False.elim (FQ.f2 lpd6801aaec8k1 3 un d18x0 d27x4)
                              ·rcases splitMultiple53 hwke (by decide) (2289) with d27x0|d27x0
                               ·exact False.elim (FQ.f9 lpd6801aaec8k5 12 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 wax0 d26x0 d27x0)
                               ·rcases splitMultiple53 h.hd (by decide) (132) with d28x0|d28x0
                                ·exact False.elim (FQ.f7 lpd6801aaec8k4 2 high.eq g0x0 wax0 d26x0 d27x0 d28x0)
                                ·rcases splitMultiple53 hgap (by decide) (355) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d28x0 d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1 d29x0
                   ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d1x1 d14x0 d15x0 d16x0
                    ·exact False.elim (FQ.f2 lpd6801aaec8k1 2 un d2x0 d16x4)
    ·rcases step53 p (6773) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 14 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.cz ut hmin ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0
     ·rcases splitMultiple53 h.hd (by decide) (128) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k11 15 ζ h.q.hc h.q.ha h.b0 h.cz ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 0 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d3x0 d3x1 d3x5
      ·rcases splitMultiple53 hkpe (by decide) (430) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 2 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d3x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 4 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lpd6801aaec8k3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.cz ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.floor ut av hmin ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.floor ut av hmin ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hmin lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hmin lm la high.eq high.w2 g0x0 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd6801aaec8k12 10 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hmin lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x411tr11

section ProofsLocalPay72PriceProofF12863x215tr0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp1ec96d96f1r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp1ec96d96f1r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp1ec96d96f1r2:FQ.R:=.le (.mul (2) (.k 128)) (.v 0)
private noncomputable def lp1ec96d96f1r3:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def lp1ec96d96f1r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp1ec96d96f1r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp1ec96d96f1r6:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp1ec96d96f1r7:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp1ec96d96f1r8:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp1ec96d96f1r9:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp1ec96d96f1r10:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp1ec96d96f1r11:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp1ec96d96f1r12:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lp1ec96d96f1r13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lp1ec96d96f1r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp1ec96d96f1r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp1ec96d96f1r16:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 128))
private noncomputable def lp1ec96d96f1r17:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp1ec96d96f1r18:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp1ec96d96f1r19:FQ.R:=.le (.v 3) (.add (.v 0) (.v 2))
private noncomputable def lp1ec96d96f1r20:FQ.R:=.le (.sub (.v 1) (.v 4)) (.mul (2) (.k 16))
private noncomputable def lp1ec96d96f1r21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp1ec96d96f1r22:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp1ec96d96f1r23:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp1ec96d96f1r24:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 128))
private noncomputable def lp1ec96d96f1r25:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp1ec96d96f1r26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp1ec96d96f1r27:FQ.R:=.le (.k 128) (.v 2)
private noncomputable def lp1ec96d96f1r28:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp1ec96d96f1r29:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp1ec96d96f1r30:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp1ec96d96f1r31:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp1ec96d96f1r32:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp1ec96d96f1r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp1ec96d96f1r34:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp1ec96d96f1r35:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp1ec96d96f1r36:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp1ec96d96f1r37:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp1ec96d96f1r38:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1ec96d96f1r39:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp1ec96d96f1r40:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp1ec96d96f1r41:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp1ec96d96f1r42:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp1ec96d96f1r43:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp1ec96d96f1r44:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp1ec96d96f1r45:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1ec96d96f1r46:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def lp1ec96d96f1r47:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp1ec96d96f1r48:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp1ec96d96f1r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 128))
private noncomputable def lp1ec96d96f1r50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 128))
private noncomputable def lp1ec96d96f1r51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 128))
private noncomputable def lp1ec96d96f1r52:FQ.R:=.le (.v 4) (.k 69)
private noncomputable def lp1ec96d96f1r53:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def lp1ec96d96f1r54:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lp1ec96d96f1r55:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lp1ec96d96f1r56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 128))
private noncomputable def lp1ec96d96f1r57:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 57))
private noncomputable def lp1ec96d96f1r58:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp1ec96d96f1r59:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 8)) (.v 7))
private noncomputable def lp1ec96d96f1r60:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 7)) (.v 5)) (.k 1)) (.v 0)) (.v 8)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp1ec96d96f1r61:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp1ec96d96f1r62:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def lp1ec96d96f1r63:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 128))
private noncomputable def lp1ec96d96f1r64:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp1ec96d96f1r65:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp1ec96d96f1r66:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 42))
private noncomputable def lp1ec96d96f1r67:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lp1ec96d96f1r68:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27816122853) (.sub (.v 0) (.v 1))) (.mul (25134607682) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8813678525) (.v 3))) (.mul (18666627913) (.sub (.v 4) (.v 5)))) (.mul (-27480306037) (.v 6))) (.mul (-2552620654) (.sub (.v 7) (.v 5)))) (.mul (5692320613) (.v 8))) (.mul (391307413) (.v 9))) (.mul (1533139424) (.v 10))) (.mul (10) (.v 11))) (.mul (952501088) (.v 12))) (.mul (102151287) (.v 13))) (.mul (319077570) (.v 14))) (.k 0)
private noncomputable def lp1ec96d96f1r69:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp1ec96d96f1r70:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp1ec96d96f1r71:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp1ec96d96f1r72:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp1ec96d96f1r73:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp1ec96d96f1r74:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp1ec96d96f1r75:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp1ec96d96f1r76:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1ec96d96f1r77:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp1ec96d96f1r78:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp1ec96d96f1r79:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp1ec96d96f1r80:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp1ec96d96f1r81:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp1ec96d96f1r82:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp1ec96d96f1r83:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def lp1ec96d96f1r84:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def lp1ec96d96f1r85:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp1ec96d96f1r86:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp1ec96d96f1r87:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp1ec96d96f1r88:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp1ec96d96f1r89:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp1ec96d96f1r90:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1ec96d96f1r91:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp1ec96d96f1r92:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp1ec96d96f1r93:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (128) (.neg (.k 2)))
private noncomputable def lp1ec96d96f1r94:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1ec96d96f1r95:FQ.R:=.le (.mul (128) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1ec96d96f1r96:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1ec96d96f1r97:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def lp1ec96d96f1r98:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp1ec96d96f1r99:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1ec96d96f1r100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp1ec96d96f1r101:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp1ec96d96f1r102:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 10)
private noncomputable def lp1ec96d96f1r103:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp1ec96d96f1r104:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp1ec96d96f1r105:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1ec96d96f1r106:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp1ec96d96f1r107:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp1ec96d96f1r108:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp1ec96d96f1r109:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp1ec96d96f1r110:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1ec96d96f1r111:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp1ec96d96f1r112:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp1ec96d96f1r113:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp1ec96d96f1r114:FQ.R:=.le (.k 128) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1ec96d96f1r115:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1ec96d96f1r116:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp1ec96d96f1r117:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp1ec96d96f1r118:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r119:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp1ec96d96f1r120:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp1ec96d96f1r121:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp1ec96d96f1r122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp1ec96d96f1r123:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp1ec96d96f1r124:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp1ec96d96f1r125:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp1ec96d96f1r126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp1ec96d96f1r127:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp1ec96d96f1r128:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp1ec96d96f1r129:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp1ec96d96f1r130:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp1ec96d96f1r131:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp1ec96d96f1r132:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r133:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp1ec96d96f1r134:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp1ec96d96f1r135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp1ec96d96f1r136:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp1ec96d96f1r137:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp1ec96d96f1r138:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp1ec96d96f1r139:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp1ec96d96f1r140:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp1ec96d96f1r141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r142:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r143:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp1ec96d96f1r144:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp1ec96d96f1r145:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r146:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp1ec96d96f1r147:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1ec96d96f1r148:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1ec96d96f1r149:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp1ec96d96f1r150:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp1ec96d96f1r151:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp1ec96d96f1r152:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp1ec96d96f1r153:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp1ec96d96f1r154:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27816122853) (.sub (.v 0) (.v 1))) (.mul (25134607682) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (8813678525) (.v 3))) (.mul (18666627913) (.sub (.v 4) (.v 5)))) (.mul (-27480306037) (.v 6))) (.mul (-2552620654) (.sub (.v 7) (.v 5)))) (.mul (5692320613) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (391307413) (.v 9))) (.mul (1533139424) (.v 10))) (.mul (-13688785103) (.v 11))) (.mul (10) (.v 12))) (.mul (952501088) (.v 13))) (.mul (102151287) (.v 14))) (.mul (319077570) (.v 15))) (.k 0)
private noncomputable def lp1ec96d96f1r155:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def lp1ec96d96f1r156:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def lp1ec96d96f1r157:FQ.R:=.le (.sub (.v 11) (.k 128)) (.v 8)
private noncomputable def lp1ec96d96f1r158:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def lp1ec96d96f1r159:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp1ec96d96f1r160:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 128))) (.v 15)
private noncomputable def lp1ec96d96f1r161:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp1ec96d96f1r162:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp1ec96d96f1r163:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp1ec96d96f1r164:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1ec96d96f1r165:FQ.R:=.le (.mul (-15) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r166:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp1ec96d96f1r167:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp1ec96d96f1r168:FQ.R:=.eq (.v 11) (.k 128)
private noncomputable def lp1ec96d96f1r169:FQ.R:=.le (.mul (4) (.k 128)) (.v 13)
private noncomputable def lp1ec96d96f1r170:FQ.R:=.le (.mul (3) (.k 128)) (.v 14)
private noncomputable def lp1ec96d96f1r171:FQ.R:=.le (.mul (30) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r172:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 128))
private noncomputable def lp1ec96d96f1r173:FQ.R:=.le (.mul (-13) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r174:FQ.R:=.le (.mul (2) (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1ec96d96f1r175:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 128))
private noncomputable def lp1ec96d96f1r176:FQ.R:=.le (.mul (-3) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r177:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def lp1ec96d96f1r178:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def lp1ec96d96f1r179:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp1ec96d96f1r180:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp1ec96d96f1r181:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp1ec96d96f1r182:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp1ec96d96f1r183:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp1ec96d96f1r184:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp1ec96d96f1r185:FQ.R:=.le (.neg (.k 128)) (.v 14)
private noncomputable def lp1ec96d96f1r186:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def lp1ec96d96f1r187:FQ.R:=.le (.mul (-10) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r188:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp1ec96d96f1r189:FQ.R:=.le (.v 16) (.mul (2) (.k 128))
private noncomputable def lp1ec96d96f1r190:FQ.R:=.le (.mul (2) (.k 128)) (.v 13)
private noncomputable def lp1ec96d96f1r191:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r192:FQ.R:=.le (.v 16) (.mul (3) (.k 128))
private noncomputable def lp1ec96d96f1r193:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def lp1ec96d96f1r194:FQ.R:=.le (.mul (6) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r195:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 13)
private noncomputable def lp1ec96d96f1r196:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp1ec96d96f1r197:FQ.R:=.le (.mul (2) (.k 128)) (.v 11)
private noncomputable def lp1ec96d96f1r198:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp1ec96d96f1r199:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 128))
private noncomputable def lp1ec96d96f1r200:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp1ec96d96f1r201:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp1ec96d96f1r202:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp1ec96d96f1r203:FQ.R:=.eq (.v 11) (.mul (3) (.k 128))
private noncomputable def lp1ec96d96f1r204:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp1ec96d96f1r205:FQ.R:=.le (.mul (4) (.k 128)) (.v 8)
private noncomputable def lp1ec96d96f1r206:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp1ec96d96f1r207:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp1ec96d96f1r208:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 128))
private noncomputable def lp1ec96d96f1r209:FQ.R:=.le (.mul (0) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r210:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def lp1ec96d96f1r211:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp1ec96d96f1r212:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lp1ec96d96f1r213:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lp1ec96d96f1r214:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp1ec96d96f1r215:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp1ec96d96f1r216:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 128))
private noncomputable def lp1ec96d96f1r217:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def lp1ec96d96f1r218:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp1ec96d96f1r219:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lp1ec96d96f1r220:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def lp1ec96d96f1r221:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp1ec96d96f1r222:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp1ec96d96f1r223:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp1ec96d96f1r224:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp1ec96d96f1r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 128))
private noncomputable def lp1ec96d96f1r226:FQ.R:=.le (.mul (-12) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r227:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1ec96d96f1r228:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp1ec96d96f1r229:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 42))
private noncomputable def lp1ec96d96f1r230:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lp1ec96d96f1r231:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp1ec96d96f1r232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r233:FQ.R:=.le (.mul (2) (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1ec96d96f1r234:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def lp1ec96d96f1r235:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def lp1ec96d96f1r236:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp1ec96d96f1r237:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1ec96d96f1r238:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp1ec96d96f1r239:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp1ec96d96f1r240:FQ.R:=.le (.mul (7) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1ec96d96f1r241:FQ.R:=.le (.mul (-9) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r242:FQ.R:=.le (.mul (8) (.k 128)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1ec96d96f1r243:FQ.R:=.eq (.v 11) (.mul (2) (.k 128))
private noncomputable def lp1ec96d96f1r244:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)
private noncomputable def lp1ec96d96f1r245:FQ.R:=.le (.mul (4) (.k 128)) (.v 11)
private noncomputable def lp1ec96d96f1r246:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def lp1ec96d96f1r247:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp1ec96d96f1r248:FQ.R:=.le (.v 17) (.mul (2) (.k 128))
private noncomputable def lp1ec96d96f1r249:FQ.R:=.le (.v 17) (.mul (3) (.k 128))
private noncomputable def lp1ec96d96f1r250:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp1ec96d96f1r251:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 13)
private noncomputable def lp1ec96d96f1r252:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 128))) (.v 14)
private noncomputable def lp1ec96d96f1r253:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp1ec96d96f1c0:List FQ.C:=[⟨[lp1ec96d96f1r0,lp1ec96d96f1r1],[1,1]⟩,⟨[lp1ec96d96f1r1,lp1ec96d96f1r0],[1,1]⟩,⟨[lp1ec96d96f1r2,lp1ec96d96f1r3],[1,1]⟩]
private theorem lp1ec96d96f1k0:FQ.allOk 1 lp1ec96d96f1c0=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c1:List FQ.C:=[⟨[lp1ec96d96f1r1,lp1ec96d96f1r4,lp1ec96d96f1r5],[1,2,1]⟩,⟨[lp1ec96d96f1r6,lp1ec96d96f1r7,lp1ec96d96f1r8],[2,1,1]⟩,⟨[lp1ec96d96f1r9,lp1ec96d96f1r10,lp1ec96d96f1r11],[2,1,1]⟩,⟨[lp1ec96d96f1r0,lp1ec96d96f1r12,lp1ec96d96f1r13],[2,1,1]⟩]
private theorem lp1ec96d96f1k1:FQ.allOk 2 lp1ec96d96f1c1=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c2:List FQ.C:=[⟨[lp1ec96d96f1r14,lp1ec96d96f1r15],[1,1]⟩]
private theorem lp1ec96d96f1k2:FQ.allOk 3 lp1ec96d96f1c2=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c3:List FQ.C:=[⟨[lp1ec96d96f1r16,lp1ec96d96f1r17,lp1ec96d96f1r18,lp1ec96d96f1r19,lp1ec96d96f1r20],[1,-4,4,4,4]⟩]
private theorem lp1ec96d96f1k3:FQ.allOk 5 lp1ec96d96f1c3=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c4:List FQ.C:=[⟨[lp1ec96d96f1r21,lp1ec96d96f1r22,lp1ec96d96f1r23,lp1ec96d96f1r24,lp1ec96d96f1r25],[4,4,4,1,4]⟩,⟨[lp1ec96d96f1r9,lp1ec96d96f1r26,lp1ec96d96f1r27,lp1ec96d96f1r28,lp1ec96d96f1r29,lp1ec96d96f1r30,lp1ec96d96f1r31],[19,6,8,2,3,3,12]⟩,⟨[lp1ec96d96f1r9,lp1ec96d96f1r26,lp1ec96d96f1r32,lp1ec96d96f1r33,lp1ec96d96f1r34,lp1ec96d96f1r35],[2,1,1,1,-3,1]⟩]
private theorem lp1ec96d96f1k4:FQ.allOk 6 lp1ec96d96f1c4=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c5:List FQ.C:=[⟨[lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r36,lp1ec96d96f1r37,lp1ec96d96f1r38,lp1ec96d96f1r39,lp1ec96d96f1r40,lp1ec96d96f1r41,lp1ec96d96f1r42],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp1ec96d96f1r21,lp1ec96d96f1r43,lp1ec96d96f1r44,lp1ec96d96f1r37,lp1ec96d96f1r45,lp1ec96d96f1r46,lp1ec96d96f1r47,lp1ec96d96f1r48,lp1ec96d96f1r49],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1ec96d96f1r21,lp1ec96d96f1r43,lp1ec96d96f1r44,lp1ec96d96f1r37,lp1ec96d96f1r45,lp1ec96d96f1r46,lp1ec96d96f1r47,lp1ec96d96f1r48,lp1ec96d96f1r50],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1ec96d96f1r21,lp1ec96d96f1r43,lp1ec96d96f1r44,lp1ec96d96f1r37,lp1ec96d96f1r45,lp1ec96d96f1r46,lp1ec96d96f1r48,lp1ec96d96f1r51,lp1ec96d96f1r52],[56,24,4,8,8,8,-4,-1,20]⟩]
private theorem lp1ec96d96f1k5:FQ.allOk 8 lp1ec96d96f1c5=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c6:List FQ.C:=[⟨[lp1ec96d96f1r9,lp1ec96d96f1r26,lp1ec96d96f1r44,lp1ec96d96f1r37,lp1ec96d96f1r53,lp1ec96d96f1r54,lp1ec96d96f1r55,lp1ec96d96f1r56,lp1ec96d96f1r57,lp1ec96d96f1r58],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lp1ec96d96f1r9,lp1ec96d96f1r26,lp1ec96d96f1r36,lp1ec96d96f1r37,lp1ec96d96f1r38,lp1ec96d96f1r46,lp1ec96d96f1r47,lp1ec96d96f1r59,lp1ec96d96f1r51,lp1ec96d96f1r60],[4,8,2,2,2,4,2,-2,1,2]⟩,⟨[lp1ec96d96f1r9,lp1ec96d96f1r26,lp1ec96d96f1r36,lp1ec96d96f1r61,lp1ec96d96f1r62,lp1ec96d96f1r63,lp1ec96d96f1r64,lp1ec96d96f1r65,lp1ec96d96f1r66,lp1ec96d96f1r67],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp1ec96d96f1k6:FQ.allOk 9 lp1ec96d96f1c6=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c7:List FQ.C:=[⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r21,lp1ec96d96f1r70,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r76,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r79,lp1ec96d96f1r80,lp1ec96d96f1r81,lp1ec96d96f1r82],[5,28461603065,31440004830,401,13407575855,50,1956537065,7665697120,43168499412,37401537685,43168499011,56831493489,-44068391021,4762505440,510756435,1595387850]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r86,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r89,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r93],[4,22769282452,3810004352,408605148,100538429124,45465196716,10726060684,40,1565229652,32228014518,9382795024,64456029036,1276310280,150617192976,26095456822,4627214833]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r86,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r94,lp1ec96d96f1r95,lp1ec96d96f1r58],[2,11384641226,1905002176,204302574,50269214562,802,5363030342,20,782614826,16114007259,638155140,79999994000,13047728411,54960612074,11426545602,22732597556]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r89,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r94,lp1ec96d96f1r95,lp1ec96d96f1r58],[2,11384641226,1905002176,204302574,50269214562,5363030342,20,782614826,16114007259,802,638155140,79999994000,13047728411,54960612074,11426545602,22732598358]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r44,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r92,lp1ec96d96f1r98],[4,22769282452,3810004352,408605148,56303876932,113459810720,44234552192,54960612876,40,1565229652,32228014518,53617347216,4627214833,1276310280,26095456822,119416641912]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r88,lp1ec96d96f1r89,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r30,lp1ec96d96f1r99,lp1ec96d96f1r93],[4,22769282452,3810004352,408605148,96109424236,4429004888,15155065572,40,1565229652,13811799912,79611094608,1276310280,85567925800,52190913644,6132557696,4627214833]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r86,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r30,lp1ec96d96f1r94,lp1ec96d96f1r99,lp1ec96d96f1r95,lp1ec96d96f1r58],[1,5692320613,952501088,102151287,25134607281,401,2681515171,10,391307413,319077570,39999997000,13047728411,27480306037,1533139424,5713272801,11366298778]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r44,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r88,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r30,lp1ec96d96f1r99,lp1ec96d96f1r98],[4,22769282452,3810004352,408605148,56303876932,113459810720,44234552192,54960612876,40,1565229652,53617347216,4627214833,1276310280,52190913644,6132557696,119416641912]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r101,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r94,lp1ec96d96f1r95,lp1ec96d96f1r102],[2,11384641226,1905002176,204302574,22732597556,27536617006,5363030342,20,782614826,9495416160,22732598358,638155140,79999994000,32228014518,5743396213,3066278848]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r101,lp1ec96d96f1r88,lp1ec96d96f1r89,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r103,lp1ec96d96f1r93],[4,22769282452,3810004352,408605148,100538429124,10726060684,40,1565229652,6725716928,45465196716,9382795024,64456029036,1276310280,150617192976,6132557696,4627214833]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r101,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r94,lp1ec96d96f1r103,lp1ec96d96f1r95],[2,11384641226,1905002176,204302574,22732597556,27536617006,5363030342,20,782614826,3362858464,22732598358,638155140,79999994000,32228014518,3066278848,5743396213]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r104,lp1ec96d96f1r105,lp1ec96d96f1r30,lp1ec96d96f1r106,lp1ec96d96f1r107],[4,22769282452,3810004352,408605148,100538430728,10726060684,40,1565229652,6132557696,4627214833,1276310280,159999988000,54960612876,64456029036,109921224148,119416641912]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r108,lp1ec96d96f1r90,lp1ec96d96f1r104,lp1ec96d96f1r30,lp1ec96d96f1r106,lp1ec96d96f1r109,lp1ec96d96f1r110],[1,5692320613,952501088,102151287,13768308503,2681515171,10,391307413,1533139424,11366299179,319077570,5780606216,16114007259,22853091204,11486792426,4627214833]⟩]
private theorem lp1ec96d96f1k7:FQ.allOk 15 lp1ec96d96f1c7=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c8:List FQ.C:=[⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r75,lp1ec96d96f1r112,lp1ec96d96f1r113,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r116],[3,17076961839,2857503264,306453861,14751172828,8044545513,30,57577342317,9384939153,12695495892,391307413,57577341114,24863576997,16302574213,957232710,4791959640,57577342317]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r117,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r118,lp1ec96d96f1r119],[4,22769282452,3810004352,408605148,6551114800,36364015516,10726060684,40,6132557696,33151435996,48803732516,57204417502,35217668774,5153034265,1276310280,782614826,7826148260]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r122],[4,22769282452,3810004352,408605148,22906636888,10466921492,33151435996,10726060684,40,7826148260,32228014518,1275033460,92422086276,5153034265,1276310280,26095456822,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r74,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r123,lp1ec96d96f1r124],[4,22769282452,3810004352,408605148,12885570736,22203412924,10726060684,40,9101181720,1779896230,4352661466,27875353052,58567426316,5153034265,1276310280,63751673,718863153]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r125,lp1ec96d96f1r126],[4,22769282452,3810004352,408605148,9847027882,26645674352,10726060684,40,21809178744,1275033460,10418835774,68943641496,5153034265,1276310280,15676621048,11739222390,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r117,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r127],[12,68307847356,11430013056,1225815444,19179315308,32178182052,120,15652296520,18397673088,99454307988,3825100380,146411197548,101265891916,82086587792,15459102795,3828930840,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r128],[24,136615694712,22860026112,2451630888,38358630616,195477768624,64356364104,240,15652296520,96023460636,7650200760,97344626472,398009552456,30918205590,7657861680,59228114460,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r117,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r129,lp1ec96d96f1r119],[4,22769282452,3810004352,408605148,17035659412,6551114800,48803732516,10726060684,40,32228014518,87826142260,4595944016,5153034265,1276310280,26095456822,782614826,7826148260]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r117,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r122],[4,22769282452,3810004352,408605148,16398142682,1275033460,33151435996,10726060684,40,7826148260,32228014518,87188625530,5233460746,5153034265,1276310280,26095456822,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r123,lp1ec96d96f1r124],[4,22769282452,3810004352,408605148,28646198292,10726060684,40,9101181720,10795446834,21432567684,58567426316,5153034265,1276310280,4662889138,6442785368,63751673,718863153]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r125,lp1ec96d96f1r132,lp1ec96d96f1r126],[4,22769282452,3810004352,408605148,6340685867,27920707812,10726060684,40,19896628554,12331385964,67668608036,5153034265,1276310280,13764070858,9826672200,63751673,718863153]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r127],[12,68307847356,11430013056,1225815444,3825100380,91676245446,32178182052,120,15652296520,41949091452,54734952102,183352479708,15459102795,3828930840,23551418364,13414758034,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r128],[24,136615694712,22860026112,2451630888,7650200760,214657083932,64356364104,240,15652296520,115202775944,78165311164,398009552456,30918205590,7657861680,78407429768,26829516068,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r133,lp1ec96d96f1r119],[4,22769282452,3810004352,408605148,6551114800,45573528272,10726060684,40,13345513754,18882500764,61117493236,5153034265,1276310280,7212956058,6442785368,782614826,7826148260]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r124],[4,22769282452,3810004352,408605148,1275033460,30558748482,10726060684,40,7826148260,13983030484,18244984034,61117493236,5153034265,1276310280,7850472788,7080302098,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r134,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r132,lp1ec96d96f1r131,lp1ec96d96f1r135],[4,22769282452,3810004352,408605148,35290711962,10726060684,40,14983292454,4913336100,9874717914,67668608036,5153034265,1276310280,8850734758,309418478,7170988408,473196348]⟩]
private theorem lp1ec96d96f1k8:FQ.allOk 16 lp1ec96d96f1c8=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c9:List FQ.C:=[⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r136],[12,68307847356,11430013056,1225815444,3825100380,91676245446,32178182052,120,15652296520,41949091452,54734952102,183352479708,15459102795,3828930840,23551418364,13414758034,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r131,lp1ec96d96f1r137],[24,136615694712,22860026112,2451630888,7650200760,214657083932,64356364104,240,15652296520,115202775944,78165311164,398009552456,30918205590,7657861680,78407429768,26829516068,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r132,lp1ec96d96f1r138,lp1ec96d96f1r129],[340,1935389008420,323850369920,34731437580,2748166334960,3130072236600,911715158140,3400,521267404160,4539624805180,5009193636620,3473234179540,438007912525,108486373800,54783039424,1760883390580,11739220786]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r138,lp1ec96d96f1r133],[4,22769282452,3810004352,408605148,6551114800,12885570736,23478446384,10726060684,40,6902728386,25325286132,61117493236,5153034265,1276310280,770170690,7826148260,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r139,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r132,lp1ec96d96f1r135],[4,22769282452,3810004352,408605148,28119723554,4913336100,10726060684,40,4714320358,19896628554,12331385964,67668608036,5153034265,1276310280,13764070858,309418478,473196348]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r138,lp1ec96d96f1r136],[12,68307847356,11430013056,1225815444,11827196140,23004415688,78261487412,32178182052,120,28534333418,68149710136,183352479708,15459102795,3828930840,10136660330,15652296520,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r138,lp1ec96d96f1r137],[24,136615694712,22860026112,2451630888,8002095760,46008831376,187827567864,64356364104,240,88373259876,104994827232,398009552456,30918205590,7657861680,51577913700,15652296520,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r125,lp1ec96d96f1r141],[4,22769282452,3810004352,408605148,50741278576,1275035064,10726060684,40,6132557696,7122921088,1275033460,35789475062,68943641496,5153034265,1276310280,11739222390,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r129,lp1ec96d96f1r119],[4,22769282452,3810004352,408605148,21631603428,6551114800,9191888032,48803732516,10726060684,40,32228014518,92422086276,5153034265,1276310280,26095456822,782614826,7826148260]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r122],[4,22769282452,3810004352,408605148,21631603428,10466921492,1275033460,33151435996,10726060684,40,7826148260,32228014518,92422086276,5153034265,1276310280,26095456822,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r130,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r124],[4,22769282452,3810004352,408605148,23478446384,1275033460,10726060684,40,7826148260,48803732516,32228014518,61117493236,5153034265,1276310280,26095456822,36489968068,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r76,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r142,lp1ec96d96f1r91,lp1ec96d96f1r126],[44,250462106972,41910047872,4494656628,387394356514,117986667524,440,139993624442,349781621338,9453076720,734901611676,56683376915,14039413080,282323486682,2347844478,290196644648,6260918608]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r130,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r127],[12,68307847356,11430013056,1225815444,78261487412,3825100380,32178182052,120,15652296520,146411197548,96684043554,183352479708,15459102795,3828930840,78286370466,109469904204,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r128],[24,136615694712,22860026112,2451630888,7650200760,187827567864,64356364104,240,15652296520,104994827232,193368087108,398009552456,30918205590,7657861680,156572740932,156330622328,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r76,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r133,lp1ec96d96f1r119],[4,22769282452,3810004352,408605148,39130742904,10726060684,40,18774171332,28952457118,6551114800,61117493236,5153034265,1276310280,22819899422,37765001528,782614826,7826148260]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r122],[4,22769282452,3810004352,408605148,54783039424,10466921492,1275033460,10726060684,40,7826148260,33151435996,32228014518,92422086276,5153034265,1276310280,26095456822,782614826]⟩]
private theorem lp1ec96d96f1k9:FQ.allOk 16 lp1ec96d96f1c9=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c10:List FQ.C:=[⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r124],[4,22769282452,3810004352,408605148,24753479844,10726060684,40,7826148260,24050252672,32228014518,1275033460,61117493236,5153034265,1276310280,26095456822,36489968068,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r127],[12,68307847356,11430013056,1225815444,82086587792,32178182052,120,15652296520,64324609756,96684043554,3825100380,183352479708,15459102795,3828930840,78286370466,109469904204,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r128],[24,136615694712,22860026112,2451630888,195477768624,64356364104,240,15652296520,97344626472,193368087108,7650200760,398009552456,30918205590,7657861680,156572740932,156330622328,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r76,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r142,lp1ec96d96f1r91,lp1ec96d96f1r135],[44,250462106972,41910047872,4494656628,387394356514,117986667524,440,139993624442,349781621338,9453076720,734901611676,56683376915,14039413080,282323486682,2347844478,290196644648,6260918608]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r136],[12,68307847356,11430013056,1225815444,82086587792,32178182052,120,15652296520,64324609756,96684043554,3825100380,183352479708,15459102795,3828930840,78286370466,109469904204,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r91,lp1ec96d96f1r137],[24,136615694712,22860026112,2451630888,195477768624,64356364104,240,15652296520,97344626472,193368087108,7650200760,398009552456,30918205590,7657861680,156572740932,156330622328,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r74,lp1ec96d96f1r113,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r142,lp1ec96d96f1r104,lp1ec96d96f1r143,lp1ec96d96f1r30,lp1ec96d96f1r106,lp1ec96d96f1r144],[100,569232061300,95250108800,10215128700,1668842577292,268151517100,1000,147347171024,248615474,127582779255,31907757000,19192447439,3999999700000,1535395795120,1614384111588,2652068366505,4283426438920]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r117,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r122],[4,22769282452,3810004352,408605148,17673176142,10726060684,40,7826148260,6132557696,1846842956,1275033460,33151435996,54037189534,38384896742,5153034265,1276310280,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r145,lp1ec96d96f1r126],[20,113846412260,19050021760,2043025740,188333122365,53630303420,200,3591361345,109045893720,6375167300,52094178870,344718207480,25765171325,6381551400,78383105240,1173922239,2739151891]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r117,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r128],[24,136615694712,22860026112,2451630888,38358630616,64356364104,240,15652296520,36795346176,198908615976,7650200760,292822395096,202531783832,195477768624,30918205590,7657861680,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r133,lp1ec96d96f1r119],[4,22769282452,3810004352,408605148,6551114800,12885570736,39130742904,10726060684,40,6902728386,25325286132,61117493236,5153034265,1276310280,770170690,782614826,7826148260]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r124],[4,22769282452,3810004352,408605148,14160604196,1275033460,23478446384,10726060684,40,7826148260,6902728386,25325286132,61117493236,5153034265,1276310280,770170690,782614826]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r127],[12,68307847356,11430013056,1225815444,26829516068,3825100380,78261487412,32178182052,120,15652296520,28534333418,68149710136,183352479708,15459102795,3828930840,10136660330,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r128],[24,136615694712,22860026112,2451630888,53659032136,7650200760,187827567864,64356364104,240,15652296520,88373259876,104994827232,398009552456,30918205590,7657861680,51577913700,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r140,lp1ec96d96f1r87,lp1ec96d96f1r88,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r145,lp1ec96d96f1r135],[20,113846412260,19050021760,2043025740,188333122365,53630303420,200,3591361345,109045893720,6375167300,52094178870,344718207480,25765171325,6381551400,78383105240,1173922239,2739151891]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r136],[12,68307847356,11430013056,1225815444,26829516068,3825100380,78261487412,32178182052,120,15652296520,28534333418,68149710136,183352479708,15459102795,3828930840,10136660330,391307413]⟩]
private theorem lp1ec96d96f1k10:FQ.allOk 16 lp1ec96d96f1c10=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c11:List FQ.C:=[⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r44,lp1ec96d96f1r130,lp1ec96d96f1r121,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r111,lp1ec96d96f1r87,lp1ec96d96f1r77,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r92,lp1ec96d96f1r137],[24,136615694712,22860026112,2451630888,53659032136,7650200760,187827567864,64356364104,240,15652296520,88373259876,104994827232,398009552456,30918205590,7657861680,51577913700,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r44,lp1ec96d96f1r121,lp1ec96d96f1r139,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r146,lp1ec96d96f1r147,lp1ec96d96f1r78,lp1ec96d96f1r114,lp1ec96d96f1r115,lp1ec96d96f1r148],[4,22769282452,3810004352,408605148,35615208092,10733363722,115677301784,9102562246,7697787348,10726060684,40,32090228,24562317398,137838644892,12722460701,1276310280,1533139424]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r146,lp1ec96d96f1r87,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r149,lp1ec96d96f1r125],[6,34153923678,5715006528,612907722,162533991744,89473968,15252270418,31341361444,60,2347844478,48342021777,37773251260,1914465420,114634536224,39143185233,244311587606,123329716042]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r149,lp1ec96d96f1r125,lp1ec96d96f1r132],[6,34153923678,5715006528,612907722,159012225027,37654985616,10556581462,26645672488,60,48342021777,37773251260,1914465420,133417292048,39143185233,281877099254,123329716042,1173922239]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r149,lp1ec96d96f1r125,lp1ec96d96f1r142],[12,68307847356,11430013056,1225815444,318024450054,51831526452,28939311184,61117493236,120,96684043554,89242261975,3828930840,235529991056,78286370466,602884939808,207528690784,2347844478]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r87,lp1ec96d96f1r97,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r149,lp1ec96d96f1r125,lp1ec96d96f1r145],[2,11384641226,1905002176,204302574,53004075009,4725513612,6127576574,11490606916,20,16114007259,15199799840,638155140,34037566336,13047728411,99176465258,35892473174,391307413]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r101,lp1ec96d96f1r89,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r150,lp1ec96d96f1r151,lp1ec96d96f1r148,lp1ec96d96f1r152,lp1ec96d96f1r93],[4,22769282452,3810004352,408605148,102095075888,3139042192,10726060684,40,139378975836,33151435996,1276310280,159999988000,90318521496,7826148260,1565229652,128360912,4627214833]⟩,⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r85,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r72,lp1ec96d96f1r101,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r150,lp1ec96d96f1r151,lp1ec96d96f1r148,lp1ec96d96f1r94,lp1ec96d96f1r95,lp1ec96d96f1r153],[2,11384641226,1905002176,204302574,34471819946,18145239094,5363030342,20,69689487918,638155140,79999994000,45287621660,3913074130,782614826,16575717998,1830322083,64180456]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r112,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r97,lp1ec96d96f1r160,lp1ec96d96f1r92,lp1ec96d96f1r161],[4,3810004352,408605148,36266976420,4429004888,15155065572,40,1565229652,7577539828,49300949380,22769282452,127236331256,50078776332,24529988485,1276310280,1444982132,79611094608]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r97,lp1ec96d96f1r160,lp1ec96d96f1r162,lp1ec96d96f1r91,lp1ec96d96f1r161],[4,3810004352,408605148,36266976420,4429004888,15155065572,40,1565229652,64456029036,22769282452,127236331256,13811799912,24529988485,1276310280,6132557696,85567925800,79611094608]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r112,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r163,lp1ec96d96f1r164,lp1ec96d96f1r165],[4,3810004352,408605148,2889964264,112988106764,4429004888,15155065572,40,1565229652,6132557696,52190913644,22769282452,47625236648,47188812068,79611094608,1236145739,1276310280]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r101,lp1ec96d96f1r147,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r167,lp1ec96d96f1r168,lp1ec96d96f1r169,lp1ec96d96f1r170,lp1ec96d96f1r171],[2,11384641226,22221655764,25991405005,5363030342,20,782614826,3066278848,6643507332,9725974745,2817732402,-257789034,27865070115,27377570206,1905002176,204302574,638155140]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r159,lp1ec96d96f1r168,lp1ec96d96f1r172,lp1ec96d96f1r173,lp1ec96d96f1r174,lp1ec96d96f1r30,lp1ec96d96f1r99],[4,22769282452,3810004352,408605148,30310145228,165179020408,4429004888,15155065572,40,1565229652,99379725712,54755140412,-1236145739,1276310280,79611094608,52190913644,6132557696]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r44,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r159,lp1ec96d96f1r168,lp1ec96d96f1r175,lp1ec96d96f1r82,lp1ec96d96f1r176,lp1ec96d96f1r177,lp1ec96d96f1r30,lp1ec96d96f1r178],[2,11384641226,1905002176,52601572662,21527514282,26890544624,20,782614826,3066278848,25039388166,27377570206,-5446325829,204302574,638155140,59118559142,32228014518,57939035514]⟩]
private theorem lp1ec96d96f1k11:FQ.allOk 16 lp1ec96d96f1c11=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c12:List FQ.C:=[⟨[lp1ec96d96f1r68,lp1ec96d96f1r69,lp1ec96d96f1r83,lp1ec96d96f1r84,lp1ec96d96f1r86,lp1ec96d96f1r96,lp1ec96d96f1r72,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r179,lp1ec96d96f1r88,lp1ec96d96f1r90,lp1ec96d96f1r91,lp1ec96d96f1r92,lp1ec96d96f1r94,lp1ec96d96f1r116,lp1ec96d96f1r180,lp1ec96d96f1r98],[2,11384641226,1905002176,204302574,85249337088,5363030342,20,782614826,16114007259,50269214562,45706182408,638155140,12841690224,13047728411,9254429666,50269214562,50269214562,128875044318]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r160,lp1ec96d96f1r182,lp1ec96d96f1r183],[5,4762505440,510756435,45302725008,30582113155,20811814929,34219390784,50,1956537065,7665697120,56909993076,45826676457,28461603065,97943178794,17295745407,1595387850,23136074165,45826676457]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r97,lp1ec96d96f1r160,lp1ec96d96f1r183],[20,19050021760,2043025740,250393881660,90163189656,60379033696,101756119048,155386422468,200,7826148260,30662788480,213082605204,178454250128,113846412260,317737277848,23136074165,6381551400,238833283824]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r181,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r160,lp1ec96d96f1r162,lp1ec96d96f1r91,lp1ec96d96f1r182,lp1ec96d96f1r183],[5,4762505440,510756435,62598470415,13286367748,18969997692,20811814929,34219390784,50,1956537065,26856678765,28461603065,97943178794,1595387850,7665697120,36265743099,23136074165,45826676457]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r181,lp1ec96d96f1r157,lp1ec96d96f1r158,lp1ec96d96f1r97,lp1ec96d96f1r160,lp1ec96d96f1r162,lp1ec96d96f1r91,lp1ec96d96f1r183],[20,19050021760,2043025740,250393881660,90163189656,131406568764,101756119048,155386422468,200,7826148260,107426715060,113846412260,317737277848,23136074165,6381551400,30662788480,71027535068,238833283824]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r112,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r81,lp1ec96d96f1r185,lp1ec96d96f1r186,lp1ec96d96f1r187,lp1ec96d96f1r188],[1,5692320613,722491066,8344253039,1107251222,3788766393,10,391307413,1533139424,13047728411,26116762201,11797203017,-1236145739,952501088,102151287,9951386826,319077570,9951386826]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r112,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r189,lp1ec96d96f1r190,lp1ec96d96f1r82,lp1ec96d96f1r191,lp1ec96d96f1r188],[1,5692320613,722491066,8344253039,1107251222,3788766393,10,391307413,1533139424,13047728411,26116762201,11797203017,-1236145739,9951386826,952501088,102151287,319077570,9951386826]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r112,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r192,lp1ec96d96f1r190,lp1ec96d96f1r193,lp1ec96d96f1r194,lp1ec96d96f1r188],[1,5692320613,722491066,8344253039,1107251222,3788766393,10,391307413,1533139424,13047728411,26116762201,11797203017,-1236145739,9951386826,952501088,102151287,319077570,9951386826]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r87,lp1ec96d96f1r112,lp1ec96d96f1r157,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r195,lp1ec96d96f1r196,lp1ec96d96f1r197,lp1ec96d96f1r198,lp1ec96d96f1r188,lp1ec96d96f1r199],[1,9066744105,1107251222,3788766393,10,391307413,722491066,1533139424,12325237345,5692320613,12519694083,-1236145739,952501088,102151287,2603696410,319077570,9951386826,7301346601]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r101,lp1ec96d96f1r147,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r167,lp1ec96d96f1r196,lp1ec96d96f1r197,lp1ec96d96f1r198,lp1ec96d96f1r200,lp1ec96d96f1r201,lp1ec96d96f1r202],[2,22221655764,25991405005,5363030342,20,782614826,3066278848,6643507332,9725974745,2817732402,-257789034,27865070115,204302574,5207392820,638155140,1905002176,3395078274,-11384641226]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r101,lp1ec96d96f1r147,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r167,lp1ec96d96f1r196,lp1ec96d96f1r198,lp1ec96d96f1r200,lp1ec96d96f1r201,lp1ec96d96f1r203,lp1ec96d96f1r204],[6,66664967292,77974215015,16089091026,60,2347844478,9198836544,19930521996,29177924235,8453197206,-773367102,83595210345,612907722,1914465420,5715006528,10185234822,-4237537234,11384641226]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r101,lp1ec96d96f1r147,lp1ec96d96f1r157,lp1ec96d96f1r159,lp1ec96d96f1r166,lp1ec96d96f1r167,lp1ec96d96f1r196,lp1ec96d96f1r198,lp1ec96d96f1r188,lp1ec96d96f1r200,lp1ec96d96f1r205],[2,8641342668,32781561553,5363030342,20,782614826,3066278848,6643507332,9725974745,6177248406,16398045498,-257789034,21074913567,204302574,638155140,3395078274,1905002176,5207392820]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r44,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r206,lp1ec96d96f1r207,lp1ec96d96f1r208,lp1ec96d96f1r81,lp1ec96d96f1r209],[4,22769282452,408605148,164321704466,43055028564,53781089248,40,1565229652,6132557696,112899648390,59118559142,63481977872,50078776332,56759511886,-59118559142,18076866099,3810004352,1276310280]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r130,lp1ec96d96f1r184,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r87,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r172,lp1ec96d96f1r173,lp1ec96d96f1r210,lp1ec96d96f1r211],[24,136615694712,22860026112,2451630888,555145442720,88986259820,64356364104,240,9391377912,36795346176,104381827288,58205331744,300472657992,-193368087108,63657745701,7657861680,466159267404,1458848685080]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r172,lp1ec96d96f1r173,lp1ec96d96f1r174,lp1ec96d96f1r30,lp1ec96d96f1r212],[4,22769282452,3810004352,408605148,45465210800,260538418728,10726060684,40,1565229652,6132557696,159999988000,45465196716,145685533844,-8813678525,1276310280,155386422468,64456029036,45465196716]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r172,lp1ec96d96f1r173,lp1ec96d96f1r30,lp1ec96d96f1r213],[20,113846412260,19050021760,2043025740,71939631532,268617439784,101756119048,155386422468,200,7826148260,30662788480,203890865588,178454250128,-238833283824,33624818609,6381551400,322280145180,238833283824]⟩]
private theorem lp1ec96d96f1k12:FQ.allOk 17 lp1ec96d96f1c12=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c13:List FQ.C:=[⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r112,lp1ec96d96f1r158,lp1ec96d96f1r207,lp1ec96d96f1r172,lp1ec96d96f1r173,lp1ec96d96f1r162,lp1ec96d96f1r214],[20,113846412260,19050021760,2043025740,250393881660,90163189656,101756119048,155386422468,200,7826148260,143825895052,178454250128,203890865588,-238833283824,33624818609,6381551400,30662788480,238833283824]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r215,lp1ec96d96f1r207,lp1ec96d96f1r216,lp1ec96d96f1r81,lp1ec96d96f1r185,lp1ec96d96f1r191],[20,113846412260,310772915356,29784155960,162135152744,95007388772,200,7826148260,30662788480,213082605204,178454250128,203890865588,60379033696,-238833283824,33624818609,19050021760,2043025740,6381551400]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r44,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r175,lp1ec96d96f1r82,lp1ec96d96f1r176,lp1ec96d96f1r217],[4,22769282452,3810004352,126688488336,94392728016,43055028564,53781089248,40,1565229652,6132557696,21485343012,177001001644,50078776332,-115878071028,18076866099,408605148,1276310280,113519023772]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r175,lp1ec96d96f1r82,lp1ec96d96f1r176,lp1ec96d96f1r177,lp1ec96d96f1r91,lp1ec96d96f1r30,lp1ec96d96f1r218],[4,22769282452,3810004352,50078776332,100538430728,10726060684,40,1565229652,6132557696,45465196716,145685533844,-8813678525,408605148,1276310280,155386422468,159999988000,64456029036,45465196716]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r158,lp1ec96d96f1r207,lp1ec96d96f1r175,lp1ec96d96f1r82,lp1ec96d96f1r176,lp1ec96d96f1r91,lp1ec96d96f1r30,lp1ec96d96f1r219,lp1ec96d96f1r220],[8,45538564904,7620008704,100157552664,201076861456,21452121368,80,3130459304,12265115392,19401777248,-64456029036,21219248567,817210296,2552620560,319999976000,128912058072,64456029036,155386422468]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r100,lp1ec96d96f1r158,lp1ec96d96f1r207,lp1ec96d96f1r175,lp1ec96d96f1r82,lp1ec96d96f1r176,lp1ec96d96f1r91,lp1ec96d96f1r162,lp1ec96d96f1r214],[20,113846412260,19050021760,250393881660,90163189656,101756119048,155386422468,200,7826148260,322280145180,203890865588,-238833283824,33624818609,2043025740,6381551400,178454250128,30662788480,238833283824]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r158,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r175,lp1ec96d96f1r82,lp1ec96d96f1r176,lp1ec96d96f1r104,lp1ec96d96f1r221,lp1ec96d96f1r30],[20,113846412260,19050021760,340557071316,101756119048,155386422468,200,7826148260,30662788480,203890865588,250393881660,-238833283824,33624818609,2043025740,6381551400,-71939631532,-238833283824,322280145180]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r222,lp1ec96d96f1r181,lp1ec96d96f1r159,lp1ec96d96f1r223,lp1ec96d96f1r207,lp1ec96d96f1r224,lp1ec96d96f1r168,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r227],[12,68307847356,1225815444,68387773548,315002726100,32178182052,120,96270684,49124634796,235146955492,130205038000,364583841248,48932093428,372612951732,-72627759663,11430013056,3828930840,4599418272]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r44,lp1ec96d96f1r184,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r87,lp1ec96d96f1r158,lp1ec96d96f1r223,lp1ec96d96f1r224,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r92,lp1ec96d96f1r228,lp1ec96d96f1r229,lp1ec96d96f1r230],[44,250462106972,4494656628,35996755192,605805574132,117986667524,440,354508159698,114557762172,179216076676,431959819772,-96950463775,41910047872,14039413080,287050025042,68157344104,866397304536,17217526172]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r87,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r92,lp1ec96d96f1r231,lp1ec96d96f1r232,lp1ec96d96f1r233,lp1ec96d96f1r91,lp1ec96d96f1r234],[124,705847756012,12666759588,332507881204,1240,999068450058,1399846605448,3393126000298,8483661353368,-1348590214755,118110134912,39565618680,808959161482,2317759819818,107536618048,2165164358974,3560153022552,166551116884]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r87,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r92,lp1ec96d96f1r231,lp1ec96d96f1r233,lp1ec96d96f1r91,lp1ec96d96f1r235],[4,22769282452,408605148,114534805368,100538430728,10726060684,40,32228014518,22732598358,100220337128,-8813678525,3810004352,1276310280,26095456822,22732598358,87188627394,159999988000,1565229652]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r74,lp1ec96d96f1r159,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r232,lp1ec96d96f1r233,lp1ec96d96f1r104,lp1ec96d96f1r221,lp1ec96d96f1r30],[4,22769282452,408605148,304438399876,10726060684,40,6132557696,236769791840,76769789756,208294719924,-16639826785,3810004352,1276310280,782614826,186691015508,-76769803840,68943641496,64456029036]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r87,lp1ec96d96f1r223,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r92,lp1ec96d96f1r236,lp1ec96d96f1r237,lp1ec96d96f1r91,lp1ec96d96f1r233],[36,204923542068,3677446332,500574883660,96534546156,360,290052130662,300744703608,831798776484,953415002244,-149758441065,34290039168,11486792520,234859111398,256025092400,7043533434,1836895653080,298362923964]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r44,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r87,lp1ec96d96f1r159,lp1ec96d96f1r223,lp1ec96d96f1r207,lp1ec96d96f1r168,lp1ec96d96f1r225,lp1ec96d96f1r81,lp1ec96d96f1r226,lp1ec96d96f1r92,lp1ec96d96f1r238,lp1ec96d96f1r239],[12,68307847356,1225815444,229160323676,4475089716,32178182052,120,96684043554,484475053716,229160292608,564548125056,376720500916,-73397925135,11430013056,3828930840,78286370466,146411197548,4695688956]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r222,lp1ec96d96f1r87,lp1ec96d96f1r181,lp1ec96d96f1r159,lp1ec96d96f1r223,lp1ec96d96f1r207,lp1ec96d96f1r224,lp1ec96d96f1r168,lp1ec96d96f1r240,lp1ec96d96f1r241],[12,68307847356,11430013056,1225815444,99050562028,25239374964,32178182052,120,4695688956,18397673088,52190913644,109429522724,53548066800,113148975712,79594881908,176371105460,35832413487,3828930840]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r71,lp1ec96d96f1r80,lp1ec96d96f1r222,lp1ec96d96f1r87,lp1ec96d96f1r181,lp1ec96d96f1r159,lp1ec96d96f1r223,lp1ec96d96f1r207,lp1ec96d96f1r224,lp1ec96d96f1r168,lp1ec96d96f1r165,lp1ec96d96f1r242],[12,68307847356,11430013056,1225815444,99050562028,25239374964,32178182052,120,4695688956,18397673088,52190913644,109429522724,53548066800,113148975712,79594881908,176371105460,3828930840,35832413487]⟩]
private theorem lp1ec96d96f1k13:FQ.allOk 17 lp1ec96d96f1c13=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c14:List FQ.C:=[⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r181,lp1ec96d96f1r223,lp1ec96d96f1r215,lp1ec96d96f1r207,lp1ec96d96f1r224,lp1ec96d96f1r243,lp1ec96d96f1r202,lp1ec96d96f1r244],[24,22860026112,2451630888,383052570214,133215334914,107741965791,39429954705,240,9391377912,36795346176,128912058072,16245724627,66334187595,-146509071786,102007825182,-166085894320,-136615694712,7657861680]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r181,lp1ec96d96f1r223,lp1ec96d96f1r215,lp1ec96d96f1r207,lp1ec96d96f1r224,lp1ec96d96f1r203,lp1ec96d96f1r204,lp1ec96d96f1r244],[24,22860026112,2451630888,383052570214,133215334914,107741965791,39429954705,240,9391377912,36795346176,128912058072,16245724627,66334187595,-146509071786,102007825182,-120547329416,45538564904,7657861680]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r155,lp1ec96d96f1r156,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r181,lp1ec96d96f1r223,lp1ec96d96f1r215,lp1ec96d96f1r207,lp1ec96d96f1r224,lp1ec96d96f1r245,lp1ec96d96f1r205,lp1ec96d96f1r244],[24,22860026112,2451630888,383052570214,133215334914,107741965791,39429954705,240,9391377912,36795346176,128912058072,16245724627,66334187595,-146509071786,102007825182,29470199608,136615694712,7657861680]⟩]
private theorem lp1ec96d96f1k14:FQ.allOk 17 lp1ec96d96f1c14=true:=by decide +kernel
@[reducible] private noncomputable def lp1ec96d96f1c15:List FQ.C:=[⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r166,lp1ec96d96f1r81,lp1ec96d96f1r185,lp1ec96d96f1r246,lp1ec96d96f1r187,lp1ec96d96f1r247],[5,28461603065,62598470415,22540797414,15094758424,25439029762,38846605617,50,1956537065,7665697120,53270651301,44613562532,50972716397,33624818609,4762505440,510756435,14927080239,1595387850,14927080239]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r166,lp1ec96d96f1r248,lp1ec96d96f1r190,lp1ec96d96f1r82,lp1ec96d96f1r191,lp1ec96d96f1r247],[5,28461603065,62598470415,22540797414,15094758424,25439029762,38846605617,50,1956537065,7665697120,53270651301,44613562532,50972716397,33624818609,14927080239,4762505440,510756435,1595387850,14927080239]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r69,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r75,lp1ec96d96f1r181,lp1ec96d96f1r158,lp1ec96d96f1r166,lp1ec96d96f1r249,lp1ec96d96f1r190,lp1ec96d96f1r193,lp1ec96d96f1r194,lp1ec96d96f1r247],[5,28461603065,62598470415,22540797414,15094758424,25439029762,38846605617,50,1956537065,7665697120,53270651301,44613562532,50972716397,33624818609,14927080239,4762505440,510756435,1595387850,14927080239]⟩,⟨[lp1ec96d96f1r154,lp1ec96d96f1r120,lp1ec96d96f1r21,lp1ec96d96f1r184,lp1ec96d96f1r26,lp1ec96d96f1r96,lp1ec96d96f1r80,lp1ec96d96f1r73,lp1ec96d96f1r74,lp1ec96d96f1r181,lp1ec96d96f1r147,lp1ec96d96f1r157,lp1ec96d96f1r159,lp1ec96d96f1r250,lp1ec96d96f1r251,lp1ec96d96f1r252,lp1ec96d96f1r197,lp1ec96d96f1r253,lp1ec96d96f1r247],[18,102403567120,187999757570,120948918470,31055833647,79323106725,180,7043533434,27596509632,69853977730,40245098736,102461771034,122950926374,52475653749,17145019584,1838723166,237669431580,5743396260,47700724050]⟩]
private theorem lp1ec96d96f1k15:FQ.allOk 18 lp1ec96d96f1c15=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF12863x215tr0:Rules53 .f 128 ⟨27816122853,25134607682,-39999997000,8813678525,18666627913,-27480306037,-2552620654,0,5692320613,40000000120,391307413,1533139424,-13688785103,10,952501088,102151287,319077570⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit un uv rb ez ezr t0 y0 d0x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw t0 y0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ez ezr erz t0 y0 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez ezr erz t0 y0 d0x0 d2x0
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d0x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d1x2 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz ut av ezr erz t0 y0 d0x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0 d3x0
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.q.ha h.bi h.cz re ut ezr erz t0 y0 d0x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr erz t0 y0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.noGPay with d3x0|⟨d3x0,d3x1⟩|d3x0
      ·exact False.elim (FQ.f8 lp1ec96d96f1k5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw t0 d3x0)
      ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d4x0)
       ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d2x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz t0 y0 d0x0 d1x3 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz t0 y0 d0x0 d2x0 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d5x0)
        ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz t0 y0 d0x0 d2x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut erz t0 y0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d2x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz t0 y0 d0x0 d1x3 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ue erz t0 y0 d0x0 d1x3 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.limit re ut ez erz t0 y0 d0x0 d2x0 d4x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb t0 y0 d1x3 d2x0 d2x1 d2x5 ve vr
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz t0 y0 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ez ezr erz t0 y0 d0x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d0x0 d3x0)
      ·exact False.elim (FQ.f3 lp1ec96d96f1k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz t0 y0 d0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ez ezr erz t0 y0 d0x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz re ut ez ezr erz t0 y0 d0x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz t0 y0 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1ec96d96f1k0 1 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor ur erz t0 y0 d1x1
  ·have tf:4*(k-r+w)≤ -128:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp1ec96d96f1k4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hK h.bi h.cz h.pay.pos ut ez kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp1ec96d96f1k0 0 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hK h.so h.cz h.pay.pos ut ay ez y0 d0x0 d1x0 d2x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.floor ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.floor ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut tf y0 d0x0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp1ec96d96f1k4 0 h.q.hv.1 ez kwz tf d3x0)
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact False.elim (FQ.f2 lp1ec96d96f1k1 0 d1x0 d2x0 d4x0)
       ·rcases splitMultiple53 hb0 (by decide) (-2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz h.pay.pos ez kwz y0 d0x0 d2x0 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos y0 d0x0 d2x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ez tf y0 d2x0 d4x0 d6x0
     ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp1ec96d96f1k0 1 d1x0 d3x0)
      ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp1ec96d96f1k4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk kwz y0 d0x0 d2x0 d2x2 d3x1 d6x0 d7x0
          ·rcases step53 T (10) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz uk y0 d0x0 d2x0 d2x2 d3x1 d4x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y0 d0x0 d4x0 d7x0 d8x0
         ·exact False.elim (FQ.f2 lp1ec96d96f1k1 1 d2x0 d5x0 d6x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp1ec96d96f1k1 2 um d5x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos um uk ez kwz y0 d0x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y0 d0x0 d4x0 d6x0 d7x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·rcases splitGap53 h.q.hp (by decide) (16) with d2x0|d2x0
     ·exact False.elim (FQ.f5 lp1ec96d96f1k3 0 tf d0x0 ve d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1ec96d96f1k7 12 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz y0 d0x0 d0x5 ve d1x1 d2x0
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
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 8 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 8 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1ec96d96f1k0 1 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 9 ζ h.q.hL h.q.hX h.q.he.1 h.b0 h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 9 ζ h.q.hL h.q.hX h.q.he.1 h.b0 h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d0x0 d0x1 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1ec96d96f1k15 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1ec96d96f1k15 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1ec96d96f1k15 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 11 ζ h.q.hc h.q.he.1 h.q.hi h.so h.cz h.pay.pos ut uk ur ie hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1ec96d96f1k15 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 8 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1ec96d96f1k0 2 g0x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 9 ζ h.q.he.1 h.q.hi h.so h.cz h.pay.pos ut uk ur ie hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 10 ζ h.q.he.1 h.q.hi h.so h.cz h.pay.pos ut uk ur ie hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 11 ζ h.q.he.1 h.q.hi h.so h.cz h.pay.pos ut uk ur cm ie hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact False.elim (FQ.f8 lp1ec96d96f1k5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp1ec96d96f1k5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp1ec96d96f1k5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp1ec96d96f1k6 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 d1x0 d2x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
       ·exact False.elim (FQ.f2 lp1ec96d96f1k1 3 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax1 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 d1x0 d2x1
      ·exact False.elim (FQ.f9 lp1ec96d96f1k6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1ec96d96f1k11 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp1ec96d96f1k0 1 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 7 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp1ec96d96f1k6 2 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut hg lm high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 9 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 11 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp1ec96d96f1k4 1 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 12 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp1ec96d96f1k4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp1ec96d96f1k14 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF12863x215tr0
