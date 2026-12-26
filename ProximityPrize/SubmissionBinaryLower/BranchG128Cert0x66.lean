import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5401753 (.v 3))) (.mul 6883809 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3330223) (.sub (.v 7) (.v 5)))) (.mul 223327 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 348395 (.v 11))) (.mul 250498 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.neg (.v 13)) (.v 11)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr18:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 13)
private noncomputable def fr19:FQ.R:=.le (.mul (-4) (.v 13)) (.v 12)
private noncomputable def fr20:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr22:FQ.R:=.le (.mul (-8) (.v 13)) (.v 12)
private noncomputable def fr23:FQ.R:=.le (.mul 3 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-12) (.v 13)) (.v 12)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr26:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr28:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 13))
private noncomputable def fr29:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr30:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5401753 (.v 3))) (.mul 6883809 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3330223) (.sub (.v 7) (.v 5)))) (.mul 223327 (.v 8))) (.mul 15692015 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3648014) (.v 14))) (.mul 20 (.v 10))) (.mul 348395 (.v 11))) (.mul 250498 (.v 12))) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr32:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 13) (.v 14)
private noncomputable def fr34:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.add (.mul (-12) (.v 13)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr36:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr37:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr38:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr39:FQ.R:=.le (.sub (.add (.v 3) (.v 7)) (.v 6)) (.mul 2 (.k 86))
private noncomputable def fr40:FQ.R:=.le (.sub (.v 14) (.v 13)) (.v 8)
private noncomputable def fr41:FQ.R:=.le (.mul 2 (.add (.k 86) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr42:FQ.R:=.le (.v 13) (.mul 16 (.k 8))
private noncomputable def fr43:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 13)
private noncomputable def fr44:FQ.R:=.le (.mul 2 (.v 13)) (.v 14)
private noncomputable def fr45:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.v 3)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.v 3)
private noncomputable def fr48:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr49:FQ.R:=.le (.add (.v 13) (.v 6)) (.v 4)
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr51:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 13))) (.v 12)
private noncomputable def fr52:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr53:FQ.R:=.le (.mul 5 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr54:FQ.R:=.le (.mul 7 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr55:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr56:FQ.R:=.le (.v 16) (.v 13)
private noncomputable def fr57:FQ.R:=.le (.mul (-5) (.v 13)) (.v 12)
private noncomputable def fr58:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr59:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr60:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr61:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr62:FQ.R:=.le (.v 16) (.mul 2 (.v 13))
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.v 13)) (.v 11)
private noncomputable def fr64:FQ.R:=.le (.mul 2 (.v 13)) (.v 12)
private noncomputable def fr65:FQ.R:=.le (.v 15) (.mul 2 (.v 13))
private noncomputable def fr66:FQ.R:=.le (.sub (.v 16) (.v 13)) (.v 11)
private noncomputable def fr67:FQ.R:=.le (.v 16) (.mul 3 (.v 13))
private noncomputable def fr68:FQ.R:=.le (.mul 9 (.v 13)) (.v 12)
private noncomputable def fr69:FQ.R:=.le (.sub (.v 15) (.v 13)) (.v 11)
private noncomputable def fr70:FQ.R:=.le (.v 15) (.mul 3 (.v 13))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr72:FQ.R:=.eq (.v 14) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr74:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def fr75:FQ.R:=.le (.add (.mul (-3) (.v 13)) (.mul 3 (.v 15))) (.v 12)
private noncomputable def fr76:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr78:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr79:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr80:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fr81:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr82:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr83:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def fr84:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def fr85:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr86:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr87:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 15)) (.v 4))
private noncomputable def fr88:FQ.R:=.le (.mul (-9) (.v 13)) (.v 12)
private noncomputable def fr89:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 13))
private noncomputable def fr90:FQ.R:=.le (.mul (-6) (.v 13)) (.v 12)
private noncomputable def fr91:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 13))
private noncomputable def fr92:FQ.R:=.le (.mul (-3) (.v 13)) (.v 12)
private noncomputable def fr93:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 13))
private noncomputable def fr94:FQ.R:=.le (.mul 0 (.v 13)) (.v 12)
private noncomputable def fr95:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr96:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr97:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr98:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 13))
private noncomputable def fr99:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr102:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr103:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr104:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr105:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr107:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr108:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr109:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr110:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr111:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr112:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr113:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr114:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr115:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr116:FQ.R:=.le (.mul 8 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr117:FQ.R:=.eq (.v 14) (.mul 2 (.v 13))
private noncomputable def fr118:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr119:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 13))
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 13))
private noncomputable def fr121:FQ.R:=.le (.mul 11 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr122:FQ.R:=.eq (.v 14) (.mul 3 (.v 13))
private noncomputable def fr123:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 13))
private noncomputable def fr124:FQ.R:=.le (.mul 17 (.v 13)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fr126:FQ.R:=.le (.mul 4 (.v 13)) (.v 8)
private noncomputable def fr127:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5365409 (.v 3))) (.mul 6920154 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3297484) (.sub (.v 7) (.v 5)))) (.mul 150898 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 327308 (.v 11))) (.mul 253499 (.v 12))) (.k 0)
private noncomputable def fr128:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 5365409 (.v 3))) (.mul 6920154 (.sub (.v 4) (.v 5)))) (.mul (-12284962) (.v 6))) (.mul (-3297484) (.sub (.v 7) (.v 5)))) (.mul 150898 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3590669) (.v 14))) (.mul 20 (.v 10))) (.mul 327308 (.v 11))) (.mul 253499 (.v 12))) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr130:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr131:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr132:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr133:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.v 4)
private noncomputable def fr135:FQ.R:=.le (.add (.mul 2 (.v 5)) (.v 6)) (.add (.v 3) (.v 1))
private noncomputable def fr136:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 86))
private noncomputable def fr137:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr138:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr140:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 79))
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.add (.k 79) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr142:FQ.R:=.le (.v 13) (.mul 16 (.k 9))
private noncomputable def fr143:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 13)
private noncomputable def fr144:FQ.R:=.le (.v 4) (.k 177)
private noncomputable def fr145:FQ.R:=.le (.add (.k 177) (.k 1)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.v 13) (.mul 16 (.k 10))
private noncomputable def fr147:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 13)
private noncomputable def fr148:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr149:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr150:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr151:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr153:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr154:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr155:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr156:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr157:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr158:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr159:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr160:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr161:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr162:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr164:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr165:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 46)))
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.neg (.k 46)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6)))
private noncomputable def fr167:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr168:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.k 1))
private noncomputable def fr169:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr170:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr171:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.add (.sub (.sub (.v 4) (.mul 2 (.v 2))) (.v 6)) (.mul 3 (.v 3)))
private noncomputable def fr173:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr174:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr175:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr176:FQ.R:=.eq (.v 6) (.mul 2 (.v 5))
private noncomputable def fr177:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr178:FQ.R:=.le (.sub (.sub (.v 2) (.v 6)) (.v 3)) (.mul 2 (.neg (.k 43)))
private noncomputable def fr179:FQ.R:=.le (.v 5) (.mul 16 (.k 8))
private noncomputable def fr180:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr181:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 3)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr182:FQ.R:=.eq (.v 7) (.mul 2 (.v 6))
private noncomputable def fr183:FQ.R:=.le (.mul 11 (.v 6)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr184:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr185:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 6)
private noncomputable def fr186:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 52))
private noncomputable def fr187:FQ.R:=.le (.mul 4 (.add (.k 52) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.add (.neg (.k 43)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr189:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr190:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 13))
private noncomputable def fr192:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 73296875 (.sub (.v 0) (.v 1))) (.mul 31644963 (.v 1))) (.mul (-40885418) (.v 2))) (.mul 9973636 (.v 3))) (.mul 23064221 (.sub (.v 4) (.v 5)))) (.mul (-11448876) (.v 6))) (.mul (-11202962) (.sub (.v 7) (.v 5)))) (.mul (-5930454) (.sub (.add (.sub (.v 13) (.v 14)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 705127 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 899566 (.v 11))) (.mul 395728 (.v 12))) (.k 0)
private noncomputable def fr193:FQ.R:=.le (.sub (.v 13) (.v 14)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr194:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 73296875 (.sub (.v 0) (.v 1))) (.mul 31644963 (.v 1))) (.mul (-40885418) (.v 2))) (.mul 9973636 (.v 3))) (.mul 23064221 (.sub (.v 4) (.v 5)))) (.mul (-11448876) (.v 6))) (.mul (-11202962) (.sub (.v 7) (.v 5)))) (.mul (-5930454) (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 705127 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 899566 (.v 11))) (.mul 395728 (.v 12))) (.k 0)
private noncomputable def fr195:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr196:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr198:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 73296875 (.sub (.v 0) (.v 1))) (.mul 31644963 (.v 1))) (.mul (-40885418) (.v 2))) (.mul 9973636 (.v 3))) (.mul 23064221 (.sub (.v 4) (.v 5)))) (.mul (-11448876) (.v 6))) (.mul (-11202962) (.sub (.v 7) (.v 5)))) (.mul (-5930454) (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 705127 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-7159767) (.v 14))) (.mul 20 (.v 10))) (.mul 899566 (.v 11))) (.mul 395728 (.v 12))) (.k 0)
private noncomputable def fr199:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr200:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr201:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr202:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr203:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 73296875 (.sub (.v 0) (.v 1))) (.mul 31644963 (.v 1))) (.mul (-40885418) (.v 2))) (.mul 9973636 (.v 3))) (.mul 23064221 (.sub (.v 4) (.v 5)))) (.mul (-11448876) (.v 6))) (.mul (-11202962) (.sub (.v 7) (.v 5)))) (.mul (-5930454) (.sub (.add (.sub (.v 15) (.v 17)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 705127 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-7159767) (.v 14))) (.mul 20 (.v 10))) (.mul 899566 (.v 11))) (.mul 395728 (.v 12))) (.k 0)
private noncomputable def fr204:FQ.R:=.le (.sub (.v 15) (.v 17)) (.v 15)
private noncomputable def fr205:FQ.R:=.le (.sub (.v 15) (.v 17)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr206:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr207:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 1))
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr209:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr210:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr211:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def fr212:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6)) (.mul 2 (.k 6))
private noncomputable def fr213:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr214:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr215:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr216:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr217:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 7)))
private noncomputable def fr218:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def fr219:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr220:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr221:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr222:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr223:FQ.R:=.le (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2))) (.mul 4 (.k 25))
private noncomputable def fr224:FQ.R:=.le (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2))) (.mul 4 (.k 22))
private noncomputable def fr225:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 4)
private noncomputable def fr226:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 0))
private noncomputable def fr227:FQ.R:=.eq (.v 4) (.v 3)
private noncomputable def fr228:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 7)))
private noncomputable def fr229:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr230:FQ.R:=.le (.v 3) (.mul 16 (.k 9))
private noncomputable def fr231:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr232:FQ.R:=.le (.v 7) (.v 8)
private noncomputable def fr233:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr234:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 4))
private noncomputable def fr235:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.v 7))
private noncomputable def fr236:FQ.R:=.le (.add (.add (.v 3) (.v 9)) (.mul 2 (.v 5))) (.mul 4 (.k 25))
private noncomputable def fr237:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 7)
private noncomputable def fr238:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr239:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr240:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 7)
private noncomputable def fr241:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 9)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr242:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 21))
private noncomputable def fr243:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def fr244:FQ.R:=.le (.add (.add (.v 0) (.v 6)) (.mul 2 (.v 2))) (.mul 4 (.k 25))
private noncomputable def fr245:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr246:FQ.R:=.le (.sub (.sub (.v 0) (.v 4)) (.v 1)) (.mul 2 (.neg (.k 24)))
private noncomputable def fr247:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6)) (.mul 2 (.k 8))
private noncomputable def fr248:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 24))
private noncomputable def fr249:FQ.R:=.le (.mul 4 (.add (.k 24) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr250:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr251:FQ.R:=.le (.sub (.sub (.v 4) (.v 14)) (.v 6)) (.mul 2 (.neg (.k 24)))
private noncomputable def fr252:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr253:FQ.R:=.le (.sub (.sub (.v 4) (.v 8)) (.v 5)) (.mul 2 (.neg (.k 24)))
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 24)))
private noncomputable def fr255:FQ.R:=.le (.v 4) (.mul 16 (.k 10))
private noncomputable def fr256:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 26))
private noncomputable def fr257:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr258:FQ.R:=.le (.mul 4 (.add (.k 26) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr259:FQ.R:=.le (.v 3) (.mul 16 (.k 11))
private noncomputable def fr260:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 13)
private noncomputable def fr261:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr262:FQ.R:=.le (.mul 2 (.add (.neg (.k 24)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr263:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr264:FQ.R:=.le (.mul 2 (.add (.neg (.k 7)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6)))
private noncomputable def fr265:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr266:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def fr267:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 6 (.v 4))
private noncomputable def fr268:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr269:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr270:FQ.R:=.le (.v 4) (.mul 16 (.k 8))
private noncomputable def fr271:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 30))
private noncomputable def fr272:FQ.R:=.le (.mul 4 (.add (.k 30) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr273:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr274:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr275:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr276:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr277:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def fr278:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 7)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr279:FQ.R:=.le (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3))) (.mul 4 (.k 21))
private noncomputable def fr280:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr281:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr282:FQ.R:=.le (.mul 4 (.add (.k 21) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr283:FQ.R:=.le (.v 3) (.mul 16 (.k 8))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr285:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 3))
private noncomputable def fr286:FQ.R:=.eq (.v 6) (.v 5)
private noncomputable def fr287:FQ.R:=.le (.sub (.sub (.v 2) (.v 6)) (.v 3)) (.mul 2 (.neg (.k 25)))
private noncomputable def fr288:FQ.R:=.le (.v 5) (.mul 16 (.k 9))
private noncomputable def fr289:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr290:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 4))
private noncomputable def fr291:FQ.R:=.eq (.v 7) (.v 6)
private noncomputable def fr292:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.v 6))
private noncomputable def fr293:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr294:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 6)
private noncomputable def fr295:FQ.R:=.le (.v 2) (.k 133)
private noncomputable def fr296:FQ.R:=.le (.add (.k 133) (.k 1)) (.v 3)
private noncomputable def fr297:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 5)
private noncomputable def fr298:FQ.R:=.le (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3))) (.mul 4 (.k 29))
private noncomputable def fr299:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 29))
private noncomputable def fr300:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.k 1))
private noncomputable def fr301:FQ.R:=.le (.mul 4 (.add (.k 29) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr302:FQ.R:=.le (.add (.sub (.sub (.v 5) (.mul 2 (.v 3))) (.v 8)) (.mul 3 (.v 4))) (.mul 2 (.k 1))
private noncomputable def fr303:FQ.R:=.le (.sub (.sub (.v 3) (.v 7)) (.v 4)) (.mul 2 (.neg (.k 33)))
private noncomputable def fr304:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 41))
private noncomputable def fr305:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 33)))
private noncomputable def fr306:FQ.R:=.le (.mul 4 (.add (.k 41) (.k 1))) (.add (.add (.v 0) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr307:FQ.R:=.le (.v 4) (.mul 16 (.k 12))
private noncomputable def fr308:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 6)
private noncomputable def fr309:FQ.R:=.le (.v 2) (.k 173)
private noncomputable def fr310:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 3)
private noncomputable def fr311:FQ.R:=.le (.v 13) (.mul 16 (.k 13))
private noncomputable def fr312:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 6)
private noncomputable def fr313:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 47))
private noncomputable def fr314:FQ.R:=.le (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 5))) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr315:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.add (.add (.v 0) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr316:FQ.R:=.le (.v 4) (.mul 16 (.k 14))
private noncomputable def fr317:FQ.R:=.le (.sub (.sub (.v 3) (.v 7)) (.v 4)) (.mul 2 (.neg (.k 41)))
private noncomputable def fr318:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 51))
private noncomputable def fr319:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 41)))
private noncomputable def fr320:FQ.R:=.le (.mul 4 (.add (.k 51) (.k 1))) (.add (.add (.v 0) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr321:FQ.R:=.le (.v 4) (.mul 16 (.k 15))
private noncomputable def fr322:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 13)
private noncomputable def fr323:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def fr324:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6))) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr325:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr326:FQ.R:=.le (.v 5) (.mul 16 (.k 16))
private noncomputable def fr327:FQ.R:=.le (.sub (.sub (.v 0) (.v 4)) (.v 1)) (.mul 2 (.neg (.k 46)))
private noncomputable def fr328:FQ.R:=.le (.v 3) (.mul 16 (.k 17))
private noncomputable def fr329:FQ.R:=.le (.sub (.sub (.v 3) (.v 7)) (.v 4)) (.mul 2 (.neg (.k 49)))
private noncomputable def fr330:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 61))
private noncomputable def fr331:FQ.R:=.le (.sub (.sub (.v 1) (.v 5)) (.v 2)) (.mul 2 (.neg (.k 49)))
private noncomputable def fr332:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.add (.v 0) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr333:FQ.R:=.le (.v 4) (.mul 16 (.k 18))
private noncomputable def fr334:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 6)
private noncomputable def fr335:FQ.R:=.le (.v 2) (.k 253)
private noncomputable def fr336:FQ.R:=.le (.add (.k 253) (.k 1)) (.v 3)
private noncomputable def fr337:FQ.R:=.le (.v 13) (.mul 16 (.k 19))
private noncomputable def fr338:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 13)
private noncomputable def fr339:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))) (.v 3)) (.mul 2 (.k 0))
private noncomputable def fr340:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 4)
private noncomputable def fr341:FQ.R:=.le (.mul 2 (.add (.neg (.k 49)) (.k 1))) (.sub (.sub (.v 2) (.v 5)) (.v 3))
private noncomputable def fr342:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 4)
private noncomputable def fr343:FQ.R:=.le (.mul 2 (.add (.neg (.k 46)) (.k 1))) (.sub (.sub (.v 2) (.v 5)) (.v 3))
private noncomputable def fr344:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 4)
private noncomputable def fr345:FQ.R:=.le (.mul 2 (.add (.neg (.k 41)) (.k 1))) (.sub (.sub (.v 2) (.v 5)) (.v 3))
private noncomputable def fr346:FQ.R:=.le (.sub (.sub (.v 4) (.v 14)) (.v 6)) (.mul 2 (.neg (.k 33)))
private noncomputable def fr347:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr348:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 13)
private noncomputable def fr349:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 34))
private noncomputable def fr350:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr351:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr352:FQ.R:=.le (.mul 4 (.add (.k 34) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr353:FQ.R:=.le (.v 5) (.mul 16 (.k 13))
private noncomputable def fr354:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 13)
private noncomputable def fr355:FQ.R:=.le (.v 7) (.k 299)
private noncomputable def fr356:FQ.R:=.le (.add (.k 299) (.k 1)) (.v 7)
private noncomputable def fr357:FQ.R:=.le (.v 13) (.mul 16 (.k 14))
private noncomputable def fr358:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 13)
private noncomputable def fr359:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr360:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr361:FQ.R:=.le (.mul 2 (.add (.neg (.k 33)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr362:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr363:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 1)))
private noncomputable def fr364:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 15)) (.mul 3 (.v 6)))
private noncomputable def fr365:FQ.R:=.le (.v 2) (.k 181)
private noncomputable def fr366:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 3)
private noncomputable def fr367:FQ.R:=.eq (.v 4) (.mul 2 (.v 3))
private noncomputable def fr368:FQ.R:=.le (.sub (.sub (.v 0) (.v 4)) (.v 1)) (.mul 2 (.neg (.k 49)))
private noncomputable def fr369:FQ.R:=.le (.sub (.sub (.v 0) (.v 4)) (.v 1)) (.mul 2 (.neg (.k 54)))
private noncomputable def fr370:FQ.R:=.le (.v 3) (.mul 16 (.k 10))
private noncomputable def fr371:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 6)
private noncomputable def fr372:FQ.R:=.le (.v 2) (.k 249)
private noncomputable def fr373:FQ.R:=.le (.add (.k 249) (.k 1)) (.v 3)
private noncomputable def fr374:FQ.R:=.le (.v 13) (.mul 16 (.k 11))
private noncomputable def fr375:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 6)
private noncomputable def fr376:FQ.R:=.le (.add (.add (.v 2) (.v 8)) (.mul 2 (.v 4))) (.mul 4 (.k 68))
private noncomputable def fr377:FQ.R:=.le (.mul 4 (.add (.k 68) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr378:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr379:FQ.R:=.le (.v 13) (.mul 16 (.k 12))
private noncomputable def fr380:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 5)
private noncomputable def fr381:FQ.R:=.le (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3))) (.mul 4 (.k 69))
private noncomputable def fr382:FQ.R:=.le (.mul 4 (.add (.k 69) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr383:FQ.R:=.le (.v 3) (.mul 16 (.k 13))
private noncomputable def fr384:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 5)
private noncomputable def fr385:FQ.R:=.le (.mul 2 (.add (.neg (.k 54)) (.k 1))) (.sub (.sub (.v 2) (.v 6)) (.v 3))
private noncomputable def fr386:FQ.R:=.le (.mul 2 (.add (.neg (.k 54)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr387:FQ.R:=.le (.mul 2 (.add (.neg (.k 49)) (.k 1))) (.sub (.sub (.v 4) (.v 14)) (.v 6))
private noncomputable def fr388:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 64))
private noncomputable def fr389:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr390:FQ.R:=.eq (.v 6) (.mul 3 (.v 5))
private noncomputable def fr391:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr392:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 72))
private noncomputable def fr393:FQ.R:=.le (.mul 4 (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr394:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 80))
private noncomputable def fr395:FQ.R:=.le (.mul 4 (.add (.k 80) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr396:FQ.R:=.le (.v 5) (.mul 16 (.k 10))
private noncomputable def fr397:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 88))
private noncomputable def fr398:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr399:FQ.R:=.le (.v 5) (.mul 16 (.k 11))
private noncomputable def fr400:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 96))
private noncomputable def fr401:FQ.R:=.le (.mul 4 (.add (.k 96) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr402:FQ.R:=.le (.v 5) (.mul 16 (.k 12))
private noncomputable def fr403:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 104))
private noncomputable def fr404:FQ.R:=.le (.mul 4 (.add (.k 104) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr405:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 112))
private noncomputable def fr406:FQ.R:=.le (.mul 4 (.add (.k 112) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr407:FQ.R:=.le (.v 5) (.mul 16 (.k 14))
private noncomputable def fr408:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 120))
private noncomputable def fr409:FQ.R:=.le (.mul 4 (.add (.k 120) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr410:FQ.R:=.le (.v 5) (.mul 16 (.k 15))
private noncomputable def fr411:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 128))
private noncomputable def fr412:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr413:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 13)
private noncomputable def fr414:FQ.R:=.le (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 136))
private noncomputable def fr415:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 15)) (.mul 2 (.v 6)))
private noncomputable def fr416:FQ.R:=.eq (.v 5) (.mul 3 (.v 4))
private noncomputable def fr417:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 16 (.v 4))
private noncomputable def fr418:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.add (.v 0) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr419:FQ.R:=.le (.v 4) (.mul 16 (.k 17))
private noncomputable def fr420:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 13)
private noncomputable def fr421:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 144))
private noncomputable def fr422:FQ.R:=.le (.mul 4 (.add (.k 144) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr423:FQ.R:=.le (.v 5) (.mul 16 (.k 18))
private noncomputable def fr424:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 13)
private noncomputable def fr425:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 15)) (.mul 2 (.v 6))) (.mul 4 (.k 152))
private noncomputable def fr426:FQ.R:=.le (.mul 4 (.add (.k 152) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr427:FQ.R:=.le (.v 5) (.mul 16 (.k 19))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr173,fr156],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr155,fr156,fr157],[1,1,1]⟩,⟨[fr219,fr220,fr221],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr45,fr46,fr47],[1,1,1]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr109,fr2,fr110,fr111,fr112,fr113],[2,1,1,1,(-3),1]⟩,⟨[fr2,fr158,fr159,fr112,fr160,fr161,fr162],[1,1,(-1),(-1),1,1,3]⟩,⟨[fr109,fr2,fr110,fr112,fr113,fr111],[2,1,1,(-3),1,1]⟩,⟨[fr189,fr110,fr112,fr113,fr190],[1,1,(-5),1,1]⟩,⟨[fr3,fr222,fr223,fr224,fr225],[16,(-1),4,4,5]⟩,⟨[fr226,fr227,fr228,fr229,fr230],[1,2,2,3,2]⟩,⟨[fr226,fr227,fr228,fr246,fr230],[(-1),1,1,3,1]⟩,⟨[fr155,fr226,fr227,fr257,fr258,fr259],[4,3,2,2,3,2]⟩,⟨[fr131,fr267,fr268,fr269,fr270],[16,1,4,4,6]⟩,⟨[fr155,fr226,fr227,fr281,fr282,fr283],[2,1,2,2,1,2]⟩,⟨[fr226,fr227,fr300,fr301,fr259],[1,2,2,3,2]⟩,⟨[fr226,fr227,fr300,fr327,fr328],[(-1),1,1,3,1]⟩,⟨[fr2,fr133,fr171,fr152,fr339,fr340,fr341],[4,3,2,2,3,3,9]⟩,⟨[fr2,fr133,fr171,fr152,fr339,fr342,fr343],[4,3,2,2,3,3,9]⟩,⟨[fr2,fr133,fr171,fr152,fr339,fr344,fr345],[4,3,2,2,3,3,9]⟩,⟨[fr189,fr110,fr190,fr112,fr113],[1,1,1,(-5),1]⟩,⟨[fr226,fr367,fr300,fr368,fr230],[(-1),1,1,3,2]⟩,⟨[fr226,fr367,fr300,fr369,fr370],[(-1),1,1,3,2]⟩,⟨[fr226,fr367,fr300,fr382,fr383],[1,2,2,3,4]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr131,fr132,fr133,fr134,fr135,fr136,fr137,fr138],[20,27,24,(-3),12,20,(-12),4]⟩,⟨[fr109,fr15,fr169,fr170,fr110,fr171,fr172],[80,24,7,14,3,12,17]⟩,⟨[fr131,fr133,fr243,fr222,fr244,fr137,fr138,fr245],[2,10,(-5),2,12,(-30),10,13]⟩,⟨[fr131,fr133,fr243,fr222,fr254,fr255,fr137,fr138],[10,2,(-6),1,10,3,(-6),2]⟩,⟨[fr109,fr15,fr132,fr133,fr169,fr171,fr152,fr275],[7,6,8,8,2,3,3,12]⟩,⟨[fr131,fr243,fr267,fr305,fr306,fr307],[16,(-4),1,8,4,6]⟩,⟨[fr131,fr133,fr243,fr267,fr314,fr315,fr316],[32,8,(-12),3,8,12,10]⟩,⟨[fr131,fr243,fr267,fr319,fr320,fr321],[16,(-4),1,8,4,6]⟩,⟨[fr131,fr243,fr267,fr331,fr332,fr333],[16,(-4),1,8,4,6]⟩,⟨[fr77,fr189,fr169,fr170,fr129,fr389],[3,3,1,2,1,2]⟩,⟨[fr131,fr243,fr416,fr417,fr418,fr314,fr419],[32,(-12),(-8),3,12,8,24]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr109,fr174,fr175,fr110,fr176,fr112,fr177,fr178,fr179],[3,1,(-1),1,1,(-5),(-1),3,2]⟩,⟨[fr2,fr276,fr277,fr175,fr171,fr278,fr152,fr279,fr280],[16,6,6,(-3),2,6,8,9,12]⟩,⟨[fr109,fr284,fr285,fr175,fr110,fr286,fr171,fr287,fr288],[80,24,7,(-3),3,17,12,51,17]⟩,⟨[fr2,fr277,fr175,fr171,fr278,fr152,fr297,fr298,fr280],[16,6,(-3),2,6,8,6,9,12]⟩,⟨[fr109,fr285,fr175,fr286,fr171,fr152,fr324,fr325,fr326],[9,2,6,8,3,3,2,6,8]⟩,⟨[fr109,fr285,fr350,fr286,fr171,fr152,fr351,fr352,fr353],[193,2,12,40,33,33,66,60,40]⟩,⟨[fr2,fr175,fr176,fr152,fr171,fr324,fr380,fr381],[8,(-9),(-6),4,4,6,12,9]⟩,⟨[fr2,fr175,fr176,fr152,fr171,fr278,fr384,fr385,fr280],[8,3,(-3),4,1,3,6,9,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr391,fr179],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr393,fr288],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr395,fr396],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr398,fr399],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr401,fr402],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr404,fr353],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr406,fr407],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr409,fr410],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr412,fr326],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr422,fr423],[5,3,3,3,1,3,2,3,6]⟩,⟨[fr109,fr77,fr174,fr284,fr285,fr175,fr390,fr426,fr427],[5,3,3,3,1,3,2,3,6]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr76,fr1,fr77,fr78,fr79,fr80,fr81,fr82,fr83],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[fr3,fr76,fr1,fr77,fr78,fr79,fr80,fr81,fr82,fr84],[14,6,1,2,2,1,2,5,(-1),1]⟩,⟨[fr2,fr158,fr180,fr181,fr182,fr183,fr112,fr184,fr185,fr186],[16,24,4,8,8,3,(-56),(-8),17,12]⟩,⟨[fr289,fr290,fr180,fr291,fr292,fr293,fr152,fr294,fr295],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[fr1,fr290,fr180,fr181,fr291,fr292,fr293,fr302,fr303,fr304],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[fr289,fr290,fr180,fr291,fr292,fr293,fr152,fr308,fr309],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[fr2,fr1,fr290,fr180,fr291,fr292,fr293,fr152,fr312,fr313],[20,36,12,36,24,(-9),28,28,30,36]⟩,⟨[fr1,fr290,fr180,fr181,fr291,fr292,fr293,fr302,fr317,fr318],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[fr1,fr290,fr180,fr181,fr291,fr292,fr293,fr302,fr329,fr330],[24,7,4,3,30,(-5),12,13,50,20]⟩,⟨[fr289,fr290,fr180,fr291,fr292,fr293,fr152,fr334,fr335],[14,4,12,8,(-3),6,6,10,12]⟩,⟨[fr289,fr79,fr290,fr180,fr182,fr183,fr152,fr293,fr365],[14,17,4,12,8,3,6,6,12]⟩,⟨[fr289,fr290,fr180,fr182,fr183,fr152,fr293,fr371,fr372],[14,4,12,8,3,6,6,17,12]⟩,⟨[fr2,fr1,fr290,fr180,fr181,fr182,fr183,fr293,fr375,fr376],[176,272,72,244,56,200,75,224,425,300]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr6,fr3,fr100,fr77,fr231,fr232,fr233,fr234,fr235,fr236,fr237],[16,56,24,8,8,8,24,(-4),(-1),20,13]⟩,⟨[fr239,fr3,fr77,fr231,fr232,fr234,fr235,fr240,fr236,fr241],[40,40,16,16,40,(-20),7,5,4,24]⟩,⟨[fr239,fr3,fr77,fr231,fr232,fr234,fr235,fr253,fr241],[7,5,2,2,5,(-3),1,1,3]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,223327,6944050,1199,15675775,20,10003553586,5000000000,3553586,8731376,600,(-5401153),348395,250498]⟩,⟨[fr127,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,150898,7013133,1201,15675775,20,10003622670,5000000000,3622670,8662292,601,(-5364808),327308,253499]⟩]
private theorem frk8:FQ.allOk 13 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr14,fr15,fr2,fr16,fr4,fr5,fr6,fr7,fr17,fr8,fr9,fr18,fr19],[4,893308,1393580,2,27776200,2398,62703100,80,40014209548,20000000000,205,14211946,34927904,(-5401753),1001992]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr17,fr8,fr9,fr20,fr21,fr22],[4,893308,1393580,2,27776200,62703100,80,40014214344,20000000000,1393990,14214344,34925506,2398,(-5401753),1001992]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr17,fr8,fr9,fr20,fr23,fr24],[4,893308,1393580,2,27776200,62703100,80,40014214344,20000000000,2787775,14214344,34925506,2398,5401753,1001992]⟩,⟨[fr0,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr17,fr26,fr10,fr27,fr28,fr29],[4,893308,1393580,62701704,52345122,10357978,80,39985785656,20000000000,2484253,49139848,3853970,24572322,3877833,1001992]⟩,⟨[fr127,fr1,fr14,fr15,fr2,fr16,fr4,fr5,fr6,fr7,fr17,fr8,fr9,fr18,fr19],[4,603592,1309232,2,28052532,2402,62703100,80,40014485876,20000000000,193,14488278,34651572,(-5365409),1013996]⟩,⟨[fr127,fr1,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr17,fr8,fr9,fr20,fr21,fr22],[4,603592,1309232,2,28052532,62703100,80,40014490680,20000000000,1309618,14490680,34649170,2402,(-5365409),1013996]⟩,⟨[fr127,fr1,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr17,fr8,fr9,fr20,fr23,fr24],[4,603592,1309232,2,28052532,62703100,80,40014490680,20000000000,2619043,14490680,34649170,2402,5365409,1013996]⟩,⟨[fr127,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr17,fr26,fr10,fr27,fr28,fr29],[2,301796,654616,31350850,26310727,5040823,40,19992754660,10000000000,1284467,24569924,2203317,12286163,1939083,506998]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr30,fr1,fr14,fr2,fr31,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr34,fr35,fr36],[1,223327,348395,6797517,7759235,15351528,324247,20,10016312298,5000000000,19865884,753281,4107652,3407053,250498,3877833]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr34,fr18,fr24,fr36],[12,2679924,4180740,81570204,153181396,34927904,240,120071599816,60000000000,114242848,69854559,111365704,40884636,1258693,3005976,77570936]⟩,⟨[fr30,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr40,fr17,fr34,fr48,fr49,fr50,fr51,fr12],[12,195615832,153181396,34927904,240,120035125124,60000000000,77768156,2679924,4223598,77359328,41096244,36474692,7759235,3005976,4180740]⟩,⟨[fr30,fr14,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr34,fr48,fr49,fr52,fr51,fr23],[4,1393580,76847912,62703100,80,40069921548,20000000000,84135892,893308,8422015,14143808,13698748,515596,34927904,1001992,8407729]⟩,⟨[fr30,fr14,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr34,fr48,fr49,fr52,fr53,fr19],[4,1393580,76847912,62703100,80,40069921548,20000000000,84135892,893308,21229505,14143808,13698748,515596,34927904,5401753,1001992]⟩,⟨[fr30,fr14,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr34,fr48,fr49,fr52,fr54,fr24],[4,1393580,76847912,62703100,80,40069921548,20000000000,84135892,893308,24017075,14143808,13698748,515596,34927904,5401753,1001992]⟩,⟨[fr30,fr1,fr15,fr2,fr16,fr4,fr25,fr5,fr6,fr7,fr17,fr55,fr71,fr72,fr73,fr68],[6,1339962,20442318,57869559,3597,77849391,16205259,120,59978678484,30000000000,288,1258693,38781871,21888084,2090370,1502988]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr32,fr17,fr34,fr96,fr97,fr72,fr24,fr116],[4,893308,1393580,48308932,62703100,80,39992866208,20000000000,7080552,1395444,20532732,17666604,3452260,28401096,1001992,5401753]⟩,⟨[fr30,fr14,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr34,fr96,fr97,fr122,fr92,fr124],[4,1393580,48308932,62703100,80,39992866208,20000000000,7080552,893308,4013573,20532732,17666604,3452260,27507788,1001992,5401753]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr31,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr35,fr36],[1,150898,327308,12284912,3390463,7896405,15420279,255496,20,10019925271,5000000000,23547941,796367,4165663,253499,3878166]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr18,fr24,fr36],[4,603592,1309232,49139648,13561852,51152576,11550524,80,40037586924,20000000000,52077604,23832695,37719732,409853,1013996,26041204]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr18,fr24,fr41,fr42,fr72],[2,301796,654616,11549222,19801528,25576288,5775262,40,20018793462,10000000000,26038802,3460077,506998,13020602,17380007,7181338]⟩,⟨[fr128,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr40,fr17,fr48,fr49,fr50,fr51,fr12],[4,36857528,39603056,51152576,11550524,80,40037586924,20000000000,52077604,603592,1732858,13759084,12282120,2632135,1013996,1309232]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr48,fr49,fr52,fr51,fr23],[4,1309232,48408052,62704104,62703100,80,40083789020,20000000000,98279700,603592,8831023,13759084,731596,34651572,1013996,8407397]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr48,fr49,fr52,fr53,fr19],[4,1309232,48408052,62704104,62703100,80,40083789020,20000000000,98279700,603592,21589833,13759084,731596,34651572,5365409,1013996]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr48,fr49,fr52,fr54,fr24],[4,1309232,48408052,62704104,62703100,80,40083789020,20000000000,98279700,603592,24208683,13759084,731596,34651572,5365409,1013996]⟩,⟨[fr128,fr1,fr2,fr16,fr4,fr5,fr148,fr6,fr7,fr17,fr59,fr72,fr73,fr68,fr102,fr149],[1,150898,15676026,651,15675775,20,12284912,9996377330,5000000000,54,(-5365409),3590669,327308,253499,24569925,8662893]⟩,⟨[fr128,fr1,fr129,fr3,fr25,fr5,fr6,fr7,fr17,fr55,fr72,fr73,fr68,fr150,fr151,fr152],[3,452694,36854736,51697429,20971570,60,29989131990,15000000000,162,10380231,10772007,981924,760497,42219811,25846913,26055755]⟩,⟨[fr128,fr1,fr129,fr4,fr25,fr5,fr148,fr6,fr7,fr17,fr59,fr72,fr73,fr68,fr102,fr153],[1,150898,5774611,22688908,2887631,20,6510301,9996377330,5000000000,54,409853,3590669,327308,253499,13019401,9900764]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr5,fr6,fr7,fr17,fr59,fr72,fr73,fr68,fr102,fr150,fr154],[1,150898,12284912,15676026,15675775,20,9996377330,5000000000,54,6920154,3590669,327308,253499,24569925,3622670,12285563]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr5,fr100,fr17,fr59,fr72,fr73,fr68,fr103,fr105,fr163,fr164],[1,150898,8662242,15676026,15675775,20,5000000000,54,3297484,3590669,327308,253499,24569925,3622670,3622670,8662893]⟩,⟨[fr128,fr1,fr129,fr2,fr76,fr4,fr5,fr32,fr17,fr96,fr97,fr72,fr98,fr12,fr19,fr99],[12,1810776,127258052,121314712,37157116,188109300,240,43472040,999598,53552486,10080446,83409812,(-16096227),3927696,3041988,60000000000]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr76,fr4,fr5,fr32,fr17,fr96,fr97,fr72,fr54,fr22,fr99],[12,1810776,3927696,127258052,121314712,37157116,188109300,240,43472040,1000177,53552486,10080446,83409812,16096227,3041988,60000000000]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr17,fr96,fr97,fr72,fr24,fr116],[12,1810776,3927696,127258052,84157596,188109300,240,120037157116,60000000000,80629156,4928452,53552486,10080446,83409812,3041988,16096227]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr40,fr17,fr96,fr97,fr122,fr92,fr124],[12,3927696,127258052,84157596,188109300,240,120037157116,60000000000,80629156,1810776,13974315,53552486,10080446,81599036,3041988,16096227]⟩,⟨[fr192,fr1,fr2,fr3,fr4,fr25,fr5,fr193,fr6,fr7,fr8,fr9,fr11,fr12,fr13],[2,1410254,6942987,2936960,73575751,9728073,40,11860908,19972013216,9976278184,9728775,13168977,(-491126),1799132,791456]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr30,fr1,fr14,fr2,fr31,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr35,fr38],[1,223327,348395,10675350,3569,11473695,4202080,20,10008556632,5000000000,476719,3877833,753281,4107652,3407053,250498,3877833]⟩,⟨[fr30,fr1,fr14,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr37,fr17,fr33,fr18,fr24,fr38,fr39],[5,1116635,1741975,29530948,4462632,53954284,24424591,100,50071073749,25000000000,29613893,23014573,40987716,1201288,1252490,29613893,17035265]⟩,⟨[fr30,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr34,fr18,fr24,fr38,fr41,fr42],[24,8361480,377532916,292664044,83554556,480,240083948996,120000000000,45946328,41096244,5359848,168417404,31028793,6011952,41096244,86648132,116893545]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr33,fr34,fr18,fr24,fr38,fr43],[20,4466540,6967900,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,82181592,68141060,15026311,5009960,77570936,67861]⟩,⟨[fr30,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr17,fr34,fr18,fr24,fr38,fr44],[20,6967900,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,4466540,86715993,68141060,15026311,5009960,77570936,86648132]⟩,⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr34,fr59,fr12,fr60,fr57,fr61],[3,669981,20392551,38295349,8731976,60,30017899954,15000000000,28560712,14387589,27841426,10221159,1258693,1045185,9696367,751494,9696367]⟩,⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr34,fr59,fr65,fr63,fr64,fr61],[3,669981,20392551,38295349,8731976,60,30017899954,15000000000,28560712,12042050,27841426,10221159,1258693,9696367,1045185,751494,9696367]⟩,⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr34,fr59,fr69,fr70,fr68,fr61],[3,669981,20392551,38295349,8731976,60,30017899954,15000000000,28560712,7606141,27841426,10221159,1258693,1045185,8651182,751494,9696367]⟩,⟨[fr30,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr40,fr17,fr34,fr55,fr71,fr69,fr44,fr75,fr61],[6,65113209,77849391,16205259,120,59984626308,30000000000,5947824,1339962,3759132,20442318,1258693,25586800,2090370,5849214,1502988,6599334]⟩,⟨[fr30,fr1,fr3,fr25,fr5,fr6,fr7,fr37,fr17,fr33,fr34,fr85,fr86,fr87,fr21,fr12,fr88],[12,2679924,393026424,89961532,240,120082652988,60000000000,41765340,4223598,137902280,89958520,49073884,221483312,(-90839224),53312449,4180740,3005976]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr87,fr89,fr90],[20,4466540,6967900,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,74999,82181592,68141060,(-77570936),15026311,5009960]⟩,⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr87,fr91,fr12,fr92],[20,4466540,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,7046468,82181592,68141060,(-77570936),15026311,6967900,5009960]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr87,fr93,fr94],[20,4466540,6967900,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,82137,82181592,68141060,(-77570936),15026311,5009960]⟩,⟨[fr30,fr1,fr2,fr4,fr5,fr32,fr17,fr34,fr95,fr87,fr96,fr97,fr72,fr98,fr12,fr19,fr99],[4,893308,48308932,62703100,80,14214344,1454,20532732,3566896,10700688,15883156,1668812,28401096,(-5401753),1393580,1001992,20000000000]⟩,⟨[fr30,fr1,fr15,fr2,fr4,fr5,fr100,fr7,fr17,fr87,fr96,fr72,fr98,fr12,fr19,fr101,fr102],[4,893308,6723692,41585240,62703100,80,19992892828,7107172,1454,6904520,21118864,28401096,(-5401753),1393580,1001992,6904520,13804244]⟩,⟨[fr30,fr1,fr2,fr4,fr5,fr100,fr17,fr34,fr87,fr96,fr72,fr98,fr12,fr19,fr103,fr104,fr105],[4,893308,48308932,62703100,80,20000000000,1454,13628212,6904520,28023384,28401096,(-5401753),1393580,1001992,(-27442048),6904520,14214344]⟩,⟨[fr30,fr1,fr2,fr4,fr5,fr100,fr7,fr17,fr34,fr95,fr87,fr72,fr98,fr12,fr19,fr114,fr115],[4,893308,60638502,62703100,80,19992892828,7107172,1454,85950130,21118864,49142248,28401096,(-5401753),1393580,1001992,14214344,12329570]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr5,fr32,fr17,fr34,fr95,fr87,fr96,fr97,fr72,fr54,fr22,fr99],[4,893308,1393580,48308932,62703100,80,14214344,1659,20532732,3566896,10700688,15883156,1668812,28401096,5401753,1001992,20000000000]⟩,⟨[fr30,fr1,fr14,fr15,fr2,fr4,fr5,fr100,fr7,fr17,fr87,fr96,fr72,fr54,fr22,fr101,fr102],[4,893308,1393580,6723692,41585240,62703100,80,19992892828,7107172,1659,6904520,21118864,28401096,5401753,1001992,6904520,13804244]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr5,fr100,fr17,fr34,fr87,fr96,fr72,fr54,fr22,fr103,fr104,fr105],[4,893308,1393580,48308932,62703100,80,20000000000,1659,13628212,6904520,28023384,28401096,5401753,1001992,(-27442048),6904520,14214344]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr17,fr34,fr95,fr87,fr72,fr54,fr22,fr114,fr115],[4,893308,1393580,60638502,62703100,80,19992892828,7107172,1659,85950130,21118864,49142248,28401096,5401753,1001992,14214344,12329570]⟩,⟨[fr30,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr34,fr87,fr117,fr118,fr92,fr119],[20,6967900,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,16061685,68141060,(-77570936),(-86648132),(-4466540),5009960,15026311]⟩,⟨[fr30,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr34,fr87,fr117,fr118,fr92,fr120,fr12],[20,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,8003274,68141060,(-77570936),(-86648132),(-4466540),5009960,15026311,6967900]⟩,⟨[fr30,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr17,fr95,fr87,fr96,fr117,fr118,fr92,fr121,fr102],[4,1393580,20532732,27776200,62703100,80,39985785656,20000000000,4151,6904520,20713560,14214344,27507788,(-893308),1001992,5401753,41422324]⟩,⟨[fr30,fr14,fr2,fr4,fr5,fr100,fr17,fr34,fr87,fr96,fr117,fr118,fr92,fr121,fr103,fr104,fr105],[4,1393580,48308932,62703100,80,20000000000,4151,13628212,6904520,28023384,27507788,(-893308),1001992,5401753,(-27442048),6904520,14214344]⟩,⟨[fr30,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr17,fr34,fr87,fr122,fr92,fr123],[20,6967900,213521276,229445348,84070152,400,200171046984,100000000000,9405896,77570936,4466540,8085411,68141060,(-77570936),(-86648132),5009960,15026311]⟩,⟨[fr30,fr15,fr2,fr4,fr25,fr5,fr6,fr7,fr37,fr40,fr17,fr34,fr87,fr96,fr122,fr92,fr12],[6,9199280,57862365,77849391,16205259,120,60012429180,30000000000,11250232,1339962,8100,11243038,(-11250232),15026311,(-1952342),1502988,2090370]⟩,⟨[fr30,fr14,fr15,fr2,fr4,fr25,fr5,fr6,fr7,fr37,fr17,fr34,fr87,fr96,fr125,fr126,fr92],[6,2090370,9199280,57862365,77849391,16205259,120,60012429180,30000000000,11250232,1210034,11243038,(-11250232),15026311,612380,1339962,1502988]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr31,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr35,fr38],[1,150898,327308,12284912,7268629,140073,11542113,4133662,20,10012168939,5000000000,4157111,3878166,796367,4165663,253499,3878166]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr130,fr4,fr25,fr5,fr6,fr7,fr17,fr33,fr18,fr24,fr38,fr102],[20,3017960,6546160,245698240,145932872,78123612,229721676,83793824,400,199927546600,100000000000,1978057,84433844,15069867,5069980,78123612,156223204]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr18,fr24,fr38,fr117,fr118],[20,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,92447821,15069867,5069980,78123612,(-87451804),(-3017960)]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr18,fr24,fr38,fr122,fr139],[60,19638480,737094720,437798616,689165028,251381472,1200,600720051084,300000000000,234298776,234370836,530644995,45209601,15209940,234370836,(-259337452),3017960]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr18,fr24,fr38,fr125,fr126],[20,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,267351429,15069867,5069980,78123612,84433844,3017960]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr37,fr33,fr18,fr24,fr38,fr43,fr140],[28,4225144,9164624,422077128,173066184,305990428,132931272,560,280367263676,140000000000,156232812,211926892,28907773,7097972,156232812,88678831,78099592]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr18,fr24,fr38,fr141,fr142],[6,1963848,51846521,52525042,73289093,20765557,120,60063259928,30000000000,54038009,10319313,905388,2334665,1520994,10319313,21862951,23455829]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr37,fr33,fr18,fr24,fr38,fr143,fr144],[28,4225144,9164624,343977536,173066184,305990428,132931272,560,280367263676,140000000000,156232812,211926892,28907773,7097972,156232812,88678831,78099592]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr18,fr24,fr38,fr145,fr146],[6,1963848,73709472,52525042,73289093,20765557,120,60063259928,30000000000,54038009,10319313,905388,2334665,1520994,10319313,21862951,23455829]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr33,fr18,fr24,fr38,fr147],[20,3017960,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,84433844,15069867,5069980,78123612,1978057]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr17,fr18,fr24,fr38,fr44],[20,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,3017960,89429861,15069867,5069980,78123612,87451804]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr59,fr12,fr60,fr57,fr61],[2,301796,24569824,6780926,25576288,5775262,40,20018793462,10000000000,26038802,9814575,18859866,819706,654616,6510301,506998,6510301]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr59,fr65,fr63,fr64,fr61],[2,301796,24569824,6780926,25576288,5775262,40,20018793462,10000000000,26038802,8162492,18859866,819706,6510301,654616,506998,6510301]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr17,fr33,fr59,fr69,fr70,fr68,fr61],[2,301796,24569824,6780926,25576288,5775262,40,20018793462,10000000000,26038802,5201177,18859866,819706,654616,5855685,506998,6510301]⟩,⟨[fr128,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr40,fr17,fr55,fr71,fr69,fr44,fr75,fr61],[2,24569824,15040455,25986141,5365409,40,20001454698,10000000000,8700038,301796,1168390,409853,8669382,654616,1822898,506998,2175610]⟩,⟨[fr128,fr1,fr129,fr3,fr76,fr25,fr5,fr6,fr7,fr17,fr33,fr85,fr86,fr87,fr21,fr12,fr88],[4,603592,23408388,60847236,11239576,11240580,80,39985509320,20000000000,1732858,37099844,25731260,50532688,(-25731260),13120511,1309232,1013996]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr87,fr72,fr89,fr90,fr165,fr42],[12,1810776,3927696,69295332,118809168,153457728,34651572,240,120112760772,60000000000,156232812,(-26041204),(-8994380),1229559,3041988,26041204,16873921]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr33,fr87,fr89,fr90,fr43],[20,3017960,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,84433844,(-78123612),15069867,5069980,2258203]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr37,fr17,fr33,fr85,fr87,fr89,fr90,fr166],[12,1810776,3927696,161900016,55181040,55178028,240,120043457628,60000000000,28976556,20242487,93831884,66465636,(-68459956),17136591,3041988,26982236]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr87,fr91,fr12,fr92],[20,3017960,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,8944436,84433844,(-78123612),15069867,6546160,5069980]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr87,fr93,fr94],[20,3017960,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,2538349,84433844,(-78123612),15069867,5069980]⟩,⟨[fr128,fr1,fr2,fr130,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr72,fr98,fr12,fr19,fr167,fr102],[36,5432328,81742696,170730092,564327900,720,179934791940,65208060,2998794,20168704,100820084,250229436,(-48288681),11783088,9125964,211044064,673473236]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr5,fr100,fr17,fr87,fr96,fr72,fr98,fr12,fr19,fr103,fr104,fr105],[12,1810776,147418944,104318488,188109300,240,60000000000,999598,20160892,83793824,83409812,(-16096227),3927696,3041988,(-40336196),20160892,43472040]⟩,⟨[fr128,fr1,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr72,fr98,fr12,fr19,fr102],[12,1810776,105522032,62421576,21736020,188109300,240,59978263980,21736020,999598,41896912,103954716,83409812,(-16096227),3927696,3041988,294839100]⟩,⟨[fr128,fr1,fr2,fr4,fr5,fr100,fr7,fr17,fr34,fr95,fr87,fr72,fr98,fr12,fr19,fr114,fr115],[12,1810776,40687812,188109300,240,59978263980,21736020,999598,211050832,63632932,147426756,83409812,(-16096227),3927696,3041988,43472040,83788268]⟩,⟨[fr128,fr1,fr14,fr2,fr130,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr72,fr54,fr22,fr167,fr102],[36,5432328,11783088,81742696,170730092,564327900,720,179934791940,65208060,3000531,20168704,100820084,250229436,48288681,9125964,211044064,673473236]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr4,fr5,fr100,fr17,fr87,fr96,fr72,fr54,fr22,fr103,fr104,fr105],[12,1810776,3927696,147418944,104318488,188109300,240,60000000000,1000177,20160892,83793824,83409812,16096227,3041988,(-40336196),20160892,43472040]⟩,⟨[fr128,fr1,fr14,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr72,fr54,fr22,fr102],[12,1810776,3927696,105522032,62421576,21736020,188109300,240,59978263980,21736020,1000177,41896912,103954716,83409812,16096227,3041988,294839100]⟩,⟨[fr128,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr17,fr34,fr95,fr87,fr72,fr54,fr22,fr114,fr115],[12,1810776,3927696,40687812,188109300,240,59978263980,21736020,1000177,211050832,63632932,147426756,83409812,16096227,3041988,43472040,83788268]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr87,fr117,fr118,fr92,fr119],[20,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,17518705,(-78123612),(-87451804),(-3017960),5069980,15069867]⟩,⟨[fr128,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr87,fr117,fr118,fr92,fr120,fr12],[20,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,8994998,(-78123612),(-87451804),(-3017960),5069980,15069867,6546160]⟩,⟨[fr128,fr14,fr129,fr2,fr130,fr4,fr5,fr37,fr17,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr99],[12,3927696,105522032,62421576,7245340,188109300,240,14490680,806765,41896912,103954716,81599036,(-1810776),3041988,16096227,280348420,60000000000]⟩,⟨[fr128,fr14,fr2,fr130,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr167],[36,11783088,81742696,170730092,564327900,720,179934791940,65208060,2420295,20168704,100820084,244797108,(-5432328),9125964,48288681,673473236,211044064]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr168],[12,3927696,69295332,84157596,188109300,240,59978263980,21736020,806765,34651572,89464036,81599036,(-1810776),3041988,16096227,294839100,14490680]⟩,⟨[fr128,fr14,fr129,fr76,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr114],[12,3927696,40313972,2786484,188109300,240,59978263980,21736020,806765,63632932,147426756,81599036,(-1810776),3041988,16096227,292052616,43472040]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr100,fr87,fr96,fr117,fr118,fr92,fr103,fr104,fr105,fr187,fr142],[3,981924,69047190,36810440,47027325,60,15000000000,(-325186),10217638,9668941,(-452694),760497,32839223,15771041,10868010,16096227,22601297]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr128,fr14,fr129,fr2,fr4,fr5,fr100,fr87,fr96,fr117,fr118,fr92,fr121,fr103,fr104,fr105,fr143],[12,3927696,147418944,104318488,188109300,240,60000000000,20160892,83793824,81599036,(-1810776),3041988,16096227,(-40336196),20160892,43472040,806765]⟩,⟨[fr128,fr14,fr2,fr4,fr5,fr100,fr17,fr34,fr87,fr117,fr118,fr92,fr121,fr103,fr104,fr105,fr188],[4,1309232,97358280,62703100,80,20000000000,56131471,34654176,34651572,(-731596),(-603592),1013996,5365409,63625524,34651572,14490680,83793824]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr17,fr87,fr122,fr92,fr123],[20,6546160,245698240,145932872,229721676,83793824,400,200240017028,100000000000,78099592,78123612,3017960,11533347,(-78123612),(-87451804),5069980,15069867]⟩,⟨[fr128,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr40,fr17,fr85,fr87,fr96,fr122,fr92,fr191,fr12],[16,196548984,132368618,230634694,20158490,320,159942037280,80000000000,2414368,2407712,9608,(-9608),78111602,55017120,4055984,(-11377587),5236928]⟩,⟨[fr128,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr87,fr96,fr125,fr126,fr92],[2,654616,24569824,15597945,25986141,5365409,40,20007927178,10000000000,3791328,3793730,656062,(-3793730),5023289,406122,301796,506998]⟩,⟨[fr194,fr1,fr14,fr15,fr3,fr16,fr4,fr5,fr195,fr196,fr6,fr7,fr197,fr17,fr9,fr18,fr19],[1,705127,899566,9727722,1467778,351,41651912,20,1392543,4537911,9976277833,4988139092,1392543,10931,21176598,(-2493409),395728]⟩,⟨[fr194,fr1,fr14,fr15,fr76,fr4,fr5,fr196,fr6,fr7,fr17,fr8,fr9,fr20,fr21,fr22],[2,1410254,1799132,16595123,2785086,83303824,40,11860908,19952557070,9976278184,1842856,702,39492173,2861023,(-4986818),791456]⟩,⟨[fr194,fr1,fr14,fr15,fr76,fr4,fr5,fr196,fr6,fr7,fr17,fr8,fr9,fr20,fr23,fr24],[2,1410254,1799132,16595123,2785086,83303824,40,11860908,19952557070,9976278184,3663850,702,39492173,2861023,4986818,791456]⟩,⟨[fr194,fr1,fr14,fr2,fr4,fr25,fr5,fr196,fr6,fr7,fr17,fr26,fr10,fr27,fr28,fr29],[4,2820508,3598264,40223928,140774340,25833308,80,23721816,39905111332,19952556368,2856313,45795504,7206468,25834712,6454577,1582912]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr55,fr12,fr56,fr57,fr58],[10,2233270,91734327,129748985,27008765,200,100085523492,50000000000,4702948,38785468,18869529,41090796,34070530,15026311,3483950,9696367,2504980,9696367]⟩,⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr55,fr62,fr63,fr64,fr58],[10,2233270,91734327,129748985,27008765,200,100085523492,50000000000,4702948,38785468,33675922,41090796,34070530,15026311,9696367,3483950,2504980,9696367]⟩,⟨[fr30,fr1,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr34,fr55,fr66,fr67,fr68,fr58],[10,2233270,91734327,129748985,27008765,200,100085523492,50000000000,4702948,38785468,41514415,41090796,34070530,15026311,3483950,6212417,2504980,9696367]⟩,⟨[fr30,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr17,fr34,fr55,fr12,fr66,fr44,fr74,fr58],[10,91734327,129748985,27008765,200,100085523492,50000000000,4702948,38785468,2233270,74718495,34070530,15026311,1302523,2181427,43324066,2504980,9696367]⟩,⟨[fr30,fr1,fr2,fr4,fr5,fr100,fr7,fr106,fr107,fr17,fr95,fr87,fr72,fr98,fr12,fr19,fr108,fr102],[12,2679924,117286892,188109300,240,59978678484,21321516,21321516,21321516,4362,42035076,104783712,85203288,(-16205259),4180740,3005976,27639904,322479004]⟩,⟨[fr30,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr106,fr107,fr17,fr95,fr87,fr72,fr54,fr22,fr108,fr102],[12,2679924,4180740,117286892,188109300,240,59978678484,21321516,21321516,21321516,4977,42035076,104783712,85203288,16205259,3005976,27639904,322479004]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr55,fr12,fr56,fr57,fr58],[20,3017960,245698240,115793138,259861410,53654090,400,200240017028,100000000000,78099592,78123612,39553041,84433844,30139734,6546160,19530903,5069980,19530903]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr55,fr62,fr63,fr64,fr58],[20,3017960,245698240,115793138,259861410,53654090,400,200240017028,100000000000,78099592,78123612,68604318,84433844,30139734,19530903,6546160,5069980,19530903]⟩,⟨[fr128,fr1,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr17,fr33,fr55,fr66,fr67,fr68,fr58],[20,3017960,245698240,115793138,259861410,53654090,400,200240017028,100000000000,78099592,78123612,84563275,84433844,30139734,6546160,12984743,5069980,19530903]⟩,⟨[fr128,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr37,fr40,fr17,fr55,fr12,fr66,fr44,fr74,fr58],[20,245698240,115793138,259861410,53654090,400,200240017028,100000000000,78099592,78123612,3017960,152354745,30139734,2225197,4320963,87451804,5069980,19530903]⟩,⟨[fr198,fr1,fr14,fr129,fr76,fr31,fr4,fr25,fr5,fr199,fr6,fr7,fr17,fr33,fr35,fr36,fr102],[1,705127,899566,11448826,1392894,1813920,35197686,6454226,20,5930454,9976277833,4988139092,101085,5749387,395728,6454577,13675620]⟩,⟨[fr198,fr1,fr14,fr129,fr76,fr4,fr25,fr5,fr100,fr6,fr200,fr107,fr17,fr33,fr35,fr36,fr103,fr104],[1,705127,899566,11448826,1392894,35197686,6454226,20,4988139092,1813569,1813920,5930454,23822901,29471203,395728,18315485,13675620,5930454]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr37,fr107,fr17,fr33,fr201,fr35,fr38],[2,1410254,1799132,22897652,19918362,15815534,61618042,21685782,40,19985085392,9976278184,10843242,11860908,19792162,31088766,3481705,791456,22704150]⟩,⟨[fr198,fr1,fr14,fr129,fr76,fr4,fr25,fr5,fr199,fr6,fr7,fr32,fr17,fr33,fr18,fr24,fr36],[1,705127,899566,11448826,1392894,34593046,7058866,20,5930454,9987534893,4988139092,11257060,274341,6958667,1036024,395728,7059217]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr37,fr107,fr17,fr33,fr18,fr24,fr38],[2,1410254,1799132,22897652,19918362,15815534,61618042,21685782,40,19985085392,9976278184,10843242,11860908,13936089,31088766,5856073,791456,22704150]⟩,⟨[fr198,fr1,fr14,fr129,fr76,fr4,fr25,fr5,fr199,fr6,fr7,fr32,fr17,fr33,fr50,fr51,fr36],[1,705127,899566,11448826,1392894,34593046,7058866,20,5930454,9987534893,4988139092,11257060,425501,6958667,151160,395728,7059217]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr107,fr17,fr33,fr34,fr202,fr49,fr51,fr38],[1,705127,899566,12835302,34290726,2337692,20,9986782302,4988139092,10504469,5930454,5227192,4701141,936205,5023494,7361537,395728,5930454]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr199,fr6,fr7,fr32,fr40,fr17,fr202,fr52,fr53,fr19,fr36],[2,1799132,16443714,13751656,76849886,40,11860908,20008510750,9976278184,55955084,1410254,2424035,6453938,16537444,1759849,791456,6454640]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr107,fr17,fr33,fr49,fr52,fr53,fr19,fr38],[1,705127,899566,11448475,31644963,41651912,20,10017163251,4988139092,40885418,5930454,14686059,4701141,351,27107052,2493409,395728,5930454]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr199,fr6,fr7,fr32,fr17,fr52,fr54,fr24,fr36,fr72],[1,705127,899566,11448826,19783704,41651912,20,5930454,10017163251,4988139092,40885418,4646496,21176598,2493409,395728,351,7159065]⟩,⟨[fr198,fr14,fr129,fr76,fr4,fr5,fr199,fr6,fr7,fr32,fr17,fr202,fr52,fr24,fr36,fr117,fr118],[1,899566,6462008,163568,36665094,20,5930454,9997052411,4988139092,20774578,1391094,4986818,1229326,395728,4987169,(-3519698),(-705127)]⟩,⟨[fr198,fr14,fr129,fr76,fr4,fr5,fr199,fr6,fr7,fr32,fr40,fr17,fr202,fr52,fr24,fr36,fr122],[1,899566,6462008,163568,36665094,20,5930454,9997052411,4988139092,20774578,705127,4205665,4986818,1229326,395728,4987169,(-3519698)]⟩,⟨[fr198,fr14,fr129,fr76,fr4,fr5,fr199,fr6,fr7,fr32,fr17,fr202,fr52,fr24,fr36,fr125,fr126],[1,899566,6462008,163568,36665094,20,5930454,9997052411,4988139092,20774578,8430490,4986818,1229326,395728,4987169,2814571,705127]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr107,fr17,fr33,fr49,fr52,fr54,fr24,fr38],[1,705127,899566,11448475,31644963,41651912,20,10017163251,4988139092,40885418,5930454,16507053,4701141,351,27107052,2493409,395728,5930454]⟩,⟨[fr198,fr1,fr2,fr16,fr4,fr5,fr199,fr148,fr6,fr7,fr17,fr59,fr72,fr73,fr68,fr102,fr149],[1,705127,19784055,9728123,41651912,20,5930454,11448826,9976277833,4988139092,49,(-9973636),7159767,899566,395728,40885418,21176598]⟩,⟨[fr198,fr1,fr129,fr2,fr3,fr25,fr5,fr6,fr7,fr17,fr55,fr72,fr73,fr68,fr150,fr152,fr207],[2,1410254,22897652,47480179,50380592,9973636,40,19952555666,9976278184,98,23064221,14319534,1799132,791456,56760375,73330188,11860908]⟩,⟨[fr198,fr1,fr129,fr2,fr25,fr5,fr199,fr6,fr7,fr17,fr55,fr72,fr73,fr68,fr102,fr152,fr208],[2,1410254,22897652,66400304,9973636,40,18920125,19952555666,9976278184,98,4144096,14319534,1799132,791456,25299908,73330188,7059217]⟩,⟨[fr198,fr1,fr129,fr4,fr25,fr5,fr199,fr148,fr6,fr7,fr17,fr59,fr72,fr73,fr68,fr102,fr153],[1,705127,4389609,40259369,7058866,20,5930454,7059217,9976277833,4988139092,49,4144096,7159767,899566,395728,12649954,5666323]⟩,⟨[fr198,fr1,fr129,fr2,fr4,fr25,fr5,fr100,fr107,fr17,fr59,fr72,fr73,fr68,fr103,fr104,fr105,fr209],[1,705127,11448826,17527231,34593046,7058866,20,4988139092,5930454,49,4144096,7159767,899566,395728,12649954,5930454,351,18920125]⟩,⟨[fr198,fr1,fr3,fr76,fr25,fr5,fr6,fr7,fr107,fr17,fr33,fr34,fr85,fr86,fr87,fr21,fr12,fr88],[6,4230762,564459390,128732544,83302420,120,59857666998,29928834552,35582724,36760548,194815898,14611570,83304526,253874000,(-118887250),68343019,5397396,2374368]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr107,fr17,fr33,fr85,fr87,fr89,fr90],[2,1410254,1799132,12054410,19918362,4972292,50774800,10842540,40,19952555666,9976278184,11860908,6972679,31088766,10843242,(-22704150),5856073,791456]⟩,⟨[fr198,fr1,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr107,fr17,fr33,fr85,fr87,fr91,fr12,fr92],[2,1410254,12054410,19918362,4972292,50774800,10842540,40,19952555666,9976278184,11860908,5290106,31088766,10843242,(-22704150),5856073,1799132,791456]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr198,fr1,fr14,fr3,fr130,fr4,fr5,fr6,fr7,fr107,fr17,fr33,fr85,fr87,fr93,fr94,fr211,fr212],[16,11282032,14393056,358472128,72606576,160111184,320,159620445328,79810225472,94887264,27092877,445470008,253159704,(-397099572),80796815,6331648,23553972,117086432]⟩,⟨[fr198,fr1,fr14,fr15,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr17,fr33,fr34,fr93,fr94,fr211,fr213],[6,4230762,5397396,15810286,109897662,195697368,54214104,120,59857666998,29928834552,35582724,18977189,40629170,28456092,3250917,2374368,35582724,41793886]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr87,fr72,fr93,fr94,fr214,fr42,fr215],[8,5641016,7196528,242951608,140217848,276744368,56470928,160,79911422296,39905112736,101199632,(-75680500),(-94082864),27208317,3165824,75680500,49155249,47443632]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr87,fr72,fr93,fr94,fr214,fr42,fr216],[16,11282032,14393056,232904136,179236064,502888920,163541672,320,159620445328,79810225472,151799448,(-176660908),(-238765544),48091657,6331648,24861460,16085797,56912184]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr33,fr87,fr93,fr94,fr217,fr218,fr102,fr99],[7,4935889,6296962,2656014,95014619,228313323,63250061,140,819,41513178,72704397,(-61411383),13281487,2770096,23456108,3558722,33196863,34916973644]⟩,⟨[fr198,fr1,fr14,fr2,fr3,fr130,fr4,fr5,fr6,fr7,fr85,fr87,fr72,fr93,fr94,fr217,fr142,fr215],[24,16923048,21589584,246291564,45125064,4949196,486458340,480,239430667992,119715338208,256593774,(-267602320),(-363370232),68455071,9497472,6059350,494707,142330896]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr33,fr87,fr93,fr94,fr43,fr238],[2,1410254,1799132,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,31088766,(-22704150),5856073,791456,9269,10843242]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr100,fr107,fr33,fr34,fr87,fr93,fr94,fr43,fr103,fr104,fr105,fr242],[2,1410254,1799132,148821184,83303824,40,9976278184,11860908,9402984,85531258,(-11861259),(-4986818),791456,32537942,(-3760422),54214104,702,54214455]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr33,fr85,fr87,fr93,fr94,fr143,fr247,fr248],[4,2820508,3598264,44809016,111494184,26657372,80,39905111332,19952556368,23721816,69259650,14228046,(-58517623),10469073,1582912,13316021,9568264,20567761]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr5,fr6,fr7,fr107,fr33,fr85,fr87,fr93,fr94,fr247,fr249],[2,1410254,1799132,6651678,9075822,26657372,29089720,40,19952555666,9976278184,11860908,44632672,27107052,(-37598739),8566708,791456,8122636,1369221]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr87,fr72,fr93,fr94,fr250,fr146,fr102,fr99],[6,4230762,5397396,50621276,81441102,195697134,54214338,120,702,35582724,(-35583426),(-64351610),12146715,2374368,18071680,1779361,28454454,29928834552]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr107,fr87,fr72,fr93,fr94,fr251,fr250,fr146,fr102,fr252],[2,1410254,1799132,63289926,83303824,40,19952555666,9976278184,11860908,42353196,33362645,(-4986818),791456,19867977,42765629,10227687,81770836,54214104]⟩,⟨[fr198,fr1,fr14,fr129,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr87,fr72,fr93,fr94,fr251,fr146,fr238],[4,2820508,3598264,145387114,89618032,103317722,63289926,80,19952555666,702,23721816,(-105163386),(-82095894),21671327,1582912,99591810,29859005,81441570]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr32,fr107,fr33,fr87,fr93,fr94,fr147,fr256],[2,1410254,1799132,4825582,27147190,65232456,18071368,40,19962041030,9976278184,9485364,11860908,27474352,(-20896943),4048866,791456,5430890,9036035]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr130,fr4,fr5,fr6,fr7,fr33,fr85,fr87,fr93,fr94,fr260,fr215],[2,1410254,1799132,1211870,19918362,4972292,1018368,39932260,40,19952555666,9976278184,31088766,21685782,(-22704150),5856073,791456,9269,11860908]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr107,fr33,fr87,fr93,fr94,fr260,fr216],[2,1410254,1799132,22897652,19918362,4972292,61618042,21685782,40,19952555666,9976278184,22704150,31088766,(-22704150),5856073,791456,9269,10843242]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr33,fr87,fr93,fr94,fr261,fr262,fr102,fr99],[5,3525635,4497830,55511114,67867585,163080945,45178615,100,585,29652270,68686075,(-40514401),12837649,1978640,10861546,23456108,23712045,24940695460]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr107,fr33,fr87,fr93,fr94,fr261,fr262,fr102,fr252],[5,3525635,4497830,46475391,158224815,208259560,100,49881389165,24940695460,29652270,23507460,40807106,3801926,1978640,65075884,140920507,204427090,135535260]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr33,fr87,fr93,fr94,fr261,fr238],[2,1410254,1799132,22926172,19929770,4949476,61623746,21680078,40,9976277833,351,11860908,31083062,(-22701298),5856786,791456,14260,10826130]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr33,fr87,fr93,fr94,fr43,fr263],[2,1410254,1799132,131330072,63291330,80874986,29088316,54215508,40,9976277833,351,11860908,117834702,(-66077118),22120936,791456,5430890,54216210]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr100,fr107,fr87,fr72,fr93,fr94,fr261,fr103,fr104,fr105,fr142],[8,5641016,7196528,525306248,253159704,333215296,160,39905112736,47443632,(-47445036),(-37611936),34267183,3165824,216857820,327083344,216856416,2808,140920507]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr100,fr107,fr33,fr34,fr87,fr93,fr94,fr262,fr103,fr104,fr105,fr143],[1,705127,899566,74410592,41651912,20,4988139092,5930454,4701492,42765629,21176598,(-2493409),395728,54214455,(-1880211),27107052,351,16268971]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr3,fr4,fr5,fr6,fr7,fr107,fr33,fr85,fr87,fr93,fr94,fr43,fr264],[1,705127,899566,11448475,4537911,13328686,14544860,20,9976277833,4988139092,5930454,22772743,13553526,(-14966255),4283354,395728,456407,4517725]⟩,⟨[fr198,fr1,fr129,fr2,fr76,fr4,fr5,fr32,fr107,fr17,fr87,fr96,fr97,fr72,fr98,fr12,fr19,fr99],[2,1410254,4826518,54700880,45625058,83303824,40,702,11860908,15098,(-11860908),9036269,9035567,26739986,(-4986818),1799132,791456,9976278184]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr72,fr98,fr12,fr19,fr101,fr167,fr102,fr242],[6,4230762,144075878,249911472,120,29928833499,1053,35582724,27153048,5076801,53112204,(-14960454),5397396,2374368,58424206,22896950,222415558,40661631]⟩,⟨[fr198,fr1,fr3,fr130,fr4,fr5,fr100,fr7,fr107,fr87,fr96,fr72,fr98,fr12,fr19,fr167,fr265,fr266],[14,9871778,527997204,63530754,583126768,280,69833944831,2457,83026356,90505580,251108090,281247898,(-50568111),12593924,5540192,95960696,78460454,62641540]⟩,⟨[fr198,fr1,fr2,fr3,fr4,fr5,fr100,fr7,fr107,fr87,fr96,fr72,fr98,fr12,fr19,fr101,fr43,fr271],[32,22564064,395739152,1159265280,1332861184,640,159620445328,5616,189774528,181301188,616899664,591714920,(-141242267),28786112,12663296,125263000,205085498,245812716]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr101,fr167,fr102,fr272,fr142],[24,16923048,142579448,999645888,480,119715333996,4212,142330896,20307204,212448816,(-19180185),21589584,9497472,16834792,308449832,672800200,162646524,135357594]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr96,fr72,fr98,fr12,fr19,fr101,fr102,fr143,fr273],[2,1410254,45218090,83303824,40,9976277833,351,11860908,6210226,18071836,26739986,(-4986818),1799132,791456,18071134,9483492,15098,40968786]⟩,⟨[fr198,fr1,fr130,fr4,fr5,fr100,fr7,fr107,fr87,fr96,fr72,fr98,fr12,fr19,fr167,fr102,fr143,fr274],[2,1410254,9075822,83303824,40,9976277833,351,11860908,6210226,8996014,26739986,(-4986818),1799132,791456,27146956,18639824,15098,31396260]⟩,⟨[fr198,fr1,fr129,fr2,fr4,fr5,fr100,fr107,fr17,fr87,fr96,fr72,fr98,fr12,fr19,fr103,fr104,fr105],[1,705127,11448826,13573478,41651912,20,4988139092,5930454,7549,3105113,18071485,13369993,(-2493409),899566,395728,(-31400522),9035567,351]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr238,fr167],[6,4230762,71788534,249911472,120,29928833499,1053,35582724,45294,18630678,80219958,(-14960454),5397396,2374368,49388288,186271886,54215508,108428910]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr242,fr207],[2,1410254,30898462,83303824,40,9976277833,351,7922604,14117732,30491937,18832480,(-4986818),1799132,791456,4980866,86751702,11861259,11860908]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr97,fr72,fr98,fr12,fr19,fr108,fr102,fr208],[18,12692286,34650752,749734416,360,89786500497,3159,160965786,135882,(-160965786),108428910,240659874,(-44881362),16192188,7123104,3592984,739530508,54217614]⟩,⟨[fr198,fr1,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr102,fr296,fr146],[8,5641016,91590608,253159704,1404,333215296,160,39905111332,1404,47443632,(-47445036),(-37611936),34267183,7196528,3165824,327083344,216857820,180654458]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr147,fr238,fr167],[6,4230762,71788534,249911472,120,29928833499,1053,35582724,18630678,80219958,(-14960454),5397396,2374368,49388288,186271886,45294,54215508,108428910]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr147,fr299,fr207],[2,1410254,30898462,83303824,40,9976277833,351,14117732,30491937,18832480,(-4986818),1799132,791456,4980866,86751702,7922604,11861259,11860908]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr72,fr98,fr12,fr19,fr108,fr102,fr147,fr208],[18,12692286,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,240659874,(-44881362),16192188,7123104,3592984,739530508,135882,54217614]⟩,⟨[fr198,fr1,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr102,fr310,fr311],[8,5641016,91590608,253159704,1404,333215296,160,39905111332,1404,47443632,(-47445036),(-37611936),34267183,7196528,3165824,327083344,216857820,180654458]⟩,⟨[fr198,fr1,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr107,fr33,fr87,fr98,fr12,fr19,fr102,fr322,fr323],[2,1410254,22897652,63289926,54214806,83303824,40,9976277833,351,11860908,117831894,(-66075714),(-4986818),1799132,791456,81770836,144586978,108428910]⟩,⟨[fr198,fr1,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr102,fr336,fr337],[8,5641016,91590608,253159704,1404,333215296,160,39905111332,1404,47443632,(-47445036),(-37611936),34267183,7196528,3165824,327083344,216857820,180654458]⟩,⟨[fr198,fr1,fr129,fr2,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr72,fr98,fr12,fr19,fr102,fr168,fr338],[2,1410254,4825582,9075822,83303824,40,9976277833,351,11860908,18071368,42352962,26739986,(-4986818),1799132,791456,81770836,234,15098]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr263,fr102,fr346,fr252,fr347],[2,1410254,89720170,83303824,40,9976277833,351,11860908,55568318,26755084,(-4986818),1799132,791456,13215122,94985958,45294,80644348,49373190]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr346,fr238,fr167],[2,1410254,23889250,83303824,40,9976277833,351,11860908,6195128,26755084,(-4986818),1799132,791456,16457730,62070498,45294,18102032,36158068]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr72,fr98,fr12,fr19,fr108,fr102,fr348,fr349],[30,21153810,232452454,1249557360,600,149644167495,5265,177913620,(-259240041),162642312,346882176,(-74802270),26986980,11871840,48157562,1274720102,54444084,81326421]⟩,⟨[fr198,fr1,fr129,fr2,fr4,fr5,fr100,fr7,fr107,fr33,fr87,fr98,fr12,fr19,fr102,fr238,fr354,fr355],[2,1410254,22897652,63289926,83303824,40,9976277833,351,11860908,117831894,(-66075714),(-4986818),1799132,791456,81770836,54214806,144586978,108428910]⟩,⟨[fr198,fr1,fr129,fr4,fr5,fr100,fr7,fr95,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr356,fr207,fr357],[2,1410254,5051096,83303824,40,9976277833,351,22025238,66075714,58370010,(-4986818),1799132,791456,1392894,83163730,23722518,11860908,31614926]⟩,⟨[fr198,fr1,fr129,fr4,fr5,fr100,fr7,fr95,fr87,fr72,fr98,fr12,fr19,fr102,fr238,fr207,fr358,fr359],[2,1410254,7851324,83303824,40,9976277833,351,21096642,42353196,26739986,(-4986818),1799132,791456,81770836,20936730,11860908,15098,6050314]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr97,fr72,fr98,fr12,fr19,fr102,fr207,fr358,fr360],[2,1410254,20936730,83303824,40,9976277833,351,11936697,35810091,1308621,26739986,(-4986818),1799132,791456,81770836,11860908,15098,8343713]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr72,fr98,fr12,fr19,fr108,fr102,fr354,fr208],[18,12692286,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,240659874,(-44881362),16192188,7123104,3592984,739530508,135882,54217614]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr33,fr87,fr98,fr12,fr19,fr108,fr102,fr260,fr361,fr252],[6,4230762,360932294,249911472,120,29928833499,1053,35582724,28208952,127059588,(-14960454),5397396,2374368,85531258,330843766,108474204,325286730,162642312]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr260,fr238,fr167],[6,4230762,71788534,249911472,120,29928833499,1053,35582724,18630678,80219958,(-14960454),5397396,2374368,49388288,186271886,45294,54215508,108428910]⟩,⟨[fr198,fr1,fr129,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr72,fr98,fr12,fr19,fr102,fr260,fr238,fr359],[2,1410254,7851324,83303824,40,9976277833,351,11860908,21096642,42353196,26739986,(-4986818),1799132,791456,81770836,15098,9075822,6050314]⟩,⟨[fr198,fr1,fr129,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr72,fr98,fr12,fr19,fr102,fr260,fr360,fr207],[2,1410254,872414,20936730,83303824,40,9976277833,351,14117732,42353196,26739986,(-4986818),1799132,791456,81770836,15098,7907506,11860908]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr72,fr98,fr12,fr19,fr108,fr102,fr260,fr208],[18,12692286,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,240659874,(-44881362),16192188,7123104,3592984,739530508,135882,54217614]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr33,fr87,fr98,fr12,fr19,fr108,fr102,fr43,fr362,fr252],[6,4230762,360932294,249911472,120,29928833499,1053,35582724,28208952,127059588,(-14960454),5397396,2374368,85531258,330843766,108474204,325286730,162642312]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr43,fr238,fr167],[6,4230762,71788534,249911472,120,29928833499,1053,35582724,18630678,80219958,(-14960454),5397396,2374368,49388288,186271886,45294,54215508,108428910]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr72,fr98,fr12,fr19,fr108,fr102,fr43,fr363,fr207],[2,1410254,30898462,83303824,40,9976277833,351,14117732,34445690,26739986,(-4986818),1799132,791456,4980866,86751702,15098,7907506,11860908]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr72,fr98,fr12,fr19,fr108,fr102,fr43,fr208],[18,12692286,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,240659874,(-44881362),16192188,7123104,3592984,739530508,135882,54217614]⟩,⟨[fr198,fr1,fr129,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr72,fr98,fr12,fr19,fr102,fr43,fr238,fr364],[2,1410254,19951952,83303824,40,9976277833,351,11860908,21096642,48403510,26739986,(-4986818),1799132,791456,81770836,15098,9075822,6050314]⟩,⟨[fr198,fr1,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr95,fr87,fr72,fr98,fr12,fr19,fr114,fr115,fr102],[6,4230762,17573026,249911472,120,29928833499,1053,35582724,45294,54215508,127061694,80219958,(-14960454),5397396,2374368,2106,4825114,240487394]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr32,fr107,fr17,fr34,fr87,fr96,fr97,fr72,fr54,fr22,fr99],[2,1410254,1799132,50451576,54700880,83303824,40,702,11860908,36960,45625058,(-11860908),9036269,9035567,26739986,4986818,791456,9976278184]⟩,⟨[fr198,fr1,fr14,fr2,fr130,fr4,fr5,fr100,fr7,fr107,fr17,fr95,fr87,fr72,fr54,fr22,fr167,fr102],[6,4230762,5397396,22400246,4827220,249911472,120,29928833499,1053,35582724,110880,49388288,117407254,80219958,14960454,2374368,9652334,235660174]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr100,fr107,fr17,fr87,fr96,fr72,fr54,fr22,fr103,fr104,fr105],[1,705127,899566,11448826,13573478,41651912,20,4988139092,5930454,18480,3105113,18071485,13369993,2493409,395728,(-31400522),9035567,351]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr72,fr54,fr22,fr108,fr102,fr238,fr167],[6,4230762,5397396,71788534,249911472,120,29928833499,1053,35582724,110880,18630678,80219958,14960454,2374368,49388288,186271886,54215508,108428910]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr17,fr95,fr87,fr72,fr54,fr22,fr108,fr102,fr242,fr207],[2,1410254,1799132,30898462,83303824,40,9976277833,351,7944466,14117732,30491937,18832480,4986818,791456,4980866,86751702,11861259,11860908]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr97,fr72,fr54,fr22,fr108,fr102,fr208],[18,12692286,16192188,34650752,749734416,360,89786500497,3159,160965786,332640,(-160965786),108428910,240659874,44881362,7123104,3592984,739530508,54217614]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr130,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr72,fr54,fr22,fr102,fr43],[2,1410254,1799132,4826167,9075471,351,83303824,40,9976277833,351,11860908,18071485,42353196,26739986,4986818,791456,81770836,36960]⟩,⟨[fr198,fr1,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr95,fr87,fr72,fr54,fr22,fr114,fr115,fr102],[6,4230762,5397396,17573026,249911472,120,29928833499,1053,35582724,110880,54215508,127061694,80219958,14960454,2374368,2106,4825114,240487394]⟩,⟨[fr198,fr1,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr107,fr17,fr87,fr96,fr97,fr72,fr24,fr116],[2,1410254,1799132,4826518,9075822,83303824,40,19998181426,9976278184,45625760,11860908,1857954,(-11860908),9036269,9035567,26739986,791456,4986818]⟩,⟨[fr198,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr107,fr17,fr85,fr87,fr117,fr118,fr92,fr119],[2,1799132,12054410,19918362,4972292,50774800,10842540,40,19952555666,9976278184,11860908,8119883,10843242,(-22704150),(-32499020),(-1410254),791456,5856073]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr107,fr17,fr85,fr87,fr117,fr118,fr92,fr120,fr12],[2,12054410,19918362,4972292,50774800,10842540,40,19952555666,9976278184,11860908,4062942,10843242,(-22704150),(-32499020),(-1410254),791456,5856073,1799132]⟩,⟨[fr198,fr14,fr129,fr2,fr130,fr4,fr5,fr37,fr107,fr17,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr99],[2,1799132,4826167,9075471,117,83303824,40,234,11860908,22034,18071485,42353196,25329732,(-1410254),791456,4986818,81770602,9976278184]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr96,fr117,fr118,fr92,fr121,fr102,fr101,fr273],[2,1799132,45218090,83303824,40,9976277833,351,11860908,22034,6210226,18071836,25329732,(-1410254),791456,4986818,9483492,18071134,40968786]⟩,⟨[fr198,fr14,fr130,fr4,fr5,fr100,fr7,fr107,fr17,fr87,fr117,fr118,fr92,fr121,fr102,fr101,fr167,fr274],[2,1799132,18071836,83303824,40,9976277833,351,11860908,22034,6210226,25329732,(-1410254),791456,4986818,50125873,4498007,31644963,35894267]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr117,fr118,fr92,fr102,fr168,fr366,fr42],[6,5397396,34424018,87069282,249911472,120,29928833499,1053,35582724,34266832,67217070,36094652,(-4230762),2374368,245312508,702,59841816,84709804]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr117,fr118,fr92,fr102,fr168,fr373,fr374],[6,5397396,34424018,87069282,249911472,120,29928833499,1053,35582724,34266832,67217070,36094652,(-4230762),2374368,245312508,702,59841816,84709804]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr117,fr118,fr92,fr102,fr377,fr378,fr379],[6,5397396,174056326,27227466,249911472,120,29928833499,1053,35582724,54214104,67217772,36094652,(-4230762),2374368,245312508,59841816,39893842,84709804]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr168,fr354],[2,1799132,4825582,9075822,83303824,40,9976277833,351,11860908,18071368,42352962,25329732,(-1410254),791456,4986818,81770836,234,22034]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr117,fr118,fr92,fr121,fr102,fr263,fr377,fr252,fr347],[34,30585244,1524859378,1416165008,680,169596723161,5967,201635436,944205242,430429172,(-23974318),13454752,84709804,1614569530,224465318,264408,1370570404,838719536]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr117,fr118,fr92,fr121,fr102,fr108,fr260,fr238,fr167],[6,5397396,71788534,249911472,120,29928833499,1053,35582724,18630678,75989196,(-4230762),2374368,14960454,186271886,49388288,66102,54215508,108428910]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr108,fr377,fr363,fr207],[34,30585244,524568766,1416165008,680,169596723161,5967,240001444,585488594,430429172,(-23974318),13454752,84709804,1474426390,84322178,264408,134251330,201635436]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr117,fr118,fr92,fr121,fr102,fr108,fr260,fr208],[18,16192188,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,227967588,(-12692286),7123104,44881362,739530508,3592984,198306,54217614]⟩,⟨[fr198,fr14,fr129,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr377,fr238,fr364],[34,30585244,340240816,1416165008,680,169596723161,5967,201635436,358642914,822771534,430429172,(-23974318),13454752,84709804,1390104212,264408,154288974,103031610]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr117,fr118,fr92,fr121,fr102,fr108,fr143,fr238,fr167],[6,5397396,71788534,249911472,120,29928833499,1053,35582724,18630678,75989196,(-4230762),2374368,14960454,186271886,49388288,66102,54215508,108428910]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr108,fr143,fr386,fr207],[2,1799132,30898462,83303824,40,9976277833,351,14117732,42353196,17422226,(-1410254),791456,4986818,86751702,4980866,15837046,23722518,11860908]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr117,fr118,fr92,fr121,fr102,fr108,fr143,fr208],[18,16192188,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,227967588,(-12692286),7123104,44881362,739530508,3592984,198306,54217614]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr117,fr118,fr92,fr121,fr102,fr108,fr43,fr387,fr252],[6,5397396,360932294,249911472,120,29928833499,1053,35582724,127059588,(-32439714),(-4230762),2374368,14960454,330843766,85531258,216923922,325286730,162642312]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr117,fr118,fr92,fr121,fr102,fr108,fr43,fr238,fr167],[6,5397396,71788534,249911472,120,29928833499,1053,35582724,18630678,75989196,(-4230762),2374368,14960454,186271886,49388288,66102,54215508,108428910]⟩,⟨[fr198,fr14,fr129,fr4,fr5,fr100,fr7,fr107,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr43,fr238,fr359],[2,1799132,7851324,83303824,40,9976277833,351,11860908,21096642,42353196,25329732,(-1410254),791456,4986818,81770836,22034,9075822,6050314]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr95,fr87,fr97,fr117,fr118,fr92,fr121,fr102,fr43,fr360,fr207],[2,1799132,20936730,83303824,40,9976277833,351,11936697,35810091,1308621,25329732,(-1410254),791456,4986818,81770836,22034,8343713,11860908]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr87,fr97,fr117,fr118,fr92,fr121,fr102,fr108,fr43,fr208],[18,16192188,34650752,749734416,360,89786500497,3159,160965786,(-160965786),108428910,227967588,(-12692286),7123104,44881362,739530508,3592984,198306,54217614]⟩,⟨[fr198,fr14,fr2,fr4,fr5,fr100,fr7,fr107,fr17,fr95,fr87,fr117,fr118,fr92,fr121,fr102,fr114,fr115],[6,5397396,17573026,249911472,120,29928833499,1053,35582724,66102,54215508,127061694,75989196,(-4230762),2374368,14960454,240487394,2106,4825114]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr100,fr107,fr17,fr87,fr96,fr117,fr118,fr92,fr121,fr103,fr104,fr105],[1,899566,11448826,13573478,41651912,20,4988139092,5930454,11017,3105113,18071485,12664866,(-705127),395728,2493409,(-31400522),9035567,351]⟩,⟨[fr198,fr14,fr129,fr2,fr3,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr17,fr85,fr87,fr122,fr92,fr123],[2,1799132,12054410,19918362,4972292,50774800,10842540,40,19952555666,9976278184,11860908,1410254,4072211,10843242,(-22704150),(-32499020),791456,5856073]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr17,fr95,fr122,fr92,fr191,fr12,fr102,fr388,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,84814686,41793964,(-76810896),5540192,7445353,12593924,233569582,42353898,69833947288]⟩]
private theorem frk17:FQ.allOk 17 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr198,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr17,fr95,fr122,fr92,fr191,fr12,fr102,fr388,fr252,fr99],[70,813565950,2521058882,394574958,1400,8190,415131780,49358890,597808422,204143848,(-364750592),27700960,22748849,62969620,1283671238,298636986,101345412,349169736440]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr17,fr87,fr122,fr92,fr191,fr12,fr102,fr388,fr273],[2,27147190,65232456,18071368,40,9976277833,351,11860908,1410254,18087340,(-20896943),(-28884606),791456,4048866,1799132,9485364,9036035,4825582]⟩,⟨[fr198,fr2,fr4,fr5,fr100,fr7,fr107,fr40,fr17,fr87,fr122,fr92,fr191,fr12,fr102,fr388,fr252,fr274],[2,63289926,83303824,40,9976277833,351,11860908,1410254,108444180,(-11861259),(-10813238),791456,(-4986818),1799132,81770836,54214455,54214104,85531258]⟩,⟨[fr198,fr2,fr4,fr5,fr100,fr7,fr107,fr40,fr17,fr87,fr122,fr92,fr191,fr12,fr102,fr388,fr252,fr108],[6,360932294,249911472,120,29928833499,1053,35582724,4230762,325332540,(-35583777),(-32439714),2374368,(-14960454),5397396,330843766,162643365,162642312,85531258]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr17,fr87,fr122,fr92,fr191,fr12,fr102,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,76350,(-67725446),(-70904492),3957280,12107126,8995660,55280322,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr17,fr87,fr122,fr92,fr191,fr12,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,15270,(-22704150),(-32499020),791456,5856073,1799132,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr43,fr392,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr43,fr392,fr252,fr99],[70,813565950,2521058882,394574958,1400,8190,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283671238,597808422,298636986,101345412,349169736440]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr43,fr392,fr167],[98,994224870,3532377784,549509592,1960,488837613817,17199,581184492,69102446,268429292,(-441162448),38781344,30400714,88157468,1707395374,651629442,325440606,101337222]⟩,⟨[fr198,fr2,fr4,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr43,fr392,fr252,fr108],[6,360932294,249911472,120,29928833499,1053,35582724,4230762,(-35583777),(-32439714),2374368,(-14960454),5397396,330843766,325332540,162643365,162642312,85531258]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr43,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr43,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr143,fr394,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr143,fr394,fr252,fr99],[70,813565950,2521058882,394574958,1400,8190,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283671238,597808422,298636986,101345412,349169736440]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr143,fr394,fr167],[98,994224870,3532377784,549509592,1960,488837613817,17199,581184492,69102446,268429292,(-441162448),38781344,30400714,88157468,1707395374,651629442,325440606,101337222]⟩,⟨[fr198,fr2,fr4,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr143,fr394,fr252,fr108],[6,360932294,249911472,120,29928833499,1053,35582724,4230762,(-35583777),(-32439714),2374368,(-14960454),5397396,330843766,325332540,162643365,162642312,85531258]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr143,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr143,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr147,fr397,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr147,fr397,fr252,fr99],[70,813565950,2521058882,394574958,1400,8190,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283671238,597808422,298636986,101345412,349169736440]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr147,fr397,fr167],[98,994224870,3532377784,549509592,1960,488837613817,17199,581184492,69102446,268429292,(-441162448),38781344,30400714,88157468,1707395374,651629442,325440606,101337222]⟩,⟨[fr198,fr2,fr4,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr147,fr397,fr252,fr108],[6,360932294,249911472,120,29928833499,1053,35582724,4230762,(-35583777),(-32439714),2374368,(-14960454),5397396,330843766,325332540,162643365,162642312,85531258]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr147,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr147,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr260,fr400,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr260,fr400,fr252],[70,813565950,2521058882,394574958,1400,698339448310,349169736440,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283679428,597808422,298636986,101337222]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr260,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr260,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr348,fr403,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr348,fr403,fr252],[70,813565950,2521058882,394574958,1400,698339448310,349169736440,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283679428,597808422,298636986,101337222]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr348,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr348,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩]
private theorem frk18:FQ.allOk 17 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr354,fr405,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr354,fr405,fr252],[70,813565950,2521058882,394574958,1400,698339448310,349169736440,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283679428,597808422,298636986,101337222]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr354,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr354,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr358,fr408,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr358,fr408,fr252],[70,813565950,2521058882,394574958,1400,698339448310,349169736440,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283679428,597808422,298636986,101337222]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr358,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr358,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr322,fr411,fr99],[14,33781804,148235274,498420610,84706158,280,1638,83026356,9871778,41793964,(-76810896),5540192,7445353,12593924,233569582,84814686,42353898,69833947288]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr122,fr92,fr191,fr12,fr102,fr322,fr411,fr252],[70,813565950,2521058882,394574958,1400,698339448310,349169736440,415131780,49358890,204143848,(-364750592),27700960,22748849,62969620,1283679428,597808422,298636986,101337222]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr322,fr238,fr167],[10,53796506,342436688,74082432,200,49881389165,1755,59304540,7051270,(-67725446),(-70904492),3957280,12107126,8995660,55280322,76350,65665036,57244130]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr322,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr2,fr3,fr130,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr96,fr122,fr92,fr12,fr413,fr414],[26,147497583,102087180,158206394,895231421,187718291,520,259383223658,129691616392,154191804,18333302,65425384,103558721,(-93880896),10288928,23388716,232442602,116122046]⟩,⟨[fr198,fr129,fr2,fr4,fr25,fr5,fr37,fr107,fr40,fr95,fr87,fr122,fr92,fr191,fr12,fr102,fr415,fr99],[8,19426048,36362496,333155152,60144,160,936,47443632,5641016,72225640,169201812,101138184,3165824,(-19909565),7196528,326841832,30540,39905112736]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr96,fr122,fr92,fr12,fr102,fr378,fr420,fr421],[18,171445122,659971692,89762724,360,179573000994,89786503656,106748172,12692286,65227723,22955595,(-70689674),7123104,16192188,285064248,37018849,178007424,88934997]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr95,fr96,fr122,fr92,fr12,fr102,fr378,fr424,fr425],[18,171445122,659971692,89762724,360,179573000994,89786503656,106748172,12692286,65227723,22955595,(-70689674),7123104,16192188,285064248,37018849,178007424,88934997]⟩,⟨[fr198,fr129,fr2,fr4,fr5,fr6,fr7,fr107,fr40,fr95,fr85,fr122,fr92,fr191,fr12,fr102,fr378,fr338],[3,7239075,13613733,82602540,60,29928833499,14964417276,17791362,2115381,12989320,21176598,(-18476330),1187184,3108072,2698698,37949862,7058515,22905]⟩,⟨[fr198,fr15,fr2,fr4,fr5,fr6,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr415,fr252,fr347],[8,52899832,253159704,333215296,160,79810222664,39905112736,47443632,5641016,169382244,101298568,3165824,(-19939637),7196528,327083344,30540,216856416,144551520]⟩,⟨[fr198,fr2,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr102,fr415,fr238,fr167],[40,215186024,1369899452,296177028,800,199525556660,7020,237218160,28205080,(-270749084),(-283312568),15829120,48390329,35982640,221579388,152700,262507444,229129220]⟩,⟨[fr198,fr129,fr2,fr3,fr4,fr25,fr5,fr100,fr7,fr107,fr40,fr87,fr122,fr92,fr191,fr12,fr413,fr238],[2,22897652,19918362,4972292,61618042,21685782,40,9976277833,351,11860908,1410254,(-22704150),(-32499020),791456,5856073,1799132,15270,10843242]⟩,⟨[fr198,fr129,fr2,fr4,fr5,fr100,fr107,fr40,fr17,fr87,fr96,fr122,fr92,fr191,fr12,fr103,fr104,fr105],[1,11448826,13573478,41651912,20,4988139092,5930454,705127,7635,3105113,18071485,12664866,395728,(-2493409),899566,(-31400522),9035567,351]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr5,fr6,fr7,fr32,fr107,fr40,fr17,fr87,fr96,fr97,fr122,fr92,fr124],[2,1799132,4826518,9075822,83303824,40,19998181426,9976278184,45625760,11860908,1410254,3202956,(-11860908),9036269,9035567,25329732,791456,4986818]⟩,⟨[fr198,fr14,fr129,fr2,fr4,fr25,fr5,fr6,fr7,fr107,fr40,fr17,fr95,fr87,fr96,fr97,fr126,fr92],[6,5397396,54374098,57148374,219990564,29920908,120,59857666998,29928834552,35582724,430870,2248198,11350448,(-1531380),31407219,1484205,3799892,2374368]⟩]
private theorem frk19:FQ.allOk 17 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr203,fr1,fr129,fr2,fr3,fr130,fr4,fr25,fr5,fr6,fr7,fr204,fr17,fr33,fr55,fr12,fr56,fr57,fr58],[4,2820508,45795304,16412432,9944584,21686484,146660376,19947272,80,39905111332,19952556368,23721816,42910897,62177532,23424292,3598264,11352075,1582912,11352075]⟩,⟨[fr203,fr1,fr129,fr76,fr4,fr25,fr5,fr205,fr6,fr7,fr32,fr17,fr33,fr59,fr12,fr56,fr57,fr206],[2,1410254,22897652,2785788,69186092,14117732,40,11860908,19975069786,9976278184,22514120,2900837,13917334,8288192,1799132,7059217,791456,7059217]⟩,⟨[fr203,fr1,fr129,fr2,fr3,fr130,fr4,fr25,fr5,fr6,fr7,fr204,fr17,fr33,fr55,fr62,fr63,fr64,fr58],[4,2820508,45795304,16412432,9944584,21686484,146660376,19947272,80,39905111332,19952556368,23721816,49835734,62177532,23424292,11352075,3598264,1582912,11352075]⟩,⟨[fr203,fr1,fr129,fr76,fr4,fr25,fr5,fr205,fr6,fr7,fr32,fr17,fr33,fr59,fr62,fr63,fr64,fr206],[2,1410254,22897652,2785788,69186092,14117732,40,11860908,19975069786,9976278184,22514120,4980076,13917334,8288192,7059217,1799132,791456,7059217]⟩,⟨[fr203,fr1,fr129,fr2,fr3,fr130,fr4,fr25,fr5,fr6,fr7,fr204,fr17,fr33,fr55,fr66,fr67,fr68,fr58],[4,2820508,45795304,16412432,9944584,21686484,146660376,19947272,80,39905111332,19952556368,23721816,49564043,62177532,23424292,3598264,7753811,1582912,11352075]⟩,⟨[fr203,fr1,fr129,fr76,fr4,fr25,fr5,fr205,fr6,fr7,fr32,fr17,fr33,fr59,fr66,fr67,fr68,fr206],[2,1410254,22897652,2785788,69186092,14117732,40,11860908,19975069786,9976278184,22514120,3461051,13917334,8288192,1799132,5260085,791456,7059217]⟩,⟨[fr203,fr129,fr130,fr77,fr4,fr25,fr5,fr6,fr7,fr37,fr210,fr204,fr40,fr17,fr55,fr66,fr44,fr74,fr58],[3,19321103,2687776,6299174,116294456,14960454,60,29957544460,14964417276,4561862,15025375,17791362,2115381,53060529,14563144,2698698,30718080,1187184,6260250]⟩,⟨[fr203,fr129,fr2,fr4,fr25,fr5,fr205,fr6,fr7,fr32,fr40,fr17,fr59,fr71,fr66,fr44,fr74,fr206],[1,11448826,1492823,34593046,7058866,20,5930454,9983156353,4988139092,6878520,705127,992843,4144096,2885717,899566,1892360,395728,2086750]⟩]
private theorem frk20:FQ.allOk 18 frc20=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperG1280x66 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5401753,6883809,-12284962,-3330223,0,223327,15692015,0,5000000000,-3648014,20,348395,0,250498⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut uv av hmin hg ie z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv hmin hg ie z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (86) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.so h.cz un ut av hmin hg z0x0 z0x1 d0x0 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv av cm ie z0x0 z0x1 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hg ie z0x0 z0x1 d0x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv av cm hmin ie z0x0 z0x1 d0x0 d1x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 hmin z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie hs lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie hk lmu wax0 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz un ut hmin hs rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hi h.bi h.so h.cz un ut uv av cm hmin ie hs hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hi h.bi h.so h.cz un ut uv cm hmin ie hs rv lmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hv.1 h.so h.cz un ut av hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin hg ie high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.hi h.bi h.cz uv hmin ie lm high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz uv hmin ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 wax0 y7 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 y7 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 y7 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 y7 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ie high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv av hmin ie high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hi h.bi h.so h.cz un ut uv av hmin ie high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hL h.q.hi h.bi h.so h.cz un ut uv av cm hmin ie high.eq g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.he.1 h.q.hi h.bi h.so h.cz un ut av cm hmin ie high.eq high.w2 g0x0 y d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 8 ζ h.q.hL h.q.hi h.bi h.cz un ut uv cm hmin ie high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut av hmin ie high.eq high.w2 g0x0 g0x1 y
theorem upperG1281x66 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨31351801,15676026,-24569925,5365409,6920154,-12284962,-3297484,0,150898,50,0,5000000000,-3590669,20,327308,0,253499⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk8 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk9 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv av hmin hg z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x0 z0x1 d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases splitMultiple53 hwke (by decide) (86) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut hmin hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.he.2 hmin hg z0x0 d0x0 d2x0 d3x1 d3x3
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 d0x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 d0x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 d0x0 d4x0 d4x1
      ·rcases splitGap53 h.q.hp (by decide) (79) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut av hg z0x0 z0x1 d0x0 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 d0x0 d4x0 d5x0
        ·rcases step53 r (177) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut av hg z0x0 z0x1 d0x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 d0x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg z0x0 z0x1 d0x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin z0x0 z0x1 d0x0 d1x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 hmin z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 12 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin gr her z0x0 z0x2 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 14 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 15 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 16 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0
     ·rcases step53 k (0) with d2x0|d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz un ut hmin hs g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 18 ζ h.q.hc h.q.he.2 h.bi h.so h.cz re un ut hmin hk g0x0 wax0 wax2 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0 d2x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·rcases step53 k (2) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.hi ie hk d0x0 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin hk g0x0 wax0 wax2 d0x0 d0x5 d1x0 d2x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin hs hL lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin hs rv lmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg la hw high.eq wax0 wax1 wax2
   ·rcases splitMultiple53 hgre (by decide) (-46) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg high.eq wax0 wax1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut av hmin hg la high.eq wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg high.eq wax0 wax1 wax3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg high.eq wax0 wax2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv hmin high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv hmin high.w2 high.w5 g0x0 wax0 y7 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 21 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 y7 d0x2 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 y7 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 y7 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 y7 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 y7 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 25 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 26 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 27 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz av hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 28 ζ h.q.hL h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x2
     ·rcases splitMultiple53 hgre (by decide) (1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 29 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.ha lm high.eq high.w2 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x4 d2x0
     ·rcases splitMultiple53 hrp (by decide) (-43) with d3x0|d3x0
      ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d3x0 d4x0
       ·rcases splitMultiple53 hkpe (by decide) (52) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.hi ie high.eq high.w2 g0x0 d0x0 d1x0 d1x1 d4x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 31 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d1x0 d1x1 d1x5 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 ie high.w2 d1x0 d1x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin high.eq g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut cm hmin la high.eq high.w2 g0x0 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 24 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq high.w2 g0x0 g0x1 y
theorem planG128gapx66 {P:ℤ} (hp0:128≤P):Rules53 .g P ⟨73296875,31644963,-40885418,9973636,23064221,-11448876,-11202962,-5930454,705127,50,0,5000000000,-7159767,20,899566,0,395728⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 25 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz h.oddLimit un ut ezr erz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.oddLimit un ut ya hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.oddLimit un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.oddLimit un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.oddLimit un ut hmin ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz h.oddLimit un ut hmin hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 un uk ya hmin hg z0x1 d0x0 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut av ya hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut av ya hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut uv ya hmin hg ie ef her z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv cm hmin ef hw z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin hg her hw z0x0 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.oddLimit un ut uv hmin hw z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.oddLimit un ut uv hmin ef hw z0x1 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.oddLimit un ut uv cm hmin ef hw z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.oddLimit un ut uv hmin ef hw z0x1 d0x0 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin hg her hw z0x0 z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hmin hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hmin hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya hmin hg hs lmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.oddLimit un ut uv hmin hg hk lmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.oddLimit re un ut hmin hk g0x0 wax0 wax2 d0x0 d1x0
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.cz un ut hmin hs g0x0 wax0 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.oddLimit un ut hmin hs g0x0 wax0 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.oddLimit re un ut hmin hk g0x0 wax0 wax2 d0x0 d2x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ya hmin hk g0x0 wax0 wax2 d0x0 d0x1 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 6 ζ h.q.he.2 h.q.ha h.b0 h.bi h.so h.cz un ut av ue ya cm hmin hs lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk20 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.oddLimit un ut uv cm hmin hk rv lmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 29 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut ya hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hmin hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hmin hg la high.eq wax0 wax1 wax3
   ·rcases splitMultiple53 hkpe (by decide) (21) with d0x0|d0x0
    ·rcases splitMultiple53 htri (by decide) (6) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz un ut ya hmin hg la high.eq wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz un ut ya hmin hg ie wax0 wax2 d0x0 d1x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya high.eq g0x0 wax0 wax2 d0x0 d1x0 d2x0
     ·rcases splitMultiple53 hgre (by decide) (-7) with d2x0|d2x0
      ·rcases splitMultiple53 hkpe (by decide) (25) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz av ya hg high.eq wax0 wax2 d2x0 d3x0 d4x0 d5x0
         ·rcases splitMultiple53 hgap (by decide) (22) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.bi h.cz un ut la high.eq g0x0 wax0 wax2 d2x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ya d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.1 wax0 d3x0 d6x0 d7x0
          ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 high.eq g0x0 d2x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax2 d1x0 d5x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 1 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d1x0 d3x0 d5x2
        ·rcases splitMultiple53 hgap (by decide) (21) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hg ie high.eq wax0 wax2 d1x0 d4x0 d4x1 d4x5 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3 d5x0
       ·rcases splitMultiple53 hrp (by decide) (-24) with d4x0|d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 6 high.eq g0x0 d2x0 d4x0 d5x0
         ·rcases splitMultiple53 htri (by decide) (8) with d6x0|d6x0
          ·rcases splitMultiple53 hgap (by decide) (24) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut ya hg la high.eq wax0 wax2 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz un ut ya hg la high.eq wax0 wax2 d6x0 d7x0
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
            ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz av ya high.eq g0x0 wax0 wax2 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 11 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut ya high.eq g0x0 wax0 wax2 d4x0 d6x0 d7x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax2 d4x0 d7x0 d9x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 2 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq wax0 d4x0 d9x2
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.he.2 hg high.eq wax0 d4x0 d7x0 d8x1 d8x3
           ·rcases splitMultiple53 hgap (by decide) (26) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv ya hg high.eq wax0 wax2 d7x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 7 h.q.he.2 high.eq g0x0 d6x0 d8x0 d9x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax2 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hg high.eq wax0 wax2 d9x0 d10x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz av ya hg high.eq wax0 wax2 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut ya hg high.eq wax0 wax2 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax2 d3x0 d6x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax2 d1x0 d6x2
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya high.eq g0x0 wax0 wax2 d3x0 d5x0 d5x1 d5x5 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ya hg ie high.eq wax0 wax2 d4x0 d5x0 d5x1 d5x5 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz un ut ya hg la high.eq wax0 wax2 d1x0 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 23 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv ya hmin high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitMultiple53 hgap (by decide) (21) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 24 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0 d2x0
      ·rcases splitMultiple53 hkpe (by decide) (27) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 25 ζ h.q.hc h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 8 h.q.he.2 wax0 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 hkpe (by decide) (30) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 26 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d4x0 d5x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 27 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0 d5x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 28 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 29 ζ h.q.hc h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d6x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya hmin high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (21) with d3x0|d3x0
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hi hmin hg high.eq d0x1 d0x2 d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 31 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x1 d4x2
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 1 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 9 h.q.he.2 high.eq g0x0 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 hrp (by decide) (-25) with d5x0|d5x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d0x1 d5x0 d6x0
          ·rcases splitMultiple53 hgre (by decide) (1) with d7x0|d7x0
           ·rcases step53 k (133) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d6x0 d8x0
            ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d1x0 d8x0 d9x0
             ·rcases splitMultiple53 hgap (by decide) (29) with d10x0|d10x0
              ·rcases h.highCash64 high with ⟨d11x0,d11x1⟩|d11x0|⟨d11x0,d11x1,d11x2,d11x3⟩|⟨d11x0,d11x1,d11x2,d11x3⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.hi hg high.eq d0x1 d0x2 d1x0 d9x0 d10x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 3 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d9x0 d11x1 d11x2
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d12x0|d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 4 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d9x0 d10x0 d12x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 5 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d9x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 10 high.eq g0x0 d7x0 d10x0 d11x0
               ·rcases splitMultiple53 hrp (by decide) (-33) with d12x0|d12x0
                ·rcases splitMultiple53 hkpe (by decide) (41) with d13x0|d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d7x0 d12x0 d13x0
                 ·rcases h.highCash64 high with ⟨d14x0,d14x1⟩|d14x0|⟨d14x0,d14x1,d14x2,d14x3⟩|⟨d14x0,d14x1,d14x2,d14x3⟩
                  ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d14x0
                  ·rcases splitMultiple53 htri (by decide) (0) with d15x0|d15x0
                   ·rcases splitMultiple53 h.hd (by decide) (12) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.he.2 high.eq wax0 d12x0 d13x0 d16x0
                    ·rcases step53 k (173) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 5 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d16x0 d17x0
                     ·rcases splitMultiple53 h.hd (by decide) (13) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d1x0 d17x0 d18x0
                      ·rcases splitMultiple53 hkpe (by decide) (47) with d19x0|d19x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 6 h.q.hi h.q.ha lm high.eq g0x0 wax0 d0x1 d1x0 d18x0 d19x0
                       ·rcases splitMultiple53 h.hd (by decide) (14) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 6 h.q.he.2 hg high.eq wax0 d15x0 d19x0 d20x0
                        ·rcases splitMultiple53 hrp (by decide) (-41) with d21x0|d21x0
                         ·rcases splitMultiple53 hkpe (by decide) (51) with d22x0|d22x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 7 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d7x0 d21x0 d22x0
                          ·rcases splitMultiple53 h.hd (by decide) (15) with d23x0|d23x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 7 h.q.he.2 high.eq wax0 d21x0 d22x0 d23x0
                           ·rcases step53 w (341) with d24x0|d24x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d1x0 d23x0 d24x0
                            ·rcases splitMultiple53 h.hd (by decide) (16) with d25x0|d25x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.he.2 lm high.eq g0x0 d0x1 d1x0 d15x0 d24x0 d25x0
                             ·rcases splitMultiple53 hrp (by decide) (-46) with d26x0|d26x0
                              ·rcases splitMultiple53 h.hd (by decide) (17) with d27x0|d27x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 11 high.eq g0x0 d7x0 d26x0 d27x0
                               ·rcases splitMultiple53 hrp (by decide) (-49) with d28x0|d28x0
                                ·rcases splitMultiple53 hkpe (by decide) (61) with d29x0|d29x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 8 h.q.ha lm high.eq high.w2 g0x0 wax0 d0x1 d7x0 d28x0 d29x0
                                 ·rcases splitMultiple53 h.hd (by decide) (18) with d30x0|d30x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 8 h.q.he.2 high.eq wax0 d28x0 d29x0 d30x0
                                  ·rcases step53 k (253) with d31x0|d31x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 9 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d30x0 d31x0
                                   ·rcases splitMultiple53 h.hd (by decide) (19) with d32x0|d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d1x0 d31x0 d32x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d7x0 d32x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 12 h.q.hi hg d0x1 d1x0 d15x0 d27x0 d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 13 h.q.hi hg d0x1 d1x0 d15x0 d25x0 d26x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 14 h.q.hi hg d0x1 d1x0 d15x0 d20x0 d21x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 10 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d12x0 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 11 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d12x0 d14x1 d14x2
                  ·rcases splitMultiple53 h.hd (by decide) (12) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.he.2 high.eq wax0 d12x0 d13x0 d15x0
                   ·rcases splitMultiple53 hgap (by decide) (34) with d16x0|d16x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 12 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d15x0 d16x0
                    ·rcases splitMultiple53 h.hd (by decide) (13) with d17x0|d17x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.he.2 lm high.w5 g0x0 d0x1 d1x0 d14x1 d16x0 d17x0
                     ·rcases step53 w (299) with d18x0|d18x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d1x0 d14x1 d17x0 d18x0
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d19x0|d19x0
                       ·rcases splitMultiple53 h.hd (by decide) (14) with d20x0|d20x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 14 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d18x0 d19x0 d20x0
                        ·rcases splitMultiple53 htri (by decide) (1) with d21x0|d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 15 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d1x0 d14x1 d19x0 d20x0 d21x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 16 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d1x0 d19x0 d20x0 d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d17x0 d19x0
                ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 18 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x1 d1x0 d11x0 d12x0 d13x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d11x0 d13x1 d13x2
                 ·rcases splitMultiple53 htri (by decide) (1) with d14x0|d14x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 20 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d11x0 d13x1 d14x0
                  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d15x0|d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d1x0 d11x0 d14x0 d15x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 22 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d11x0 d15x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.ha lm high.eq high.w2 d0x1 d7x0
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 23 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hg high.eq wax0 wax1 wax2 d0x1 d1x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 24 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d6x1 d6x2
          ·rcases splitMultiple53 hgre (by decide) (-1) with d7x0|d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 25 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 26 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 27 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 wax1 wax2 d1x0 d4x0 d6x1 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 28 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 ie high.w2 d0x1 d1x0 d1x1
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 28 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 wax1 wax2 d0x1 d0x2 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 ie high.w2 d0x1 d1x0 d1x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uv ya hmin ie high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 30 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 y7 d0x2 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya hmin high.eq high.w2 g0x0 wax0 y7 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (85) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.he.2 h.q.ha hmin hg lm d0x1 d1x0 d2x0
       ·rcases splitMultiple53 hgap (by decide) (21) with d3x0|d3x0
        ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hi hmin hg high.eq d0x1 d0x2 d1x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq g0x0 wax0 y7 d0x1 d1x0 d4x1 d4x2
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 y7 d0x1 d1x0 d3x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d5x0
        ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 9 h.q.he.2 high.eq g0x0 d2x0 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 wax0 y7 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 y7 d0x1 d0x2 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 ie high.w2 d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 wax0 y7 d0x1 d0x2 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 ie high.w2 d0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya hmin high.eq high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hmin la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya hmin la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz av ya hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x0
     ·rcases step53 e (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 9 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 10 ζ h.q.hL h.q.ha h.bi h.cz h.pay.pole.1 ut ya hmin high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2 d3x0
     ·rcases splitMultiple53 hgre (by decide) (1) with d3x0|d3x0
      ·rcases step53 k (181) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 10 h.q.he.2 hmin lm high.eq g0x0 d0x0 d1x0 d2x1 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 11 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 g0x1 y d1x0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hrp (by decide) (-49) with d6x0|d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 16 high.eq g0x0 d3x0 d6x0 d7x0
          ·rcases splitMultiple53 hrp (by decide) (-54) with d8x0|d8x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 17 high.eq g0x0 d3x0 d8x0 d9x0
            ·rcases step53 k (249) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 11 h.q.he.2 lm high.eq g0x0 d0x0 d1x0 d2x1 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 g0x1 y d1x0 d3x0 d10x0 d11x0
              ·rcases splitMultiple53 hkpe (by decide) (68) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 12 h.q.hi h.q.ha lm high.eq high.w2 g0x0 d0x0 d2x1 d11x0 d12x0
               ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d13x0
                ·rcases splitMultiple53 htri (by decide) (0) with d14x0|d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (12) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 13 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 g0x1 y d1x0 d12x0 d14x0 d15x0
                  ·rcases splitMultiple53 hgap (by decide) (69) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 6 h.q.hi high.eq g0x0 d1x0 d2x1 d14x0 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (13) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 18 high.eq g0x0 d3x0 d16x0 d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 14 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 g0x1 y d0x0 d1x0 d3x0 d17x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 15 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 g0x1 y d0x0 d1x0 d2x2 d12x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 16 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d11x0 d13x1 d13x2
                ·rcases splitMultiple53 hgre (by decide) (-1) with d14x0|d14x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 17 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d12x0 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 18 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x1 d11x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 19 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 g0x1 y d0x0 d1x0 d12x0 d13x1 d14x0
           ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.hi high.eq g0x0 d1x0 d2x1 d2x2 d7x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 20 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d7x0 d9x1 d9x2
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 21 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d7x0 d8x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 22 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x1 d7x0 d10x0
         ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d2x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 23 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 24 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d5x0 d7x1 d7x2
          ·rcases splitMultiple53 htri (by decide) (1) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 25 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pole.1 ut ya lm high.eq g0x0 g0x1 y d0x0 d1x0 d5x0 d7x1 d8x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 26 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d5x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 27 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya high.eq high.w5 g0x0 g0x1 y d0x0 d1x0 d2x1 d5x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.ha lm high.eq high.w2 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 28 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 28 ζ h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut ya hmin lm high.eq g0x0 g0x1 y d0x0 d1x0 d2x1 d2x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 29 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya hmin high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 30 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ya cm hmin la high.eq g0x0 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hgap (by decide) (64) with d2x0|d2x0
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 31 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm hmin lm g0x0 y d0x0 d0x1 d1x0 d2x0 d3x0
      ·rcases h.mains60 high with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 0 ζ h.q.hi h.bi h.so h.cz av ya cm hmin lm g0x0 y d0x0 d0x1 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 1 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm hmin high.eq g0x0 y d0x0 d0x1 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 2 ζ h.q.hi h.bi h.cz h.pay.pole.1 ut ya cm hmin high.eq g0x0 y d0x0 d0x1 d1x0 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 3 ζ h.q.hi h.bi h.cz h.pay.pole.1 ut ya cm hmin high.eq g0x0 y d0x0 d0x1 d1x0 d2x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 4 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm hmin high.eq g0x0 y d0x0 d0x1 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm hmin high.eq g0x0 y d0x0 d0x1 d3x1
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 8 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d2x0 d3x0
      ·rcases splitMultiple53 hgap (by decide) (72) with d4x0|d4x0
       ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 6 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d3x0 d4x0 d5x0
        ·rcases h.mains60 high with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 7 ζ h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 8 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d3x0 d4x0 d6x2
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 9 ζ h.q.hi h.bi h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d3x0 d4x0 d5x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d5x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d5x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 10 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d3x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d3x0 d5x1
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 9 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d4x0 d5x0
        ·rcases splitMultiple53 hgap (by decide) (80) with d6x0|d6x0
         ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 12 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d5x0 d6x0 d7x0
          ·rcases h.mains60 high with ⟨d8x0,d8x1⟩|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 13 ζ h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d5x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 14 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d5x0 d6x0 d8x2
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 15 ζ h.q.hi h.bi h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d5x0 d6x0 d7x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d7x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d7x0 d8x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 16 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d5x0 d7x1 d7x2
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 17 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d5x0 d7x1
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 10 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d6x0 d7x0
          ·rcases splitMultiple53 hgap (by decide) (88) with d8x0|d8x0
           ·rcases h.highCash64 high with ⟨d9x0,d9x1⟩|d9x0|⟨d9x0,d9x1,d9x2,d9x3⟩|⟨d9x0,d9x1,d9x2,d9x3⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 18 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d7x0 d8x0 d9x0
            ·rcases h.mains60 high with ⟨d10x0,d10x1⟩|⟨d10x0,d10x1,d10x2,d10x3⟩|⟨d10x0,d10x1,d10x2,d10x3⟩|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩|⟨d10x0,d10x1,d10x2,d10x3,d10x4⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 19 ζ h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d7x0 d8x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 20 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d7x0 d8x0 d10x2
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 21 ζ h.q.hi h.bi h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d7x0 d8x0 d9x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d9x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 9 h.q.hv.1 ie lm high.eq d9x0 d10x1
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 22 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d7x0 d9x1 d9x2
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 23 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d7x0 d9x1
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 11 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (96) with d10x0|d10x0
             ·rcases h.highCash64 high with ⟨d11x0,d11x1⟩|d11x0|⟨d11x0,d11x1,d11x2,d11x3⟩|⟨d11x0,d11x1,d11x2,d11x3⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 24 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d9x0 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 25 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d9x0 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 26 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d9x0 d11x1 d11x2
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 27 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d9x0 d11x1
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 12 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d10x0 d11x0
              ·rcases splitMultiple53 hgap (by decide) (104) with d12x0|d12x0
               ·rcases h.highCash64 high with ⟨d13x0,d13x1⟩|d13x0|⟨d13x0,d13x1,d13x2,d13x3⟩|⟨d13x0,d13x1,d13x2,d13x3⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 28 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d11x0 d12x0 d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 29 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d11x0 d12x0 d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 30 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d11x0 d13x1 d13x2
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk18 31 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d11x0 d13x1
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 13 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d12x0 d13x0
                ·rcases splitMultiple53 hgap (by decide) (112) with d14x0|d14x0
                 ·rcases h.highCash64 high with ⟨d15x0,d15x1⟩|d15x0|⟨d15x0,d15x1,d15x2,d15x3⟩|⟨d15x0,d15x1,d15x2,d15x3⟩
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 0 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d13x0 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 1 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d13x0 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 2 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d13x0 d15x1 d15x2
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d13x0 d15x1
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d14x0 d15x0
                  ·rcases splitMultiple53 hgap (by decide) (120) with d16x0|d16x0
                   ·rcases h.highCash64 high with ⟨d17x0,d17x1⟩|d17x0|⟨d17x0,d17x1,d17x2,d17x3⟩|⟨d17x0,d17x1,d17x2,d17x3⟩
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 4 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d15x0 d16x0 d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 5 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d15x0 d16x0 d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 6 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d15x0 d17x1 d17x2
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d15x0 d17x1
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 15 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d16x0 d17x0
                    ·rcases splitMultiple53 hgap (by decide) (128) with d18x0|d18x0
                     ·rcases h.highCash64 high with ⟨d19x0,d19x1⟩|d19x0|⟨d19x0,d19x1,d19x2,d19x3⟩|⟨d19x0,d19x1,d19x2,d19x3⟩
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 8 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm g0x0 y d0x0 d0x1 d1x0 d17x0 d18x0 d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 9 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm g0x0 y d0x0 d0x1 d1x0 d17x0 d18x0 d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 10 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d17x0 d19x1 d19x2
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d17x0 d19x1
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 16 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d18x0 d19x0
                      ·rcases splitMultiple53 hkpe (by decide) (136) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 12 ζ h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut ya cm lm high.w2 g0x0 y d0x1 d19x0 d20x0
                       ·rcases h.highCash64 high with ⟨d21x0,d21x1⟩|d21x0|⟨d21x0,d21x1,d21x2,d21x3⟩|⟨d21x0,d21x1,d21x2,d21x3⟩
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av ya cm lm high.eq g0x0 y d0x0 d0x1 d1x0 d20x0 d21x0
                        ·rcases splitMultiple53 htri (by decide) (0) with d22x0|d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (17) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 10 h.q.he.2 high.eq g0x0 d0x0 d20x0 d22x0 d23x0
                          ·rcases splitMultiple53 hgap (by decide) (144) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 14 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm high.w2 g0x0 y d0x1 d1x0 d22x0 d23x0 d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (18) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 17 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d24x0 d25x0
                            ·rcases splitMultiple53 hgap (by decide) (152) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 15 ζ h.q.hi h.bi h.so h.cz un ut ya cm lm high.w2 g0x0 y d0x1 d1x0 d22x0 d25x0 d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (19) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 18 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d26x0 d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 16 ζ h.q.he.2 h.q.hi h.bi h.cz un ut ya cm lm la g0x0 y d0x0 d0x1 d1x0 d22x0 d27x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 17 ζ h.q.he.1 h.q.hi h.bi h.cz un ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d20x0 d21x0 d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 18 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d1x0 d20x0 d21x1 d21x2
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 19 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pole.1 ut ya cm high.eq g0x0 y d0x0 d0x1 d19x0 d21x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 20 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ya cm hmin high.eq high.w2 g0x0 y d0x0 d0x1 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 21 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut uv ya cm hmin high.eq high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk19 22 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ya cm hmin lm high.eq high.w2 high.w5 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
