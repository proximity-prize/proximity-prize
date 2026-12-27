import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 164626 (.v 1))) (.mul (-258036) (.v 2))) (.mul 58625 (.v 3))) (.mul 70402 (.sub (.v 4) (.v 5)))) (.mul (-129016) (.v 6))) (.mul (-41375) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11102 (.v 11))) (.mul 143526 (.v 10))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 499 (.v 14))) (.mul 610 (.v 15))) (.mul 2694 (.v 16))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr17:FQ.R:=.le (.k 16) (.v 12)
private noncomputable def fr18:FQ.R:=.le (.mul 0 (.k 16)) (.v 16)





private noncomputable def fr24:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.mul (-2) (.k 16)) (.v 14)
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr28:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
private noncomputable def fr29:FQ.R:=.le (.mul (-3) (.k 16)) (.v 16)
private noncomputable def fr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 16))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr32:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr33:FQ.R:=.le (.mul (-8) (.k 16)) (.v 15)
private noncomputable def fr34:FQ.R:=.le (.mul (-6) (.k 16)) (.v 16)

private noncomputable def fr36:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.mul (-12) (.k 16)) (.v 15)

private noncomputable def fr39:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def fr42:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr43:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr44:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr46:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr47:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def fr48:FQ.R:=.le (.neg (.k 16)) (.v 14)
private noncomputable def fr49:FQ.R:=.le (.mul (-2) (.k 16)) (.v 16)
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr51:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr53:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 16))
private noncomputable def fr54:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def fr55:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def fr56:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr57:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr58:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 164626 (.v 1))) (.mul (-258036) (.v 2))) (.mul 58625 (.v 3))) (.mul 70402 (.sub (.v 4) (.v 5)))) (.mul (-129016) (.v 6))) (.mul (-41375) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11102 (.v 11))) (.mul 158043 (.v 6))) (.mul 143526 (.v 10))) (.mul (-35663) (.v 17))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 499 (.v 14))) (.mul 610 (.v 15))) (.mul 2694 (.v 16))) (.k 0)
private noncomputable def fr59:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr60:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr61:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 11)
private noncomputable def fr62:FQ.R:=.le (.k 16) (.v 17)
private noncomputable def fr63:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr64:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr65:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr66:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr67:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr69:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 8)) (.add (.v 7) (.v 4))

private noncomputable def fr71:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def fr72:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def fr73:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.k 16)) (.v 17)
private noncomputable def fr75:FQ.R:=.eq (.v 11) (.v 17)
private noncomputable def fr76:FQ.R:=.eq (.v 17) (.mul 3 (.k 16))
private noncomputable def fr77:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 11))
private noncomputable def fr78:FQ.R:=.le (.mul 4 (.k 16)) (.v 17)
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)

private noncomputable def fr81:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 15)
private noncomputable def fr82:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr83:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr84:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr85:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def fr86:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr87:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr89:FQ.R:=.le (.v 1) (.k 17)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr91:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr92:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr93:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr94:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 4)
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr96:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr99:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr101:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr102:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr103:FQ.R:=.le (.mul (-5) (.k 16)) (.v 15)
private noncomputable def fr104:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr105:FQ.R:=.le (.v 18) (.k 16)
private noncomputable def fr106:FQ.R:=.le (.mul (-4) (.k 16)) (.v 16)
private noncomputable def fr107:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr108:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def fr109:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def fr110:FQ.R:=.le (.mul 3 (.k 16)) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.mul 6 (.k 16)) (.v 16)
private noncomputable def fr112:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def fr114:FQ.R:=.le (.v 18) (.mul 2 (.k 16))
private noncomputable def fr115:FQ.R:=.le (.mul 9 (.k 16)) (.v 15)
private noncomputable def fr116:FQ.R:=.le (.v 18) (.mul 3 (.k 16))
private noncomputable def fr117:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 13)
private noncomputable def fr118:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 16))) (.v 14)

private noncomputable def fr120:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr122:FQ.R:=.eq (.v 17) (.k 16)
private noncomputable def fr123:FQ.R:=.le (.sub (.v 19) (.k 16)) (.v 13)
private noncomputable def fr124:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 16))) (.v 14)
private noncomputable def fr125:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr126:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr127:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr128:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr129:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr130:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr131:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr132:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr133:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def fr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 16))
private noncomputable def fr138:FQ.R:=.le (.v 4) (.k 15)
private noncomputable def fr139:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr140:FQ.R:=.le (.mul (-9) (.k 16)) (.v 15)
private noncomputable def fr141:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 4)
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))

private noncomputable def fr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 16))

private noncomputable def fr146:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr148:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr149:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def fr150:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def fr152:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def fr153:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr154:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 8)) (.v 4))
private noncomputable def fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr156:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr158:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr159:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr160:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr161:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 0)
private noncomputable def fr162:FQ.R:=.le (.v 1) (.k 14)
private noncomputable def fr163:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr164:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr167:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr168:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def fr169:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 16))
private noncomputable def fr171:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr172:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr173:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 7))
private noncomputable def fr174:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr175:FQ.R:=.le (.add (.v 2) (.k 1)) (.v 4)
private noncomputable def fr176:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr177:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def fr178:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr179:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 16))
private noncomputable def fr182:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def fr183:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr184:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr185:FQ.R:=.le (.v 4) (.k 12)
private noncomputable def fr186:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr187:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr188:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)
private noncomputable def fr189:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def fr190:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 6))
private noncomputable def fr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 4 (.k 16))
private noncomputable def fr192:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 6))
private noncomputable def fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr194:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr195:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr196:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def fr197:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr198:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def fr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr200:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr201:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def fr202:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr203:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr204:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def fr205:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr206:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr207:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr208:FQ.R:=.le (.v 1) (.k 12)
private noncomputable def fr209:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr210:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr212:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr213:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr214:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def fr215:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr217:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def fr218:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr220:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr221:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr222:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr223:FQ.R:=.eq (.v 7) (.k 16)
private noncomputable def fr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def fr225:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr226:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr227:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def fr228:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr229:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr230:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr231:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr232:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr233:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr234:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr235:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr236:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr237:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr238:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr239:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr240:FQ.R:=.le (.v 9) (.k 71)
private noncomputable def fr241:FQ.R:=.le (.v 5) (.k 22)
private noncomputable def fr242:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr243:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def fr244:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr246:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr247:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr248:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 5))
private noncomputable def fr249:FQ.R:=.le (.v 0) (.k 12)
private noncomputable def fr250:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr251:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr252:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr253:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr254:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr255:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr256:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr257:FQ.R:=.le (.v 2) (.k 11)
private noncomputable def fr258:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr260:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 0)
private noncomputable def fr261:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr262:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr263:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr264:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr265:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr266:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr267:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr268:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def fr269:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def fr270:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr271:FQ.R:=.le (.v 9) (.k 231)
private noncomputable def fr272:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr273:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
private noncomputable def fr274:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 4)

private noncomputable def fr276:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr277:FQ.R:=.eq (.v 17) (.mul 2 (.k 16))
private noncomputable def fr278:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def fr279:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def fr280:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr71,fr72],[1,1]⟩,⟨[fr197,fr264],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr249,fr250,fr251],[1,1,1]⟩,⟨[fr259,fr260,fr261],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr85,fr30,fr86,fr87,fr88,fr89],[12,1,6,(-6),2,10]⟩,⟨[fr159,fr85,fr160,fr142,fr161,fr162],[4,8,(-4),1,4,8]⟩,⟨[fr85,fr160,fr144,fr87,fr88,fr208],[12,(-6),1,(-6),2,10]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr5,fr39,fr40,fr41,fr42],[4,4,4,1,4]⟩,⟨[fr5,fr39,fr40,fr53,fr54],[4,4,4,1,4]⟩,⟨[fr167,fr168,fr169,fr170,fr171,fr172,fr173],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr167,fr168,fr169,fr191,fr171,fr172,fr192],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr245,fr3,fr265,fr178,fr179,fr266],[2,1,1,(-3),1,1]⟩,⟨[fr174,fr265,fr178,fr179,fr233],[1,1,(-5),1,1]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr174,fr175,fr176,fr177,fr178,fr179,fr180],[2,2,1,1,2,(-2),1,2]⟩,⟨[fr146,fr26,fr126,fr5,fr148,fr196,fr182,fr204],[4,14,6,2,2,1,4,6]⟩,⟨[fr5,fr213,fr7,fr214,fr215,fr176,fr216,fr217],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr5,fr174,fr215,fr176,fr177,fr242,fr243,fr244],[3,3,1,3,2,3,3,2]⟩,⟨[fr5,fr213,fr254,fr214,fr174,fr255,fr256,fr257],[3,2,3,4,1,1,3,6]⟩,⟨[fr245,fr213,fr214,fr176,fr265,fr178,fr179,fr248],[3,1,2,(-1),1,(-5),(-1),3]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr26,fr126,fr2,fr5,fr129,fr130,fr131,fr132,fr133],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr26,fr126,fr2,fr5,fr129,fr130,fr131,fr132,fr134],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr26,fr126,fr2,fr5,fr129,fr130,fr132,fr137,fr138],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr26,fr126,fr2,fr5,fr129,fr130,fr132,fr193,fr194],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr220,fr221,fr222,fr223,fr224,fr225,fr226,fr227],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr5,fr230,fr174,fr231,fr232,fr233,fr234],[3,1,3,1,2,2,1]⟩,⟨[fr245,fr5,fr213,fr246,fr231,fr232,fr247,fr242,fr248],[3,3,3,1,1,2,1,2,4]⟩,⟨[fr5,fr236,fr221,fr222,fr223,fr224,fr227,fr258],[12,12,4,12,8,(-3),12,8]⟩,⟨[fr220,fr221,fr222,fr223,fr267,fr225,fr226,fr268],[14,4,12,8,3,6,6,12]⟩,⟨[fr5,fr236,fr221,fr222,fr223,fr267,fr268,fr258],[12,12,4,12,8,3,12,8]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr146,fr26,fr126,fr147,fr5,fr148,fr149,fr150,fr151,fr152],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr146,fr26,fr126,fr147,fr5,fr148,fr149,fr150,fr181,fr182],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr26,fr147,fr5,fr148,fr149,fr183,fr150,fr181,fr184,fr185],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[fr146,fr26,fr147,fr5,fr149,fr195,fr150,fr196,fr182,fr197],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr31,fr5,fr235,fr149,fr236,fr237,fr224,fr238,fr239,fr240,fr241],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[fr31,fr5,fr235,fr149,fr236,fr237,fr267,fr238,fr239,fr271,fr241],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem frk10:FQ.allOk 10 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[5,55510,10,20,9,323110,20,1580453,717670,20,145144,499946,(-293089),15645,2495,3050,13470]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr17,fr18],[5,55510,10,20,9,323110,1580453,717670,20,145144,499946,(-293089),15645,2495,3050,20,13470]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr26,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr27,fr28,fr29],[4,44408,12516,1996,44,16,72,258488,16,1264348,574136,16,116108,400000,(-58625),2440,10776]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr26,fr5,fr7,fr8,fr9,fr10,fr11,fr27,fr28,fr17,fr18],[4,44408,12516,1996,44,16,72,258488,1264348,574136,16,116108,400000,(-58625),2440,16,10776]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr31,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr32,fr33,fr34],[4,44408,12516,1996,8,16,36,258488,16,1264276,574136,16,116072,400000,(-58625),2440,10776]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr31,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr36,fr37,fr34],[4,44408,12516,1996,8,16,36,258488,16,1264276,574136,16,116072,400000,58625,2440,10776]⟩,⟨[fr0,fr1,fr24,fr3,fr5,fr43,fr6,fr7,fr8,fr9,fr44,fr45,fr46,fr47,fr48,fr49,fr50],[3,33306,9387,258026,235819,41953,12,774099,430602,12,258014,174141,15053,1830,1497,8082,129034]⟩,⟨[fr0,fr1,fr24,fr25,fr51,fr3,fr5,fr7,fr8,fr9,fr44,fr45,fr52,fr46,fr47,fr17,fr18],[2,22204,6258,998,141960,58026,129244,516066,287068,8,116072,200000,58054,31541,1220,8,5388]⟩,⟨[fr0,fr1,fr24,fr25,fr3,fr5,fr43,fr6,fr7,fr8,fr9,fr44,fr45,fr47,fr55,fr56,fr57],[3,33306,9387,1497,258026,235819,41953,12,774099,430602,12,258014,174141,1830,6971,8082,129034]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr58,fr24,fr25,fr51,fr59,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr61,fr62,fr63,fr64,fr56,fr65],[1,3129,499,23275,30163,87901,23279,4,370651,143534,112618,4,11102,80051,52302,610,2694,52306]⟩,⟨[fr58,fr24,fr25,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr61,fr62,fr63,fr68,fr64,fr56,fr69],[20,62580,9980,167704,280,2208548,916108,80,7404792,2870680,748044,80,222040,1005428,748244,74449,12200,53880,748324]⟩,⟨[fr58,fr24,fr25,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr61,fr62,fr63,fr68,fr64,fr34,fr65],[12,37548,5988,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,2165,7320,32328,748324]⟩,⟨[fr58,fr24,fr25,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr61,fr62,fr63,fr68,fr64,fr34,fr69],[20,62580,9980,167704,280,2208548,916108,80,7404792,2870680,748044,80,222040,1005428,748244,128329,12200,53880,748324]⟩,⟨[fr58,fr24,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr61,fr62,fr63,fr27,fr37,fr14,fr34,fr65],[12,37548,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,24125,7320,5988,32328,748324]⟩,⟨[fr58,fr24,fr51,fr26,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr61,fr62,fr63,fr27,fr37,fr14,fr34,fr69],[20,62580,167704,280,2208548,916108,80,7405632,2870680,748324,80,222040,1005428,748244,164929,12200,9980,53880,748324]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr63,fr73,fr27,fr37,fr74,fr75,fr34],[12,37548,5988,348372,1175464,400000,48,4244504,1722408,1148108,48,348324,748324,24125,7320,453592,(-133224),32328]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr63,fr73,fr27,fr37,fr76,fr77,fr34],[12,37548,5988,348372,1175464,400000,48,4244504,1722408,1148108,48,348324,748324,24125,7320,(-409184),44408,32328]⟩,⟨[fr58,fr24,fr25,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr63,fr27,fr37,fr78,fr79,fr65,fr34],[12,37548,5988,399952,1175464,400000,48,3844552,1722408,748156,48,748276,24125,7320,1068692,133224,748324,32328]⟩,⟨[fr58,fr24,fr25,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr63,fr27,fr37,fr78,fr79,fr69,fr34],[20,62580,9980,167704,280,2208548,916108,80,7404792,2870680,748044,80,748244,164929,12200,783388,222040,748324,53880]⟩,⟨[fr58,fr25,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr61,fr62,fr63,fr81,fr32,fr13,fr34,fr65],[12,5988,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,7320,2165,37548,32328,748324]⟩,⟨[fr58,fr25,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr61,fr62,fr82,fr73,fr83,fr81,fr13,fr34,fr84],[4,1996,216108,16,358488,16,1032132,574136,16,44408,117864,100000,216108,15945,2440,12516,10776,632144]⟩,⟨[fr58,fr25,fr3,fr5,fr43,fr6,fr90,fr9,fr61,fr63,fr81,fr32,fr13,fr34,fr69,fr91,fr92,fr93,fr94],[6,2994,100503,612293,224561,24,861204,24,66612,174162,3660,13363,18774,16164,73683,475810,(-73683),174210,251357]⟩,⟨[fr58,fr24,fr25,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr61,fr62,fr63,fr95,fr81,fr34,fr65],[12,37548,5988,399952,1175464,400000,48,3844552,1722408,748156,48,133224,1201916,748276,2165,7320,32328,748324]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr6,fr7,fr8,fr60,fr67,fr9,fr61,fr63,fr96,fr97,fr81,fr36,fr34,fr69],[4,12516,1996,533988,258488,16,2028548,574136,849050,49122,16,44408,133972,17864,449122,2440,65945,10776,49122]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr6,fr7,fr8,fr60,fr9,fr61,fr63,fr73,fr96,fr97,fr99,fr28,fr34],[4,12516,1996,533988,258488,16,1930304,574136,898172,16,44408,133972,98244,17864,400000,58625,2440,10776]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr6,fr7,fr8,fr60,fr9,fr61,fr63,fr73,fr96,fr97,fr101,fr37,fr34],[4,12516,1996,533988,258488,16,1930304,574136,898172,16,44408,133972,98244,17864,400000,58625,2440,10776]⟩,⟨[fr58,fr1,fr3,fr4,fr5,fr43,fr6,fr7,fr8,fr9,fr63,fr102,fr121,fr122,fr109,fr110,fr115,fr111],[6,66612,174186,17427,528753,141021,24,1548198,861204,24,174162,24125,356735,213978,18774,2994,3660,16164]⟩,⟨[fr58,fr1,fr25,fr126,fr5,fr43,fr6,fr7,fr8,fr9,fr63,fr139,fr122,fr32,fr13,fr140,fr34,fr141],[28,310856,13972,683612,3241576,1432160,112,7224924,4018952,112,812756,1496480,998564,305705,87612,17080,75432,2244916]⟩,⟨[fr58,fr1,fr24,fr25,fr26,fr5,fr43,fr6,fr7,fr8,fr153,fr63,fr154,fr122,fr155,fr156,fr106,fr157,fr158],[2,22204,6258,998,390382,287310,158066,8,516066,287068,8,274190,8,71342,(-18831),1220,5388,216136,274206]⟩,⟨[fr58,fr1,fr24,fr25,fr3,fr5,fr6,fr7,fr8,fr9,fr122,fr155,fr156,fr106,fr84,fr163,fr164,fr165],[4,44408,12516,1996,400016,258488,16,1032132,574136,16,142652,41375,2440,10776,1032144,400000,232216,116108]⟩,⟨[fr58,fr1,fr24,fr25,fr2,fr3,fr5,fr43,fr6,fr7,fr8,fr153,fr154,fr122,fr155,fr156,fr106,fr84,fr166],[4,44408,12516,1996,365576,32,391816,133328,16,1032132,574136,16,16,142684,8039,2440,10776,498832,249468]⟩,⟨[fr58,fr1,fr5,fr43,fr6,fr7,fr8,fr9,fr186,fr154,fr122,fr187,fr13,fr48,fr188,fr49,fr84,fr189,fr190],[4,44408,391832,133328,16,1032132,574136,16,8,(-8),142636,8043,12516,1996,2440,10776,498800,365544,116116]⟩,⟨[fr58,fr1,fr2,fr3,fr5,fr43,fr6,fr7,fr8,fr153,fr154,fr122,fr187,fr13,fr48,fr188,fr49,fr84,fr157],[4,44408,365576,32,391816,133328,16,1032132,574136,16,16,142684,8039,12516,1996,2440,10776,498832,249468]⟩,⟨[fr58,fr1,fr3,fr5,fr6,fr90,fr9,fr63,fr154,fr122,fr187,fr13,fr48,fr188,fr49,fr91,fr92,fr93,fr157],[4,44408,1432232,258488,16,574136,16,1032216,400000,942652,(-58625),12516,1996,2440,10776,(-72),400000,116140,916108]⟩,⟨[fr58,fr1,fr24,fr5,fr6,fr7,fr8,fr9,fr122,fr14,fr198,fr199,fr18,fr200,fr84,fr201,fr202,fr203],[4,44408,12516,258488,16,1032132,574136,16,142652,1996,2440,(-58625),10776,632216,1032144,116108,400000,400016]⟩,⟨[fr58,fr1,fr24,fr26,fr5,fr43,fr6,fr7,fr8,fr153,fr63,fr154,fr122,fr199,fr14,fr198,fr18,fr205,fr206],[2,22204,6258,390382,287310,158066,8,516066,287068,8,274190,8,71342,(-18831),998,1220,5388,216136,274206]⟩,⟨[fr58,fr1,fr24,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr122,fr199,fr14,fr198,fr18,fr84,fr205,fr207],[4,44408,12516,232216,400016,258488,16,1032132,574136,16,142652,41375,1996,2440,10776,1032144,116108,400000]⟩,⟨[fr58,fr1,fr24,fr3,fr5,fr6,fr90,fr9,fr63,fr154,fr122,fr199,fr14,fr198,fr18,fr91,fr92,fr93,fr189],[4,44408,12516,516124,258488,16,574136,16,116108,400000,942652,(-58625),1996,2440,10776,916036,400000,116140,916108]⟩,⟨[fr58,fr1,fr25,fr2,fr5,fr6,fr67,fr9,fr63,fr209,fr154,fr210,fr122,fr211,fr13,fr28,fr84,fr29,fr212],[12,133224,5988,632264,775464,48,116140,48,116092,400032,1083956,116044,995740,(-175875),37548,7320,2400024,32328,1722408]⟩,⟨[fr58,fr1,fr25,fr66,fr5,fr6,fr90,fr8,fr9,fr154,fr122,fr211,fr13,fr28,fr84,fr29,fr218,fr201,fr200],[4,44408,1996,16,258488,16,516066,58070,16,199992,542636,(-58625),12516,2440,832136,10776,200008,516124,832208]⟩,⟨[fr58,fr1,fr25,fr2,fr3,fr5,fr6,fr90,fr8,fr153,fr154,fr122,fr211,fr13,fr28,fr84,fr29,fr219,fr205],[4,44408,1996,232248,400016,258488,16,516066,58070,16,200008,542668,(-58625),12516,2440,1032144,10776,199992,316132]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr58,fr1,fr25,fr3,fr66,fr5,fr6,fr90,fr8,fr9,fr62,fr154,fr211,fr13,fr28,fr84,fr29,fr228,fr229],[16,177632,7984,2064496,116108,1033952,64,2064264,232280,64,126040,(-348324),310635,50064,9760,4360792,43104,232216,2180540]⟩,⟨[fr58,fr1,fr25,fr5,fr6,fr90,fr8,fr153,fr154,fr252,fr122,fr211,fr13,fr28,fr84,fr29,fr253,fr189,fr190],[20,222040,9980,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160640,53880,80,2361432,1380748]⟩,⟨[fr58,fr1,fr25,fr2,fr3,fr5,fr6,fr90,fr8,fr153,fr154,fr252,fr122,fr211,fr13,fr28,fr84,fr29,fr157],[20,222040,9980,2361192,160,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160720,53880,980684]⟩,⟨[fr58,fr1,fr25,fr5,fr6,fr90,fr8,fr153,fr154,fr252,fr122,fr211,fr13,fr28,fr84,fr29,fr253,fr262,fr205],[20,222040,9980,1292440,80,2580330,290350,80,80,399984,2313356,(-293125),62580,12200,5160640,53880,80,2361432,980684]⟩,⟨[fr58,fr1,fr25,fr2,fr3,fr5,fr6,fr90,fr8,fr153,fr62,fr154,fr211,fr13,fr28,fr84,fr29,fr263,fr229],[4,44408,1996,232248,400016,258488,16,516066,58070,16,89596,(-116124),99441,12516,2440,1032144,10776,116140,632264]⟩,⟨[fr58,fr1,fr25,fr3,fr5,fr6,fr90,fr9,fr63,fr154,fr122,fr211,fr13,fr28,fr91,fr92,fr93,fr29,fr205],[4,44408,1996,1432232,258488,16,574136,16,1032216,400000,942652,(-58625),12516,2440,(-72),400000,116140,10776,916108]⟩,⟨[fr58,fr1,fr24,fr25,fr2,fr5,fr6,fr67,fr9,fr63,fr209,fr154,fr210,fr122,fr101,fr33,fr84,fr34,fr212],[12,133224,37548,5988,632264,775464,48,116140,48,116092,400032,1083956,116044,995740,175875,7320,2400024,32328,1722408]⟩,⟨[fr58,fr1,fr24,fr25,fr66,fr5,fr6,fr90,fr8,fr9,fr154,fr122,fr101,fr33,fr84,fr34,fr218,fr201,fr200],[4,44408,12516,1996,16,258488,16,516066,58070,16,199992,542636,58625,2440,832136,10776,200008,516124,832208]⟩,⟨[fr58,fr1,fr24,fr25,fr2,fr3,fr5,fr6,fr90,fr8,fr153,fr154,fr122,fr101,fr33,fr84,fr34,fr219,fr205],[4,44408,12516,1996,232248,400016,258488,16,516066,58070,16,200008,542668,58625,2440,1032144,10776,199992,316132]⟩,⟨[fr58,fr1,fr24,fr25,fr3,fr66,fr5,fr6,fr90,fr8,fr9,fr62,fr154,fr269,fr33,fr84,fr34,fr228,fr270],[16,177632,50064,7984,2064496,116108,1033952,64,2064264,232280,64,126040,(-348324),310635,9760,4360792,43104,232216,2180540]⟩,⟨[fr58,fr1,fr24,fr25,fr126,fr5,fr6,fr90,fr8,fr209,fr154,fr122,fr101,fr33,fr84,fr34,fr272,fr273,fr262],[4,44408,12516,1996,116092,258488,16,516066,58070,172036,516108,486724,58625,2440,916052,10776,16,116108,288144]⟩,⟨[fr58,fr1,fr24,fr25,fr5,fr6,fr90,fr8,fr153,fr154,fr252,fr122,fr101,fr33,fr84,fr34,fr253,fr189,fr190],[20,222040,62580,9980,1292440,80,2580330,290350,80,80,399984,2313356,293125,12200,5160640,53880,80,2361432,1380748]⟩,⟨[fr58,fr1,fr24,fr25,fr2,fr3,fr5,fr6,fr90,fr8,fr153,fr154,fr252,fr122,fr101,fr33,fr84,fr34,fr157],[20,222040,62580,9980,2361192,160,1292440,80,2580330,290350,80,80,399984,2313356,293125,12200,5160720,53880,980684]⟩,⟨[fr58,fr1,fr24,fr25,fr5,fr6,fr90,fr8,fr153,fr209,fr154,fr122,fr101,fr33,fr84,fr34,fr253,fr274,fr262],[4,44408,12516,1996,258488,16,516066,58070,16,133328,400000,409340,58625,2440,1032128,10776,16,116140,249484]⟩,⟨[fr58,fr1,fr24,fr25,fr2,fr3,fr5,fr6,fr90,fr8,fr153,fr62,fr154,fr269,fr33,fr84,fr34,fr263,fr270],[4,44408,12516,1996,232248,400016,258488,16,516066,58070,16,89596,(-116124),99441,2440,1032144,10776,116140,632264]⟩,⟨[fr58,fr1,fr24,fr25,fr3,fr5,fr6,fr90,fr9,fr63,fr154,fr122,fr101,fr33,fr91,fr92,fr93,fr34,fr205],[4,44408,12516,1996,1432232,258488,16,574136,16,1032216,400000,942652,58625,2440,(-72),400000,116140,10776,916108]⟩,⟨[fr58,fr1,fr24,fr25,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr209,fr154,fr210,fr122,fr37,fr276,fr84,fr34],[12,133224,37548,5988,632216,48,775464,48,3096396,1722408,48,283892,851676,348324,995740,7320,175875,1703136,32328]⟩,⟨[fr58,fr1,fr24,fr25,fr3,fr5,fr6,fr90,fr9,fr63,fr154,fr210,fr122,fr37,fr276,fr91,fr92,fr93,fr34],[12,133224,37548,5988,632264,775464,48,1722408,48,348324,283892,916108,995740,7320,175875,(-916324),283892,348420,32328]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr43,fr6,fr7,fr8,fr9,fr63,fr209,fr186,fr154,fr210,fr277,fr75,fr188,fr49],[18,56322,8982,244896,2009341,209105,72,4644594,2583612,72,881864,40858,318520,(-195946),413071,(-113226),(-199836),10980,48492]⟩,⟨[fr58,fr24,fr25,fr51,fr26,fr5,fr43,fr6,fr7,fr8,fr9,fr63,fr186,fr154,fr76,fr77,fr188,fr49,fr278],[60,187740,29940,503112,840,8870616,503352,240,15481980,8612040,240,4489704,2244972,(-2244972),(-2794244),222040,36600,161640,494787]⟩,⟨[fr58,fr3,fr5,fr43,fr6,fr7,fr8,fr9,fr63,fr209,fr186,fr210,fr76,fr77,fr188,fr49,fr279,fr13,fr48],[96,2089896,9475494,1180542,384,24771168,13779264,384,4180752,348540,1045620,2921514,1318960,355264,58560,258624,(-293919),300384,47904]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr6,fr7,fr8,fr60,fr153,fr63,fr154,fr210,fr252,fr76,fr77,fr188,fr49,fr280],[12,37548,5988,632264,775464,48,3599292,1722408,502896,48,632168,48,490342,141922,906924,44408,7320,32328,175875]⟩,⟨[fr58,fr24,fr25,fr3,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr61,fr63,fr209,fr154,fr210,fr79,fr188,fr49],[18,56322,8982,244896,1690821,527625,72,5600154,2583612,318520,72,86610,563344,40858,(-195946),413071,113226,10980,48492]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr58,fr1,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr62,fr63,fr102,fr13,fr48,fr103,fr104,fr105,fr106],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[fr58,fr1,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr62,fr63,fr102,fr13,fr48,fr105,fr103,fr112,fr106],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,187081,3660,187081,16164]⟩,⟨[fr58,fr1,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr62,fr63,fr102,fr13,fr48,fr103,fr112,fr105,fr106],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[fr58,fr1,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr62,fr63,fr102,fr107,fr14,fr113,fr104,fr114,fr18],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[fr58,fr1,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr62,fr63,fr102,fr114,fr107,fr14,fr113,fr112,fr18],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,187081,18774,2994,3660,187081,16164]⟩,⟨[fr58,fr1,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr62,fr63,fr102,fr107,fr14,fr113,fr112,fr114,fr18],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[fr58,fr1,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr62,fr63,fr102,fr107,fr108,fr115,fr104,fr116,fr18],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,62580,9980,12200,187081,187081,53880]⟩,⟨[fr58,fr1,fr51,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr62,fr63,fr102,fr116,fr107,fr108,fr115,fr104,fr18],[20,222040,167704,280,1878690,586250,80,7404792,2870680,748044,80,783388,748244,329858,187081,62580,9980,12200,187081,53880]⟩,⟨[fr58,fr1,fr51,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr62,fr63,fr102,fr107,fr108,fr115,fr112,fr116,fr18],[6,66612,199976,563607,175875,24,1922276,861204,374078,24,534346,374138,24125,18774,2994,3660,187081,187081,16164]⟩,⟨[fr58,fr1,fr3,fr66,fr4,fr5,fr43,fr6,fr7,fr8,fr9,fr63,fr102,fr121,fr117,fr118,fr122,fr115,fr104,fr111],[30,333060,435570,435360,63,2817909,879249,120,7740990,4306020,120,870810,265745,1145147,93870,14970,199170,18300,108840,80820]⟩]
private theorem frk14:FQ.allOk 19 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr58,fr126,fr66,fr5,fr43,fr6,fr7,fr8,fr67,fr9,fr61,fr63,fr102,fr13,fr48,fr117,fr74,fr127,fr128,fr104,fr125],[20,167704,280,1878690,586250,80,7404792,2870680,748044,80,222040,580540,329858,19859,9980,42721,1005428,53880,12200,150481,36600]⟩,⟨[fr58,fr126,fr5,fr43,fr6,fr7,fr8,fr60,fr67,fr9,fr61,fr63,fr102,fr117,fr118,fr124,fr74,fr127,fr128,fr104,fr120],[14,141264,1315083,410375,56,5136004,2009476,59482,488020,56,155428,406378,218965,43806,2767,4219,751542,37716,8540,122005,29839]⟩,⟨[fr58,fr126,fr5,fr43,fr6,fr7,fr8,fr60,fr67,fr9,fr61,fr63,fr102,fr121,fr123,fr124,fr74,fr127,fr128,fr112,fr125],[6,21462,563607,175875,24,2005746,861204,64572,130992,24,66612,174162,67789,91186,18774,2994,243930,16164,3660,32328,32748]⟩,⟨[fr58,fr3,fr5,fr43,fr6,fr7,fr8,fr60,fr9,fr61,fr63,fr102,fr121,fr117,fr118,fr74,fr127,fr128,fr112,fr120],[6,44034,563607,175875,24,1634232,861204,86034,24,66612,174162,24125,244010,18774,2994,112938,16164,3660,54096,10980]⟩]
private theorem frk16:FQ.allOk 20 frc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_high_01:MixRules62 .psi 16 ⟨100004,164626,-258036,58625,70402,-129016,-41375,4,11102,158043,0,143526,-35663,4,3129,499,610⟩ 2694:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.cz un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 un ut yn ezr erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.b0 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x0 z0x1 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 un ut yn ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.hv.1 ez kwz d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x1 d0x0 d0x1 d1x0

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x2 d0x0 d0x1 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz un ut yn cm hg ef gr z0x0 z0x2 d0x1 d0x2 d2x0
     ·rcases step53 r (17) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 hg d0x0 d1x0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 12 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn cm ie z0x2 d0x0 d0x1 d0x2 d1x0 d2x0 d2x1 d2x5 d3x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 z0x2 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 14 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv av yn cm ie her hw z0x2 d0x0 d0x1 d1x0
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 15 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 16 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv yn cm ie gr her hw z0x0 z0x1 d0x1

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
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 0 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 1 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL hX wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 3 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 4 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 6 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 6 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 7 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.so h.cz un ut av yn hg ie hs wax0 wax1 wax2 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut yn ie hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut yn ie hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut yn ie hs rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz un ut yn ie hs rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk16 0 ζ h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut av yn cm ie hs hL hX lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk16 1 ζ h.q.hv.2 h.b0 h.so h.cz un ut uv av yn cm ie hs lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk16 2 ζ h.q.hv.2 h.b0 h.so h.cz un ut uv av yn cm ie hs rv lmu xmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk16 3 ζ h.q.hi h.b0 h.so h.cz un ut uv yn cm ie hs rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 18 ζ h.q.hc h.q.hX h.q.hv.2 h.b0 h.so h.cz un ut yn ie hw g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d3x0
      ·rcases step53 r (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 1 h.q.ha hg high.eq wax0 d3x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut yn g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 d0x1 d2x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hi ie hw high.eq g0x0 d2x0 d2x1 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (12) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 22 ζ h.q.hc h.b0 h.so h.cz un ut yn la high.eq g0x0 wax0 wax1 wax2 wax3 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 wax2 wax3 d0x3 d2x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (6) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 24 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 wax3 d0x3 d2x0 d2x1 d2x5 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 w (21) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 25 ζ h.q.hc h.q.hL h.b0 h.cz un ut yn g0x0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d4x0
      ·rcases step53 k (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 26 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax1 wax2 d0x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut yn g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0
     ·rcases step53 r (12) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 29 ζ h.q.hc h.q.hX h.q.he.1 h.b0 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 30 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x1 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x1 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x0 d1x2 d2x1 d6x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x4 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d0x0 d0x1 d2x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 y7 d0x0 d1x1 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.b0 h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 y7 d0x0 d1x1 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 y7 d0x0 d1x1 d2x1 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut yn hg high.eq eq7 y7 d0x0 d1x1 d2x2 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x0 d1x1 d3x0 d5x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 11 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 13 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 y7 d0x0 d1x1 d2x2 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x0 d1x1 d2x1 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x0 d1x1 d3x0 d5x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 11 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x1 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 13 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 y7 d0x0 d1x1 d2x2 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x0 d1x1 d2x1 d6x0
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x4 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d0x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x5 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d0x0 d0x1 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 ie high.w2 d0x0 d0x1 d2x1
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz un ut yn lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 yn ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x5 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 18 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut yn ie lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 20 ζ h.q.hi h.b0 h.so h.cz un ut yn ie lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 21 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz un ut uv ay ie high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 22 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut av yn cm ie lm high.eq high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
