import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 (.sub (.v 0) (.v 1))) (.mul 1819232 (.v 1))) (.mul (-29684566) (.v 2))) (.mul 7372929 (.v 3))) (.mul 7469954 (.sub (.v 4) (.v 5)))) (.mul (-3691073) (.v 6))) (.mul (-4841122) (.sub (.v 7) (.v 5)))) (.mul 652177 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 876866 (.v 10))) (.mul 131375 (.v 11))) (.mul 250773 (.v 12))) (.mul 376351 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr18:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr19:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr20:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr21:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr22:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr24:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr25:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr26:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr28:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr29:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr30:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr31:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr32:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fr34:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr35:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr36:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr37:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr38:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr39:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr40:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr41:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr42:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr45:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr46:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr47:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr49:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr50:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr52:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.v 6))
private noncomputable def fr53:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def fr54:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fr55:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr56:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr57:FQ.R:=.le (.v 14) (.mul 16 (.k 8))
private noncomputable def fr58:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr59:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 14)
private noncomputable def fr60:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 (.sub (.v 0) (.v 1))) (.mul 1819232 (.v 1))) (.mul (-29684566) (.v 2))) (.mul 7372929 (.v 3))) (.mul 7469954 (.sub (.v 4) (.v 5)))) (.mul (-3691073) (.v 6))) (.mul (-4841122) (.sub (.v 7) (.v 5)))) (.mul 652177 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3535871) (.v 15))) (.mul 876866 (.v 10))) (.mul 131375 (.v 11))) (.mul 250773 (.v 12))) (.mul 376351 (.v 13))) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr63:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr64:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr66:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr67:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr70:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr71:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr72:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr73:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr74:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr75:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def fr76:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr77:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr78:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr81:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fr82:FQ.R:=.le (.v 3) (.v 4)
private noncomputable def fr83:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 3))
private noncomputable def fr84:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 5)) (.add (.v 2) (.v 1))
private noncomputable def fr85:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr86:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr87:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def fr88:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr89:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr90:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr91:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 1)
private noncomputable def fr92:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 96))
private noncomputable def fr93:FQ.R:=.le (.mul 2 (.add (.k 96) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr94:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr96:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 3)
private noncomputable def fr97:FQ.R:=.le (.v 1) (.k 145)
private noncomputable def fr98:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 4)
private noncomputable def fr99:FQ.R:=.le (.add (.k 145) (.k 1)) (.v 1)
private noncomputable def fr100:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 108))
private noncomputable def fr101:FQ.R:=.le (.v 14) (.mul 16 (.k 9))
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.add (.k 108) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr103:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 3)
private noncomputable def fr104:FQ.R:=.le (.v 1) (.k 161)
private noncomputable def fr105:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 4)
private noncomputable def fr106:FQ.R:=.le (.add (.k 161) (.k 1)) (.v 1)
private noncomputable def fr107:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 120))
private noncomputable def fr108:FQ.R:=.le (.v 14) (.mul 16 (.k 10))
private noncomputable def fr109:FQ.R:=.le (.mul 2 (.add (.k 120) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr110:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 3)
private noncomputable def fr112:FQ.R:=.le (.v 1) (.k 177)
private noncomputable def fr113:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 4)
private noncomputable def fr114:FQ.R:=.le (.add (.k 177) (.k 1)) (.v 1)
private noncomputable def fr115:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 132))
private noncomputable def fr116:FQ.R:=.le (.v 14) (.mul 16 (.k 11))
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.add (.k 132) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr118:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 14)
private noncomputable def fr119:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 3)
private noncomputable def fr120:FQ.R:=.le (.v 1) (.k 193)
private noncomputable def fr121:FQ.R:=.le (.add (.k 193) (.k 1)) (.v 4)
private noncomputable def fr122:FQ.R:=.le (.v 14) (.mul 16 (.k 12))
private noncomputable def fr123:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 14)
private noncomputable def fr124:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 3)
private noncomputable def fr125:FQ.R:=.le (.v 1) (.k 209)
private noncomputable def fr126:FQ.R:=.le (.add (.k 209) (.k 1)) (.v 4)
private noncomputable def fr127:FQ.R:=.le (.v 14) (.mul 16 (.k 13))
private noncomputable def fr128:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 14)
private noncomputable def fr129:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 3)
private noncomputable def fr130:FQ.R:=.le (.v 1) (.k 225)
private noncomputable def fr131:FQ.R:=.le (.add (.k 225) (.k 1)) (.v 4)
private noncomputable def fr132:FQ.R:=.le (.v 14) (.mul 16 (.k 14))
private noncomputable def fr133:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 14)
private noncomputable def fr134:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 3)
private noncomputable def fr135:FQ.R:=.le (.v 1) (.k 241)
private noncomputable def fr136:FQ.R:=.le (.add (.k 241) (.k 1)) (.v 4)
private noncomputable def fr137:FQ.R:=.le (.v 14) (.mul 16 (.k 15))
private noncomputable def fr138:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 14)
private noncomputable def fr139:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 3)
private noncomputable def fr140:FQ.R:=.le (.v 1) (.k 257)
private noncomputable def fr141:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fr142:FQ.R:=.le (.v 14) (.mul 16 (.k 16))
private noncomputable def fr143:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 14)
private noncomputable def fr144:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 3)
private noncomputable def fr145:FQ.R:=.le (.v 1) (.k 273)
private noncomputable def fr146:FQ.R:=.le (.add (.k 273) (.k 1)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.v 14) (.mul 16 (.k 17))
private noncomputable def fr148:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 3)
private noncomputable def fr149:FQ.R:=.le (.v 1) (.k 289)
private noncomputable def fr150:FQ.R:=.le (.add (.k 289) (.k 1)) (.v 4)
private noncomputable def fr151:FQ.R:=.le (.v 14) (.mul 16 (.k 18))
private noncomputable def fr152:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 3)
private noncomputable def fr153:FQ.R:=.le (.v 1) (.k 305)
private noncomputable def fr154:FQ.R:=.le (.add (.k 305) (.k 1)) (.v 4)
private noncomputable def fr155:FQ.R:=.le (.v 14) (.mul 16 (.k 19))
private noncomputable def fr156:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 3)
private noncomputable def fr157:FQ.R:=.le (.v 1) (.k 321)
private noncomputable def fr158:FQ.R:=.le (.add (.k 321) (.k 1)) (.v 4)
private noncomputable def fr159:FQ.R:=.le (.v 14) (.mul 16 (.k 20))
private noncomputable def fr160:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 3)
private noncomputable def fr161:FQ.R:=.le (.v 1) (.k 337)
private noncomputable def fr162:FQ.R:=.le (.add (.k 337) (.k 1)) (.v 4)
private noncomputable def fr163:FQ.R:=.le (.v 14) (.mul 16 (.k 21))
private noncomputable def fr164:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 3)
private noncomputable def fr165:FQ.R:=.le (.v 1) (.k 353)
private noncomputable def fr166:FQ.R:=.le (.add (.k 353) (.k 1)) (.v 4)
private noncomputable def fr167:FQ.R:=.le (.v 14) (.mul 16 (.k 22))
private noncomputable def fr168:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 3)
private noncomputable def fr169:FQ.R:=.le (.v 1) (.k 369)
private noncomputable def fr170:FQ.R:=.le (.add (.k 369) (.k 1)) (.v 4)
private noncomputable def fr171:FQ.R:=.le (.v 14) (.mul 16 (.k 23))
private noncomputable def fr172:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 3)
private noncomputable def fr173:FQ.R:=.le (.v 1) (.k 385)
private noncomputable def fr174:FQ.R:=.le (.add (.k 385) (.k 1)) (.v 4)
private noncomputable def fr175:FQ.R:=.le (.v 14) (.mul 16 (.k 24))
private noncomputable def fr176:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 14)
private noncomputable def fr177:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr178:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr179:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr180:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr181:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr182:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr183:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr184:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr185:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr186:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr187:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr188:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr190:FQ.R:=.le (.mul 1 (.v 14)) (.v 13)
private noncomputable def fr191:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr192:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr193:FQ.R:=.le (.v 17) (.mul 3 (.v 14))
private noncomputable def fr194:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def fr195:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr196:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr197:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr198:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr199:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr200:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr202:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr203:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr205:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr206:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr207:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr208:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr210:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr211:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def fr212:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr213:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr214:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr215:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fr216:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr217:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr218:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def fr219:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def fr220:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr221:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr222:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def fr223:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr225:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 13))
private noncomputable def fr226:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 12))
private noncomputable def fr227:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr228:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def fr229:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 4 (.v 4))
private noncomputable def fr230:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr231:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr232:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr233:FQ.R:=.le (.v 4) (.mul 16 (.k 8))
private noncomputable def fr234:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 0))
private noncomputable def fr235:FQ.R:=.eq (.v 4) (.v 3)
private noncomputable def fr236:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 25)))
private noncomputable def fr237:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr238:FQ.R:=.le (.v 3) (.mul 16 (.k 8))
private noncomputable def fr239:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 28)))
private noncomputable def fr240:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 22))
private noncomputable def fr241:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr242:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 16))
private noncomputable def fr243:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr244:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def fr245:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr246:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr247:FQ.R:=.le (.v 4) (.mul 16 (.k 10))
private noncomputable def fr248:FQ.R:=.le (.mul 2 (.add (.neg (.k 28)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def fr249:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def fr250:FQ.R:=.le (.sub (.sub (.v 4) (.v 15)) (.v 6)) (.mul 2 (.neg (.k 14)))
private noncomputable def fr251:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1)))
private noncomputable def fr252:FQ.R:=.le (.mul 2 (.add (.neg (.k 14)) (.k 1))) (.sub (.sub (.v 0) (.v 4)) (.v 1))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr254:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr255:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr256:FQ.R:=.le (.sub (.sub (.v 4) (.v 15)) (.v 6)) (.mul 2 (.neg (.k 20)))
private noncomputable def fr257:FQ.R:=.le (.mul 2 (.add (.neg (.k 20)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr258:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr259:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr260:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr261:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr262:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr264:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr265:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr266:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr267:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr268:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr269:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr270:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr271:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr272:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr273:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr274:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr275:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr276:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr277:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr278:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr279:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 64))
private noncomputable def fr280:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr281:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.v 6)) (.mul 2 (.neg (.k 1)))
private noncomputable def fr282:FQ.R:=.eq (.v 4) (.mul 3 (.v 3))
private noncomputable def fr283:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr284:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr285:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 72))
private noncomputable def fr286:FQ.R:=.le (.mul 4 (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr287:FQ.R:=.le (.v 3) (.mul 16 (.k 9))
private noncomputable def fr288:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 80))
private noncomputable def fr289:FQ.R:=.le (.mul 4 (.add (.k 80) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr290:FQ.R:=.le (.v 3) (.mul 16 (.k 10))
private noncomputable def fr291:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 88))
private noncomputable def fr292:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr293:FQ.R:=.le (.v 3) (.mul 16 (.k 11))
private noncomputable def fr294:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 96))
private noncomputable def fr295:FQ.R:=.le (.mul 4 (.add (.k 96) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr296:FQ.R:=.le (.v 3) (.mul 16 (.k 12))
private noncomputable def fr297:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 104))
private noncomputable def fr298:FQ.R:=.le (.mul 4 (.add (.k 104) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr299:FQ.R:=.le (.v 3) (.mul 16 (.k 13))
private noncomputable def fr300:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 112))
private noncomputable def fr301:FQ.R:=.le (.mul 4 (.add (.k 112) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr302:FQ.R:=.le (.v 3) (.mul 16 (.k 14))
private noncomputable def fr303:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 120))
private noncomputable def fr304:FQ.R:=.le (.mul 4 (.add (.k 120) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr305:FQ.R:=.le (.v 3) (.mul 16 (.k 15))
private noncomputable def fr306:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 128))
private noncomputable def fr307:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr308:FQ.R:=.le (.v 3) (.mul 16 (.k 16))
private noncomputable def fr309:FQ.R:=.eq (.v 3) (.mul 3 (.v 2))
private noncomputable def fr310:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr311:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 137)))
private noncomputable def fr312:FQ.R:=.le (.v 2) (.mul 16 (.k 17))
private noncomputable def fr313:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 145)))
private noncomputable def fr314:FQ.R:=.le (.v 2) (.mul 16 (.k 18))
private noncomputable def fr315:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 153)))
private noncomputable def fr316:FQ.R:=.le (.v 2) (.mul 16 (.k 19))
private noncomputable def fr317:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 161)))
private noncomputable def fr318:FQ.R:=.le (.v 2) (.mul 16 (.k 20))
private noncomputable def fr319:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 169)))
private noncomputable def fr320:FQ.R:=.le (.v 2) (.mul 16 (.k 21))
private noncomputable def fr321:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.v 6))
private noncomputable def fr322:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 14)
private noncomputable def fr323:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 14)
private noncomputable def fr324:FQ.R:=.le (.mul 2 (.add (.neg (.k 169)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr325:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 14)
private noncomputable def fr326:FQ.R:=.le (.mul 2 (.add (.neg (.k 161)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr327:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 14)
private noncomputable def fr328:FQ.R:=.le (.mul 2 (.add (.neg (.k 153)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr329:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 14)
private noncomputable def fr330:FQ.R:=.le (.mul 2 (.add (.neg (.k 145)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr331:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 14)
private noncomputable def fr332:FQ.R:=.le (.mul 2 (.add (.neg (.k 137)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr333:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr334:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr206,fr207,fr208],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr206,fr309,fr310,fr311,fr312],[2,1,1,3,3]⟩,⟨[fr206,fr309,fr310,fr313,fr314],[2,1,1,3,3]⟩,⟨[fr206,fr309,fr310,fr315,fr316],[2,1,1,3,3]⟩,⟨[fr206,fr309,fr310,fr317,fr318],[2,1,1,3,3]⟩,⟨[fr206,fr309,fr310,fr319,fr320],[2,1,1,3,3]⟩,⟨[fr266,fr4,fr333,fr22,fr204],[3,2,1,1,2]⟩]
private theorem frk1:FQ.allOk 4 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr88,fr89,fr90,fr91,fr92],[4,2,(-1),4,4]⟩,⟨[fr88,fr90,fr98,fr99,fr100],[4,(-1),2,4,4]⟩,⟨[fr88,fr90,fr105,fr106,fr107],[4,(-1),2,4,4]⟩,⟨[fr88,fr90,fr113,fr114,fr115],[4,(-1),2,4,4]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr81,fr82,fr83,fr84,fr85,fr86,fr87],[10,12,1,6,(-6),2,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr96,fr97],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr103,fr104],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr111,fr112],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr119,fr120],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr124,fr125],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr129,fr130],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr134,fr135],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr139,fr140],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr144,fr145],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr148,fr149],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr152,fr153],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr156,fr157],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr160,fr161],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr164,fr165],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr168,fr169],[12,1,6,(-6),2,10,10]⟩,⟨[fr82,fr83,fr84,fr85,fr86,fr172,fr173],[12,1,6,(-6),2,10,10]⟩,⟨[fr234,fr235,fr236,fr237,fr238],[1,2,2,3,2]⟩,⟨[fr88,fr229,fr245,fr246,fr247],[16,1,4,4,4]⟩,⟨[fr81,fr82,fr234,fr251,fr252],[1,1,1,1,3]⟩,⟨[fr266,fr23,fr267,fr268,fr269,fr85],[2,1,1,1,(-3),1]⟩,⟨[fr206,fr234,fr282,fr283,fr284,fr238],[4,3,2,3,2,6]⟩,⟨[fr206,fr234,fr282,fr284,fr286,fr287],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr289,fr290],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr292,fr293],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr295,fr296],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr298,fr299],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr301,fr302],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr304,fr305],[4,3,2,2,3,6]⟩,⟨[fr206,fr234,fr282,fr284,fr307,fr308],[4,3,2,2,3,6]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr48,fr49,fr50,fr51,fr52,fr53],[4,2,4,4,1,4]⟩,⟨[fr88,fr227,fr228,fr229,fr230,fr231,fr232,fr233],[10,2,(-1),1,(-6),2,5,2]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr16,fr2,fr1,fr48,fr214,fr49,fr215,fr216,fr217,fr218],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[fr16,fr2,fr1,fr48,fr214,fr49,fr215,fr216,fr217,fr219],[14,6,1,2,2,1,2,5,(-1),1]⟩]
private theorem frk5:FQ.allOk 9 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[3,1956531,18970406,9027328,83242898,12214051,2630598,459675,13340592,10613544,2309315,394125,752319,1129053,15000000000]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr5,fr6,fr17,fr8,fr9,fr10,fr11,fr12,fr13,fr18],[1,652177,30756742,228305730,61818734,31818983,876866,5000000000,66266798,34447815,(-26977861),131375,250773,376351,83242898]⟩,⟨[fr0,fr1,fr3,fr4,fr6,fr17,fr7,fr19,fr20,fr10,fr11,fr12,fr13,fr21,fr22],[1,652177,756991,31818983,876866,4998685584,1871841,1314416,1819232,3021890,131375,250773,376351,10394819,26046102]⟩]
private theorem frk6:FQ.allOk 14 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr23,fr4,fr6,fr17,fr10,fr11,fr12,fr13,fr24,fr25,fr26,fr27,fr28,fr29],[1,652177,1819232,31818983,876866,5000000000,(-19586980),131375,250773,376351,12214051,29684566,12214051,2628832,3691073,27056934]⟩,⟨[fr0,fr1,fr15,fr2,fr4,fr5,fr6,fr17,fr19,fr20,fr10,fr11,fr12,fr13,fr30,fr31],[1,652177,3384623,8682034,30106198,1712785,876866,4998685584,1314416,7075696,4735875,131375,250773,376351,8683234,4341617]⟩,⟨[fr0,fr1,fr15,fr16,fr2,fr4,fr5,fr8,fr19,fr32,fr9,fr10,fr11,fr12,fr33,fr34],[3,1956531,9027328,18974006,18970406,83242898,12214051,30032314598,15000000000,2630598,20100547,2309315,394125,752319,2630598,1129053]⟩,⟨[fr0,fr1,fr35,fr36,fr15,fr16,fr2,fr3,fr4,fr6,fr8,fr19,fr32,fr20,fr37,fr38],[4,2608708,525500,1003092,34091912,20553420,41579276,10515328,127275932,3507464,39989484672,20000000000,325033,48856204,(-7372929),1505404]⟩,⟨[fr0,fr1,fr35,fr36,fr15,fr16,fr2,fr4,fr8,fr19,fr32,fr9,fr20,fr37,fr33,fr34],[4,2608708,525500,1003092,44607240,41584076,41579276,127275932,40010515328,20000000000,8348709,10515328,48856204,(-7372929),3507464,1505404]⟩,⟨[fr0,fr1,fr35,fr36,fr15,fr2,fr4,fr6,fr8,fr19,fr32,fr9,fr20,fr39,fr40,fr41],[4,2608708,525500,1003092,23815202,41579276,127275932,3507464,40010515328,20000000000,3181750,10515328,28064166,20792038,7372929,1505404]⟩,⟨[fr0,fr1,fr35,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr42,fr43,fr44,fr45,fr46,fr47],[2,1304354,262750,18665156,55870779,7767187,1753732,19994742336,10000000000,1465277,7382146,1126541,13024851,3734977,501546,752702]⟩,⟨[fr0,fr1,fr35,fr36,fr2,fr4,fr5,fr8,fr19,fr32,fr42,fr43,fr44,fr45,fr33,fr34],[2,1304354,262750,501546,18665156,55870779,7767187,19994742336,10000000000,4222867,7382146,1126541,13024851,3734977,1753732,752702]⟩,⟨[fr0,fr1,fr35,fr36,fr15,fr2,fr4,fr5,fr6,fr8,fr19,fr43,fr54,fr55,fr56,fr57],[4,2608708,525500,1003092,2602176,34728136,120424792,6851140,3507464,39989484672,20000000000,28302784,1622933,1505404,17366468,8318242]⟩,⟨[fr0,fr1,fr35,fr36,fr2,fr58,fr4,fr6,fr8,fr19,fr42,fr43,fr44,fr54,fr55,fr59],[2,1304354,262750,501546,18665156,7767187,63637966,1753732,19994742336,10000000000,7382146,16660915,5257664,2982275,752702,182496]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr60,fr1,fr35,fr36,fr61,fr2,fr58,fr4,fr5,fr6,fr8,fr19,fr62,fr32,fr63,fr55,fr64],[1,652177,131375,250773,3691023,13023651,2206897,28483265,3335718,876866,10000689211,5000000000,3318043,5502202,8393229,376351,5964550]⟩,⟨[fr60,fr1,fr35,fr36,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr62,fr32,fr63,fr68,fr41,fr64],[12,7826124,1576500,3009276,44292276,156283812,332971592,48856204,10522392,119972960180,60000000000,4506164,81372285,118373924,2309315,4516212,80402188]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr62,fr32,fr63,fr69,fr11,fr41,fr64],[12,7826124,3009276,44292276,156283812,332971592,48856204,10522392,119972960180,60000000000,4506164,80639470,118373924,2309315,1576500,4516212,80402188]⟩,⟨[fr60,fr1,fr36,fr4,fr6,fr8,fr19,fr32,fr70,fr71,fr72,fr73,fr69,fr11,fr41,fr22,fr74],[4,2608708,1003092,124247768,3507464,39989484672,20000000000,79094,1807564,3028164,13543492,36743548,(-5858847),525500,1505404,104818044,14143484]⟩,⟨[fr60,fr1,fr36,fr2,fr4,fr5,fr6,fr17,fr70,fr69,fr11,fr41,fr25,fr27,fr57,fr74,fr93],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr60,fr1,fr36,fr2,fr4,fr5,fr6,fr17,fr70,fr69,fr11,fr41,fr25,fr27,fr101,fr74,fr102],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr60,fr1,fr36,fr2,fr4,fr5,fr6,fr17,fr70,fr69,fr11,fr41,fr25,fr27,fr108,fr74,fr109],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr60,fr1,fr36,fr2,fr4,fr5,fr6,fr17,fr70,fr69,fr11,fr41,fr25,fr27,fr116,fr74,fr117],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr25,fr27,fr121,fr122,fr74],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr25,fr27,fr126,fr127,fr74],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr25,fr27,fr131,fr132,fr74],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr25,fr27,fr136,fr137,fr74],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr25,fr27,fr141,fr142,fr74],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr60,fr35,fr36,fr61,fr23,fr4,fr6,fr8,fr19,fr62,fr77,fr32,fr71,fr177,fr73,fr178,fr41],[4,525500,1003092,13744644,4218584,126256484,3507464,40104145144,20000000000,114660472,2608708,6416799,1019448,11534776,44778412,6863205,1505404]⟩,⟨[fr60,fr1,fr3,fr4,fr6,fr8,fr19,fr197,fr32,fr70,fr183,fr74,fr198,fr199,fr194,fr22,fr200],[3,1956531,12727618,95456949,2630598,30014232291,15000000000,22118787,162,31184457,4841122,10607613,394125,752319,1129053,38504753,42257526]⟩,⟨[fr60,fr1,fr23,fr5,fr6,fr7,fr8,fr19,fr32,fr183,fr74,fr198,fr199,fr194,fr22,fr201,fr202],[6,3913062,128544984,22118787,5261196,40201094,59984227008,30000000000,324,2309315,21215226,788250,1504638,2258106,80394988,18054956,168795111]⟩,⟨[fr60,fr1,fr4,fr6,fr7,fr8,fr19,fr32,fr179,fr74,fr198,fr199,fr194,fr22,fr203,fr201,fr204],[1,652177,33638215,876866,14842883,9997371168,5000000000,54,(-7372929),3535871,131375,250773,376351,29684566,12214051,11151860,1819232]⟩,⟨[fr60,fr1,fr61,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr179,fr74,fr198,fr199,fr194,fr205],[2,1304354,7382046,26049702,26047302,48795083,14842883,1753732,19994742336,10000000000,108,14939908,7071742,262750,501546,752702,20100547]⟩,⟨[fr60,fr1,fr2,fr4,fr5,fr6,fr17,fr32,fr70,fr179,fr74,fr198,fr199,fr194,fr25,fr27,fr209],[3,1956531,9942928,83242898,12214051,2630598,15000000000,162,9027478,2309315,10607613,394125,752319,1129053,21227088,7886496,20100547]⟩,⟨[fr60,fr1,fr35,fr2,fr4,fr5,fr6,fr8,fr19,fr62,fr32,fr63,fr70,fr255,fr12,fr34,fr257],[12,7826124,1576500,39771712,332971592,48856204,10522392,120053362368,60000000000,84908352,24848661,37971736,36109912,2309315,3009276,4516212,80402188]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr6,fr8,fr19,fr62,fr32,fr258,fr259,fr74,fr260,fr11,fr34],[4,2608708,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,2527322,16905474,6390146,39704068,(-7372929),525500,1505404]⟩,⟨[fr60,fr1,fr35,fr36,fr61,fr2,fr4,fr6,fr8,fr19,fr62,fr32,fr258,fr259,fr74,fr41,fr272],[4,2608708,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,7715256,16905474,6390146,39704068,1505404,7372929]⟩,⟨[fr60,fr35,fr36,fr61,fr2,fr4,fr6,fr8,fr19,fr62,fr32,fr258,fr259,fr75,fr76,fr47,fr275],[4,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,1369007,16905474,6390146,37095360,(-2608708),1505404,7372929]⟩,⟨[fr60,fr35,fr36,fr61,fr2,fr4,fr6,fr8,fr19,fr62,fr77,fr32,fr258,fr259,fr78,fr47,fr334],[4,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,2608708,5902513,16905474,6390146,37095360,1505404,7372929]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr60,fr1,fr35,fr36,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr66,fr55,fr67],[20,13043540,2627500,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,32266416,90086956,9722203,7527020,80402188]⟩,⟨[fr60,fr1,fr35,fr36,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr68,fr41,fr67],[20,13043540,2627500,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,15017193,90086956,17249223,7527020,80402188]⟩,⟨[fr60,fr36,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr69,fr11,fr41,fr67,fr75,fr76],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,116569506,17249223,2627500,7527020,80402188,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr77,fr32,fr69,fr11,fr41,fr67,fr78],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,13043540,206656462,17249223,2627500,7527020,80402188,(-103130496)]⟩,⟨[fr60,fr36,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr69,fr11,fr41,fr67,fr79,fr80],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,322830498,17249223,2627500,7527020,80402188,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr32,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,116569506,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr32,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,619969386,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr32,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,322830498,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr59,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr59,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr59,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr110,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr110,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr110,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr118,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr118,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr118,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr123,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr123,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr123,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr128,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr128,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr128,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr133,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr133,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr133,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr138,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr138,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr138,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr143,fr75,fr76],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr143,fr78,fr95],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr143,fr79,fr80],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩]
private theorem frk9:FQ.allOk 17 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr146,fr147],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr150,fr151],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr154,fr155],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr158,fr159],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr162,fr163],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr166,fr167],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr170,fr171],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr77,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr174,fr175],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr60,fr1,fr36,fr61,fr2,fr4,fr5,fr6,fr17,fr63,fr69,fr11,fr41,fr67,fr25,fr94,fr27,fr176],[20,13043540,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,90086956,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,395470]⟩,⟨[fr60,fr1,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr179,fr183,fr11,fr184,fr185,fr181,fr186],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,28549353,59186962,112466,2253082,788250,1504638,18595909,2258106,20100547]⟩,⟨[fr60,fr1,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr179,fr183,fr191,fr189,fr12,fr190,fr186],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,22820474,59186962,112466,2253082,20100547,788250,1504638,2258106,20100547]⟩,⟨[fr60,fr1,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr179,fr183,fr195,fr184,fr196,fr194,fr186],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,15515095,59186962,112466,2253082,788250,1504638,17807659,2258106,20100547]⟩,⟨[fr60,fr61,fr2,fr4,fr5,fr6,fr7,fr8,fr19,fr77,fr32,fr179,fr212,fr195,fr184,fr210,fr213,fr186],[3,4990616,25779506,83242898,12214051,2630598,6082453,29992113504,15000000000,1956531,3820836,2309315,7208994,394125,752319,4967118,1129053,3404550]⟩,⟨[fr60,fr1,fr36,fr16,fr2,fr5,fr6,fr8,fr19,fr32,fr63,fr70,fr220,fr221,fr222,fr69,fr11,fr41],[4,2608708,1003092,362057880,124247768,35415092,3507464,39989484672,20000000000,79094,77717356,31166328,45930420,149249912,(-45930420),33299827,525500,1505404]⟩,⟨[fr60,fr1,fr35,fr36,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr70,fr220,fr222,fr223,fr38],[20,13043540,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,3099807,90086956,6581728,80402188,(-80402188),17249223,7527020]⟩,⟨[fr60,fr1,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr70,fr222,fr224,fr11,fr46,fr47,fr225,fr22],[12,7826124,39771712,332971592,48856204,10522392,119968454016,60000000000,16692776,37971736,36109912,(-40201094),2309315,1576500,3009276,4516212,40201094,84908352]⟩,⟨[fr60,fr1,fr23,fr4,fr6,fr17,fr32,fr70,fr222,fr74,fr224,fr11,fr46,fr47,fr25,fr94,fr27,fr226],[4,2608708,100740572,127275932,3507464,20000000000,21849660,93463644,(-5257664),3628156,(-7372929),525500,1003092,1505404,25274620,48856204,10515328,54113868]⟩,⟨[fr60,fr1,fr23,fr4,fr6,fr17,fr70,fr222,fr74,fr224,fr11,fr46,fr47,fr225,fr25,fr94,fr27,fr59],[4,2608708,100740572,127275932,3507464,20000000000,93463644,(-5257664),3628156,(-7372929),525500,1003092,1505404,54113868,25274620,48856204,10515328,21849660]⟩,⟨[fr60,fr1,fr4,fr5,fr6,fr8,fr19,fr63,fr70,fr220,fr222,fr224,fr11,fr46,fr47,fr59,fr239,fr240],[12,7826124,276366024,20553420,10522392,119968454016,60000000000,32845172,104184408,42454176,(-37637812),3361431,1576500,3009276,4516212,7357748,19277956,24094320]⟩,⟨[fr60,fr1,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr62,fr222,fr74,fr224,fr11,fr46,fr47,fr241,fr101],[24,15652248,249388928,151763248,665943184,97712408,21044784,240106724736,120000000000,169816704,(-80402188),(-75943472),24719177,3153000,6018552,9032424,80402188,47016636]⟩,⟨[fr60,fr1,fr2,fr4,fr5,fr6,fr8,fr19,fr63,fr70,fr220,fr222,fr224,fr11,fr46,fr47,fr110,fr242],[4,2608708,32125760,92122008,6851140,3507464,39989484672,20000000000,17374376,2602376,14151392,(-15758930),3128337,525500,1003092,1505404,847128,1607538]⟩,⟨[fr60,fr1,fr16,fr2,fr4,fr6,fr8,fr19,fr63,fr70,fr220,fr222,fr224,fr11,fr46,fr47,fr243,fr244],[8,5217416,41106840,71028544,156839456,7014928,79978969344,40000000000,41599892,12130008,48856204,(-34943430),8393023,1051000,2006184,3010808,8755890,5156884]⟩,⟨[fr60,fr1,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr63,fr70,fr220,fr222,fr224,fr11,fr46,fr47,fr118],[20,13043540,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,90086956,6581728,80402188,(-80402188),17249223,2627500,5015460,7527020,1020564]⟩,⟨[fr60,fr1,fr61,fr16,fr2,fr4,fr6,fr8,fr19,fr63,fr220,fr222,fr224,fr11,fr46,fr47,fr59,fr248],[6,3913062,6373146,30830130,62368914,117629592,5261196,59984227008,30000000000,38156306,36642153,(-29685766),7261683,788250,1504638,2258106,3088724,6956387]⟩,⟨[fr60,fr1,fr61,fr16,fr2,fr65,fr6,fr8,fr19,fr63,fr220,fr222,fr224,fr11,fr46,fr47,fr249,fr250],[2,1304354,80544110,127906302,59999502,39209864,1753732,19994742336,10000000000,50899058,31818983,(-50134694),12223027,262750,501546,752702,20894153,42298588]⟩,⟨[fr60,fr1,fr35,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr63,fr70,fr220,fr222,fr255,fr12,fr34,fr59],[20,13043540,2627500,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,90086956,6581728,80402188,(-80402188),17249223,5015460,7527020,1213341]⟩,⟨[fr60,fr1,fr35,fr36,fr61,fr2,fr4,fr6,fr62,fr32,fr261,fr222,fr258,fr259,fr74,fr262,fr41,fr14],[4,2608708,525500,1003092,1983800,41579276,127275932,3507464,10515328,342327,489118,1467354,16660915,6145587,39704068,7372929,1505404,20000000000]⟩,⟨[fr60,fr1,fr35,fr36,fr61,fr2,fr4,fr6,fr17,fr19,fr32,fr222,fr258,fr74,fr262,fr41,fr263,fr264],[12,7826124,1576500,3009276,54021876,67130260,381827796,10522392,59984227008,15772992,1026981,38340876,69886860,119112204,22118787,4516212,28803784,9537092]⟩,⟨[fr60,fr1,fr35,fr36,fr2,fr4,fr6,fr17,fr19,fr32,fr70,fr261,fr222,fr74,fr262,fr41,fr270,fr271],[4,2608708,525500,1003092,24853632,127275932,3507464,19994742336,5257664,342327,75175188,23295620,59371532,39704068,7372929,1505404,10515328,18709444]⟩,⟨[fr60,fr35,fr36,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr70,fr220,fr222,fr75,fr76,fr47,fr273],[20,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,23305525,6581728,80402188,(-80402188),(-103130496),(-13043540),7527020,17249223]⟩,⟨[fr60,fr36,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr32,fr70,fr220,fr222,fr75,fr76,fr47,fr274,fr11],[20,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,8683802,6581728,80402188,(-80402188),(-103130496),(-13043540),7527020,17249223,2627500]⟩,⟨[fr60,fr35,fr36,fr16,fr2,fr4,fr5,fr6,fr8,fr19,fr77,fr32,fr70,fr220,fr222,fr78,fr47,fr276],[20,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,13043540,9897143,6581728,80402188,(-80402188),(-103130496),7527020,17249223]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr60,fr61,fr16,fr2,fr4,fr5,fr6,fr277,fr77,fr32,fr220,fr222,fr78,fr47,fr278,fr11,fr46,fr14],[60,32831456,110448008,540212496,1395825848,136053284,52611960,52576640,39130620,872640,188629924,(-241206564),(-309391488),22581060,51747669,7882500,15046380,300000000000]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr32,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr279],[8,247885236,6666628,7014928,39989484672,10515328,5217416,66669898,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,33276773]⟩,⟨[fr60,fr61,fr16,fr2,fr65,fr6,fr17,fr19,fr77,fr220,fr222,fr78,fr47,fr278,fr11,fr46,fr280,fr281],[6,31728412,383718906,179998506,117629592,5261196,29992113504,7886496,3913062,95456949,(-213042909),(-198879736),2258106,36669081,788250,1504638,43632,104951959]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr59,fr285],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr110,fr288],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr118,fr291],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr123,fr294],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr128,fr297],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr133,fr300],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr138,fr303],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr143,fr306],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr60,fr61,fr4,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr321,fr322],[4,16628992,127275932,3507464,19994742336,5257664,2608708,24428102,37095360,1505404,(-7372929),525500,1003092,20789638,3638464,115099800,11647810,58176]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr323,fr324],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr325,fr326],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr327,fr328],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr329,fr330],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr60,fr4,fr5,fr6,fr17,fr19,fr77,fr222,fr78,fr47,fr278,fr11,fr46,fr263,fr264,fr22,fr331,fr332],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr60,fr61,fr2,fr4,fr6,fr17,fr77,fr32,fr222,fr258,fr78,fr47,fr278,fr11,fr46,fr25,fr94,fr27],[4,14764092,28798984,127275932,3507464,20000000000,2608708,58176,12780292,36075912,37095360,1505404,(-7372929),525500,1003092,(-54364368),12780292,10515328]⟩,⟨[fr60,fr23,fr6,fr17,fr19,fr77,fr32,fr261,fr220,fr222,fr78,fr47,fr278,fr11,fr46,fr265,fr22,fr202],[36,612152512,31567176,179952681024,47318976,23478372,523584,83476644,94637952,155791980,81490368,13548636,(-19037385),4729500,9027828,15079256,705171824,956207484]⟩,⟨[fr60,fr16,fr2,fr4,fr5,fr6,fr17,fr19,fr77,fr32,fr70,fr222,fr78,fr47,fr278,fr11,fr46,fr270],[4,293305968,66858696,57389072,69886860,3507464,19994742336,5257664,2608708,58176,65638096,(-80402188),(-149269600),1505404,27570501,525500,1003092,80402188]⟩,⟨[fr60,fr35,fr36,fr61,fr2,fr4,fr5,fr6,fr8,fr19,fr77,fr32,fr261,fr220,fr222,fr258,fr80,fr47],[14,1839250,3510822,7633974,127978628,359793594,17548838,12276124,139963196352,70000000000,1336230,10442040,9978683,34061665,(-4125616),20290821,7794248,5268914]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr60,fr1,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr179,fr11,fr46,fr180,fr181,fr182],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,34862869,90086956,68996892,2627500,5015460,20100547,7527020,20100547]⟩,⟨[fr60,fr1,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr179,fr187,fr188,fr189,fr190,fr182],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,62667882,90086956,68996892,5015460,15085087,2627500,7527020,20100547]⟩,⟨[fr60,fr1,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr32,fr63,fr179,fr192,fr187,fr193,fr194,fr182],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,85217895,90086956,68996892,2627500,5015460,12457587,7527020,20100547]⟩,⟨[fr60,fr61,fr16,fr2,fr65,fr4,fr5,fr6,fr8,fr19,fr77,fr32,fr179,fr46,fr192,fr187,fr210,fr211,fr182],[20,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,13043540,168101445,68996892,2596453,2627500,2419007,103130496,7527020,20100547]⟩,⟨[fr60,fr1,fr35,fr61,fr16,fr2,fr6,fr8,fr19,fr253,fr254,fr220,fr222,fr74,fr255,fr12,fr34,fr256,fr57],[2,1304354,262750,80544110,127906302,59999502,1753732,19994742336,10000000000,39209864,39209864,31818983,(-71028847),(-30004905),12223027,501546,752702,104981047,31372980]⟩,⟨[fr60,fr1,fr35,fr36,fr61,fr4,fr6,fr17,fr19,fr253,fr254,fr32,fr261,fr222,fr74,fr262,fr41,fr265,fr22],[4,2608708,525500,1003092,66981546,127275932,3507464,19994742336,5257664,5257664,5257664,342327,18037956,48856204,39704068,7372929,1505404,23418470,142156734]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stP128range0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨33638215,1819232,-29684566,7372929,7469954,-3691073,-4841122,0,652177,50,0,5000000000,-3535871,876866,131375,250773,376351⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 0 ζ h.q.hc h.q.hv.2 h.q.hr h.bi h.so h.cz re un ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 2 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pole.1 re ut erz z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hmin ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 6 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 hmin ez kwz z0x0 d0x0
   ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.so h.cz un ut kz z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hK h.bi h.cz un ut ez kz kwz z0x0 z0x1 d1x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ζ h.q.hc h.q.hX h.bi h.cz un ut hmin ie ef her hw z0x0 z0x1 z0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 2 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 3 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 4 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (129) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 hmin hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hwke (by decide) (96) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 hmin z0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 5 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 6 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 7 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
      ·rcases step53 r (145) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 hg z0x0 d0x0 d1x1 d1x3 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases splitMultiple53 hwke (by decide) (108) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.he.2 z0x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 8 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 9 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 10 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
        ·rcases step53 r (161) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 hg z0x0 d0x0 d1x1 d1x3 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
           ·rcases splitMultiple53 hwke (by decide) (120) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 2 h.q.he.2 z0x0 d5x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 11 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 12 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 13 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
          ·rcases step53 r (177) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 hg z0x0 d0x0 d1x1 d1x3 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·rcases h.bucket hg with d10x0|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩
             ·rcases splitMultiple53 hwke (by decide) (132) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 3 h.q.he.2 z0x0 d7x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 14 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 15 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 16 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
            ·rcases step53 r (193) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 hg z0x0 d0x0 d1x1 d1x3 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·rcases h.bucket hg with d12x0|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d10x0 d11x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 17 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 18 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 19 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
              ·rcases step53 r (209) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 hg z0x0 d0x0 d1x1 d1x3 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·rcases h.bucket hg with d14x0|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d12x0 d13x0 d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 20 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 21 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 22 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                ·rcases step53 r (225) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 6 hg z0x0 d0x0 d1x1 d1x3 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·rcases h.bucket hg with d16x0|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d14x0 d15x0 d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 23 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 24 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 25 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                  ·rcases step53 r (241) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 7 hg z0x0 d0x0 d1x1 d1x3 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·rcases h.bucket hg with d18x0|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d16x0 d17x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 26 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 27 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 28 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                    ·rcases step53 r (257) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 8 hg z0x0 d0x0 d1x1 d1x3 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·rcases h.bucket hg with d20x0|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d18x0 d19x0 d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 29 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 30 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 31 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                      ·rcases step53 r (273) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 9 hg z0x0 d0x0 d1x1 d1x3 d19x0 d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (17) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d20x0 d21x0
                        ·rcases step53 r (289) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 10 hg z0x0 d0x0 d1x1 d1x3 d21x0 d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (18) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d22x0 d23x0
                          ·rcases step53 r (305) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 11 hg z0x0 d0x0 d1x1 d1x3 d23x0 d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (19) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d24x0 d25x0
                            ·rcases step53 r (321) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 12 hg z0x0 d0x0 d1x1 d1x3 d25x0 d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (20) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d26x0 d27x0
                              ·rcases step53 r (337) with d28x0|d28x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 13 hg z0x0 d0x0 d1x1 d1x3 d27x0 d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (21) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d28x0 d29x0
                                ·rcases step53 r (353) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 14 hg z0x0 d0x0 d1x1 d1x3 d29x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (22) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d30x0 d31x0
                                  ·rcases step53 r (369) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 hg z0x0 d0x0 d1x1 d1x3 d31x0 d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (23) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d32x0 d33x0
                                    ·rcases step53 r (385) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 16 hg z0x0 d0x0 d1x1 d1x3 d33x0 d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (24) with d35x0|d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d34x0 d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hg z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d35x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ζ h.q.hc h.q.hr h.bi h.cz un ut uk hmin ie hs g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ζ h.q.hc h.q.hi h.so h.cz re un ut hmin hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ζ h.q.hc h.bi h.cz re un ut hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hk g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hmin hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·rcases splitMultiple53 hgre (by decide) (-25) with d0x0|d0x0
    ·rcases splitMultiple53 hgap (by decide) (13) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 15 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie high.eq wax0 wax1 wax2 wax3 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (12) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 16 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq g0x0 wax0 wax1 wax2 wax3 d2x0 d2x1 d2x5 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d2x1 d2x5 d4x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 17 high.eq g0x0 d0x0 d1x0 d2x0
      ·rcases splitMultiple53 hgre (by decide) (-28) with d3x0|d3x0
       ·rcases splitMultiple53 hkpe (by decide) (22) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 18 ζ h.q.hc h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 19 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax1 wax2 wax3 d4x0 d5x0
         ·rcases splitMultiple53 hgap (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d5x0 d6x0
          ·rcases splitMultiple53 hkpe (by decide) (25) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 21 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 18 h.q.he.2 wax0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 22 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d2x0 d3x0
    ·rcases splitMultiple53 hrp (by decide) (-14) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 19 hmin hg high.eq d0x0 d1x0
   ·rcases splitMultiple53 hrp (by decide) (-20) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz un ut yn ya la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg ie wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv hmin lm high.eq high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d0x2
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 20 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 29 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 30 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 31 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hmin ie la high.eq g0x0 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av cm hmin la high.eq g0x0 y d0x0 d0x1 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hgap (by decide) (64) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.bi h.so h.cz h.pay.pole.1 ut cm hmin high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d3x0
      ·rcases splitMultiple53 htri (by decide) (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 ut cm la high.eq g0x0 y d0x0 d0x1 d0x2 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 21 h.q.he.2 high.eq g0x0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hgap (by decide) (72) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 22 h.q.he.2 high.eq g0x0 d4x0 d6x0 d7x0
          ·rcases splitMultiple53 hgap (by decide) (80) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 23 h.q.he.2 high.eq g0x0 d4x0 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (88) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 24 h.q.he.2 high.eq g0x0 d4x0 d10x0 d11x0
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (12) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 25 h.q.he.2 high.eq g0x0 d4x0 d12x0 d13x0
                ·rcases splitMultiple53 hgap (by decide) (104) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (13) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 26 h.q.he.2 high.eq g0x0 d4x0 d14x0 d15x0
                  ·rcases splitMultiple53 hgap (by decide) (112) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (14) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 27 h.q.he.2 high.eq g0x0 d4x0 d16x0 d17x0
                    ·rcases splitMultiple53 hgap (by decide) (120) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (15) with d19x0|d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 28 h.q.he.2 high.eq g0x0 d4x0 d18x0 d19x0
                      ·rcases splitMultiple53 hgap (by decide) (128) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d19x0 d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (16) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 29 h.q.he.2 high.eq g0x0 d4x0 d20x0 d21x0
                        ·rcases splitMultiple53 hrp (by decide) (-137) with d22x0|d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (17) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 0 h.q.he.2 g0x0 d4x0 d22x0 d23x0
                          ·rcases splitMultiple53 hrp (by decide) (-145) with d24x0|d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (18) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 1 h.q.he.2 g0x0 d4x0 d24x0 d25x0
                            ·rcases splitMultiple53 hrp (by decide) (-153) with d26x0|d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (19) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 2 h.q.he.2 g0x0 d4x0 d26x0 d27x0
                              ·rcases splitMultiple53 hrp (by decide) (-161) with d28x0|d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (20) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 3 h.q.he.2 g0x0 d4x0 d28x0 d29x0
                                ·rcases splitMultiple53 hrp (by decide) (-169) with d30x0|d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (21) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 4 h.q.he.2 g0x0 d4x0 d30x0 d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d4x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d29x0 d30x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d27x0 d28x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d25x0 d26x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d23x0 d24x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d21x0 d22x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 y d0x0 d0x1 d0x2 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ h.q.hi h.cz h.pay.pole.1 ut cm hmin lm la high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 5 h.q.he.2 h.bi d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 20 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv cm hmin high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut cm hmin lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
