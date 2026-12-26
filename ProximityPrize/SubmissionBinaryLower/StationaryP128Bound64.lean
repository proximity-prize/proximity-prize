import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 6014660 (.v 3))) (.mul 6270902 (.sub (.v 4) (.v 5)))) (.mul (-3106489) (.v 6))) (.mul (-3958896) (.sub (.v 7) (.v 5)))) (.mul 544855 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 746944 (.v 10))) (.mul 110522 (.v 11))) (.mul 237265 (.v 12))) (.mul 306188 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.v 14) (.v 10)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr19:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr21:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr22:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr23:FQ.R:=.le (.mul 2 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr24:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr25:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr29:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr30:FQ.R:=.le (.mul (-2) (.v 14)) (.v 13)
private noncomputable def fr31:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 14))
private noncomputable def fr32:FQ.R:=.le (.add (.mul (-6) (.v 14)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr33:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 31351801 (.sub (.v 0) (.v 1))) (.mul 15676026 (.v 1))) (.mul (-24569925) (.v 2))) (.mul 6014660 (.v 3))) (.mul 6270902 (.sub (.v 4) (.v 5)))) (.mul (-3106489) (.v 6))) (.mul (-3958896) (.sub (.v 7) (.v 5)))) (.mul 544855 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-2990960) (.v 15))) (.mul 746944 (.v 10))) (.mul 110522 (.v 11))) (.mul 237265 (.v 12))) (.mul 306188 (.v 13))) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr36:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr37:FQ.R:=.le (.v 14) (.v 15)
private noncomputable def fr38:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr40:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr41:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr42:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr45:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.k 128) (.v 3)
private noncomputable def fr48:FQ.R:=.le (.v 3) (.v 4)
private noncomputable def fr49:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 3))
private noncomputable def fr50:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 5)) (.add (.v 2) (.v 1))
private noncomputable def fr51:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def fr52:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr54:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr56:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr57:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 1)
private noncomputable def fr58:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 96))
private noncomputable def fr59:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr60:FQ.R:=.le (.v 14) (.mul 16 (.k 8))
private noncomputable def fr61:FQ.R:=.eq (.v 15) (.v 14)
private noncomputable def fr62:FQ.R:=.le (.mul 2 (.add (.k 96) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr63:FQ.R:=.eq (.v 15) (.mul 2 (.v 14))
private noncomputable def fr64:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr65:FQ.R:=.eq (.v 15) (.mul 3 (.v 14))
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr67:FQ.R:=.le (.mul 4 (.v 14)) (.v 15)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
private noncomputable def fr69:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 14)
private noncomputable def fr70:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 3)
private noncomputable def fr71:FQ.R:=.le (.v 1) (.k 145)
private noncomputable def fr72:FQ.R:=.le (.mul 16 (.add (.k 8) (.k 1))) (.v 4)
private noncomputable def fr73:FQ.R:=.le (.add (.k 145) (.k 1)) (.v 1)
private noncomputable def fr74:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 108))
private noncomputable def fr75:FQ.R:=.le (.v 14) (.mul 16 (.k 9))
private noncomputable def fr76:FQ.R:=.le (.mul 2 (.add (.k 108) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr77:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 14)
private noncomputable def fr78:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.v 1) (.k 161)
private noncomputable def fr80:FQ.R:=.le (.mul 16 (.add (.k 9) (.k 1))) (.v 4)
private noncomputable def fr81:FQ.R:=.le (.add (.k 161) (.k 1)) (.v 1)
private noncomputable def fr82:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 120))
private noncomputable def fr83:FQ.R:=.le (.v 14) (.mul 16 (.k 10))
private noncomputable def fr84:FQ.R:=.le (.mul 2 (.add (.k 120) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr85:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 3)
private noncomputable def fr87:FQ.R:=.le (.v 1) (.k 177)
private noncomputable def fr88:FQ.R:=.le (.mul 16 (.add (.k 10) (.k 1))) (.v 4)
private noncomputable def fr89:FQ.R:=.le (.add (.k 177) (.k 1)) (.v 1)
private noncomputable def fr90:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 132))
private noncomputable def fr91:FQ.R:=.le (.v 14) (.mul 16 (.k 11))
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.add (.k 132) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def fr93:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 14)
private noncomputable def fr94:FQ.R:=.le (.mul 16 (.add (.k 11) (.k 1))) (.v 3)
private noncomputable def fr95:FQ.R:=.le (.v 1) (.k 193)
private noncomputable def fr96:FQ.R:=.le (.add (.k 193) (.k 1)) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.v 14) (.mul 16 (.k 12))
private noncomputable def fr98:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 14)
private noncomputable def fr99:FQ.R:=.le (.mul 16 (.add (.k 12) (.k 1))) (.v 3)
private noncomputable def fr100:FQ.R:=.le (.v 1) (.k 209)
private noncomputable def fr101:FQ.R:=.le (.add (.k 209) (.k 1)) (.v 4)
private noncomputable def fr102:FQ.R:=.le (.v 14) (.mul 16 (.k 13))
private noncomputable def fr103:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 14)
private noncomputable def fr104:FQ.R:=.le (.mul 16 (.add (.k 13) (.k 1))) (.v 3)
private noncomputable def fr105:FQ.R:=.le (.v 1) (.k 225)
private noncomputable def fr106:FQ.R:=.le (.add (.k 225) (.k 1)) (.v 4)
private noncomputable def fr107:FQ.R:=.le (.v 14) (.mul 16 (.k 14))
private noncomputable def fr108:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 14)
private noncomputable def fr109:FQ.R:=.le (.mul 16 (.add (.k 14) (.k 1))) (.v 3)
private noncomputable def fr110:FQ.R:=.le (.v 1) (.k 241)
private noncomputable def fr111:FQ.R:=.le (.add (.k 241) (.k 1)) (.v 4)
private noncomputable def fr112:FQ.R:=.le (.v 14) (.mul 16 (.k 15))
private noncomputable def fr113:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 14)
private noncomputable def fr114:FQ.R:=.le (.mul 16 (.add (.k 15) (.k 1))) (.v 3)
private noncomputable def fr115:FQ.R:=.le (.v 1) (.k 257)
private noncomputable def fr116:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fr117:FQ.R:=.le (.v 14) (.mul 16 (.k 16))
private noncomputable def fr118:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 14)
private noncomputable def fr119:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 3)
private noncomputable def fr120:FQ.R:=.le (.v 1) (.k 273)
private noncomputable def fr121:FQ.R:=.le (.sub (.v 15) (.v 14)) (.v 8)
private noncomputable def fr122:FQ.R:=.le (.add (.k 273) (.k 1)) (.v 4)
private noncomputable def fr123:FQ.R:=.le (.v 14) (.mul 16 (.k 17))
private noncomputable def fr124:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 14)
private noncomputable def fr125:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 3)
private noncomputable def fr126:FQ.R:=.le (.v 1) (.k 289)
private noncomputable def fr127:FQ.R:=.le (.add (.k 289) (.k 1)) (.v 4)
private noncomputable def fr128:FQ.R:=.le (.v 14) (.mul 16 (.k 18))
private noncomputable def fr129:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 3)
private noncomputable def fr131:FQ.R:=.le (.v 1) (.k 305)
private noncomputable def fr132:FQ.R:=.le (.add (.k 305) (.k 1)) (.v 4)
private noncomputable def fr133:FQ.R:=.le (.v 14) (.mul 16 (.k 19))
private noncomputable def fr134:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 14)
private noncomputable def fr135:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 3)
private noncomputable def fr136:FQ.R:=.le (.v 1) (.k 321)
private noncomputable def fr137:FQ.R:=.le (.add (.k 321) (.k 1)) (.v 4)
private noncomputable def fr138:FQ.R:=.le (.v 14) (.mul 16 (.k 20))
private noncomputable def fr139:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.v 4) (.k 337)
private noncomputable def fr141:FQ.R:=.le (.add (.k 337) (.k 1)) (.v 4)
private noncomputable def fr142:FQ.R:=.le (.v 14) (.mul 16 (.k 21))
private noncomputable def fr143:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 14)
private noncomputable def fr144:FQ.R:=.le (.v 4) (.k 353)
private noncomputable def fr145:FQ.R:=.le (.add (.k 353) (.k 1)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.v 14) (.mul 16 (.k 22))
private noncomputable def fr147:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 14)
private noncomputable def fr148:FQ.R:=.le (.v 4) (.k 369)
private noncomputable def fr149:FQ.R:=.le (.add (.k 369) (.k 1)) (.v 4)
private noncomputable def fr150:FQ.R:=.le (.v 14) (.mul 16 (.k 23))
private noncomputable def fr151:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 14)
private noncomputable def fr152:FQ.R:=.le (.v 4) (.k 385)
private noncomputable def fr153:FQ.R:=.le (.add (.k 385) (.k 1)) (.v 4)
private noncomputable def fr154:FQ.R:=.le (.v 14) (.mul 16 (.k 24))
private noncomputable def fr155:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 14)
private noncomputable def fr156:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr157:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr158:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr159:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr160:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr161:FQ.R:=.le (.v 17) (.v 14)
private noncomputable def fr162:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr163:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr164:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr165:FQ.R:=.le (.sub (.v 16) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr166:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr167:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr168:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr169:FQ.R:=.le (.v 17) (.mul 2 (.v 14))
private noncomputable def fr170:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr171:FQ.R:=.le (.mul 1 (.v 14)) (.v 13)
private noncomputable def fr172:FQ.R:=.le (.v 16) (.mul 2 (.v 14))
private noncomputable def fr173:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 11)
private noncomputable def fr174:FQ.R:=.le (.v 17) (.mul 3 (.v 14))
private noncomputable def fr175:FQ.R:=.le (.mul 6 (.v 14)) (.v 13)
private noncomputable def fr176:FQ.R:=.le (.sub (.v 16) (.v 14)) (.v 11)
private noncomputable def fr177:FQ.R:=.le (.v 16) (.mul 3 (.v 14))
private noncomputable def fr178:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr179:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr180:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr181:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr182:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr183:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr184:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr186:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr187:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.v 14)) (.v 15)
private noncomputable def fr190:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 17))) (.v 13)
private noncomputable def fr191:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr192:FQ.R:=.le (.add (.mul (-2) (.v 14)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr193:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr194:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr195:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr196:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr197:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr198:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def fr199:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr200:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.v 6))
private noncomputable def fr202:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.v 6))
private noncomputable def fr203:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr204:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr205:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def fr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr208:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 12))
private noncomputable def fr209:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr210:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 0))
private noncomputable def fr211:FQ.R:=.eq (.v 4) (.v 3)
private noncomputable def fr212:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 30)))
private noncomputable def fr213:FQ.R:=.le (.sub (.sub (.v 0) (.v 4)) (.v 1)) (.mul 2 (.neg (.k 15)))
private noncomputable def fr214:FQ.R:=.le (.v 3) (.mul 16 (.k 9))
private noncomputable def fr215:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 33)))
private noncomputable def fr216:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def fr217:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr218:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 17))
private noncomputable def fr219:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr220:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 28))
private noncomputable def fr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 4 (.v 4))
private noncomputable def fr222:FQ.R:=.le (.mul 4 (.add (.k 17) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr223:FQ.R:=.le (.mul 4 (.add (.k 28) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr224:FQ.R:=.le (.v 4) (.mul 16 (.k 11))
private noncomputable def fr225:FQ.R:=.le (.mul 2 (.add (.neg (.k 33)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def fr226:FQ.R:=.le (.mul 2 (.add (.neg (.k 15)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.add (.neg (.k 30)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def fr228:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr229:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr230:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr231:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr232:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr233:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr234:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr235:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr236:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr237:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr238:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr239:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr240:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr241:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr242:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr243:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr244:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr245:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr246:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr247:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr248:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr249:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr250:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 63))
private noncomputable def fr251:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr252:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def fr253:FQ.R:=.eq (.v 6) (.mul 3 (.v 5))
private noncomputable def fr254:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr255:FQ.R:=.le (.mul 4 (.add (.k 63) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr256:FQ.R:=.le (.v 5) (.mul 16 (.k 8))
private noncomputable def fr257:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 71))
private noncomputable def fr258:FQ.R:=.le (.mul 4 (.add (.k 71) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr259:FQ.R:=.le (.v 5) (.mul 16 (.k 9))
private noncomputable def fr260:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 79))
private noncomputable def fr261:FQ.R:=.le (.mul 4 (.add (.k 79) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr262:FQ.R:=.le (.v 5) (.mul 16 (.k 10))
private noncomputable def fr263:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 87))
private noncomputable def fr264:FQ.R:=.le (.mul 4 (.add (.k 87) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr265:FQ.R:=.le (.v 5) (.mul 16 (.k 11))
private noncomputable def fr266:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 95))
private noncomputable def fr267:FQ.R:=.le (.mul 4 (.add (.k 95) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr268:FQ.R:=.le (.v 5) (.mul 16 (.k 12))
private noncomputable def fr269:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr270:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 (.sub (.v 0) (.v 1))) (.mul 1819232 (.v 1))) (.mul (-29684566) (.v 2))) (.mul 7372929 (.v 3))) (.mul 7469954 (.sub (.v 4) (.v 5)))) (.mul (-3691073) (.v 6))) (.mul (-4841122) (.sub (.v 7) (.v 5)))) (.mul 652177 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 876866 (.v 10))) (.mul 131375 (.v 11))) (.mul 250773 (.v 12))) (.mul 376351 (.v 13))) (.k 0)
private noncomputable def fr271:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr272:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr273:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr274:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr275:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr276:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr277:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr278:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr279:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr280:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr281:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr283:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.v 6))
private noncomputable def fr284:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def fr285:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr286:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 33638215 (.sub (.v 0) (.v 1))) (.mul 1819232 (.v 1))) (.mul (-29684566) (.v 2))) (.mul 7372929 (.v 3))) (.mul 7469954 (.sub (.v 4) (.v 5)))) (.mul (-3691073) (.v 6))) (.mul (-4841122) (.sub (.v 7) (.v 5)))) (.mul 652177 (.v 8))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3535871) (.v 15))) (.mul 876866 (.v 10))) (.mul 131375 (.v 11))) (.mul 250773 (.v 12))) (.mul 376351 (.v 13))) (.k 0)
private noncomputable def fr287:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 3)
private noncomputable def fr288:FQ.R:=.le (.v 1) (.k 337)
private noncomputable def fr289:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 3)
private noncomputable def fr290:FQ.R:=.le (.v 1) (.k 353)
private noncomputable def fr291:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 3)
private noncomputable def fr292:FQ.R:=.le (.v 1) (.k 369)
private noncomputable def fr293:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 3)
private noncomputable def fr294:FQ.R:=.le (.v 1) (.k 385)
private noncomputable def fr295:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr296:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr297:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr298:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr299:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr300:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr301:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr302:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 13))
private noncomputable def fr303:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def fr304:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 1))
private noncomputable def fr305:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr306:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr307:FQ.R:=.le (.mul 4 (.add (.k 12) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr308:FQ.R:=.le (.v 4) (.mul 16 (.k 8))
private noncomputable def fr309:FQ.R:=.le (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1))) (.mul 2 (.neg (.k 25)))
private noncomputable def fr310:FQ.R:=.le (.mul 4 (.add (.k 13) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr311:FQ.R:=.le (.v 3) (.mul 16 (.k 8))
private noncomputable def fr312:FQ.R:=.le (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6))) (.mul 2 (.neg (.k 28)))
private noncomputable def fr313:FQ.R:=.le (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 22))
private noncomputable def fr314:FQ.R:=.le (.mul 4 (.add (.k 22) (.k 1))) (.add (.add (.v 3) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr315:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 16))
private noncomputable def fr316:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr317:FQ.R:=.le (.mul 4 (.add (.k 16) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr318:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.add (.v 0) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr319:FQ.R:=.le (.v 4) (.mul 16 (.k 10))
private noncomputable def fr320:FQ.R:=.le (.mul 2 (.add (.neg (.k 28)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def fr321:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.add (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.v 16)) (.mul 3 (.v 6)))
private noncomputable def fr322:FQ.R:=.le (.sub (.sub (.v 4) (.v 15)) (.v 6)) (.mul 2 (.neg (.k 14)))
private noncomputable def fr323:FQ.R:=.le (.mul 2 (.add (.neg (.k 25)) (.k 1))) (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 5)) (.mul 3 (.v 1)))
private noncomputable def fr324:FQ.R:=.le (.mul 2 (.add (.neg (.k 14)) (.k 1))) (.sub (.sub (.v 0) (.v 4)) (.v 1))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr326:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr327:FQ.R:=.le (.sub (.sub (.v 4) (.v 15)) (.v 6)) (.mul 2 (.neg (.k 20)))
private noncomputable def fr328:FQ.R:=.le (.mul 2 (.add (.neg (.k 20)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr330:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr331:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr332:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 64))
private noncomputable def fr333:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6)))
private noncomputable def fr334:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.v 6)) (.mul 2 (.neg (.k 1)))
private noncomputable def fr335:FQ.R:=.eq (.v 4) (.mul 3 (.v 3))
private noncomputable def fr336:FQ.R:=.le (.mul 4 (.add (.k 64) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr337:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr338:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 72))
private noncomputable def fr339:FQ.R:=.le (.mul 4 (.add (.k 72) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr340:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 80))
private noncomputable def fr341:FQ.R:=.le (.mul 4 (.add (.k 80) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr342:FQ.R:=.le (.v 3) (.mul 16 (.k 10))
private noncomputable def fr343:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 88))
private noncomputable def fr344:FQ.R:=.le (.mul 4 (.add (.k 88) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr345:FQ.R:=.le (.v 3) (.mul 16 (.k 11))
private noncomputable def fr346:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 96))
private noncomputable def fr347:FQ.R:=.le (.mul 4 (.add (.k 96) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr348:FQ.R:=.le (.v 3) (.mul 16 (.k 12))
private noncomputable def fr349:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 104))
private noncomputable def fr350:FQ.R:=.le (.mul 4 (.add (.k 104) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr351:FQ.R:=.le (.v 3) (.mul 16 (.k 13))
private noncomputable def fr352:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 112))
private noncomputable def fr353:FQ.R:=.le (.mul 4 (.add (.k 112) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr354:FQ.R:=.le (.v 3) (.mul 16 (.k 14))
private noncomputable def fr355:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 120))
private noncomputable def fr356:FQ.R:=.le (.mul 4 (.add (.k 120) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr357:FQ.R:=.le (.v 3) (.mul 16 (.k 15))
private noncomputable def fr358:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 16)) (.mul 2 (.v 6))) (.mul 4 (.k 128))
private noncomputable def fr359:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.sub (.sub (.v 2) (.v 0)) (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr360:FQ.R:=.le (.v 3) (.mul 16 (.k 16))
private noncomputable def fr361:FQ.R:=.eq (.v 3) (.mul 3 (.v 2))
private noncomputable def fr362:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr363:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 137)))
private noncomputable def fr364:FQ.R:=.le (.v 2) (.mul 16 (.k 17))
private noncomputable def fr365:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 145)))
private noncomputable def fr366:FQ.R:=.le (.v 2) (.mul 16 (.k 18))
private noncomputable def fr367:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 153)))
private noncomputable def fr368:FQ.R:=.le (.v 2) (.mul 16 (.k 19))
private noncomputable def fr369:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 161)))
private noncomputable def fr370:FQ.R:=.le (.v 2) (.mul 16 (.k 20))
private noncomputable def fr371:FQ.R:=.le (.sub (.sub (.v 0) (.v 3)) (.v 1)) (.mul 2 (.neg (.k 169)))
private noncomputable def fr372:FQ.R:=.le (.v 2) (.mul 16 (.k 21))
private noncomputable def fr373:FQ.R:=.le (.mul 2 (.add (.neg (.k 1)) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.v 6))
private noncomputable def fr374:FQ.R:=.le (.mul 2 (.add (.neg (.k 169)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr375:FQ.R:=.le (.mul 2 (.add (.neg (.k 161)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr376:FQ.R:=.le (.mul 2 (.add (.neg (.k 153)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr377:FQ.R:=.le (.mul 2 (.add (.neg (.k 145)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr378:FQ.R:=.le (.mul 2 (.add (.neg (.k 137)) (.k 1))) (.sub (.sub (.v 4) (.v 15)) (.v 6))
private noncomputable def fr379:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr182,fr183,fr184],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr182,fr361,fr362,fr363,fr364],[2,1,1,3,3]⟩,⟨[fr182,fr361,fr362,fr365,fr366],[2,1,1,3,3]⟩,⟨[fr182,fr361,fr362,fr367,fr368],[2,1,1,3,3]⟩,⟨[fr182,fr361,fr362,fr369,fr370],[2,1,1,3,3]⟩,⟨[fr182,fr361,fr362,fr371,fr372],[2,1,1,3,3]⟩,⟨[fr237,fr5,fr379,fr46,fr300],[3,2,1,1,2]⟩]
private theorem frk1:FQ.allOk 4 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr54,fr55,fr56,fr57,fr58],[4,2,(-1),4,4]⟩,⟨[fr54,fr56,fr72,fr73,fr74],[4,(-1),2,4,4]⟩,⟨[fr54,fr56,fr80,fr81,fr82],[4,(-1),2,4,4]⟩,⟨[fr54,fr56,fr88,fr89,fr90],[4,(-1),2,4,4]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr47,fr48,fr49,fr50,fr51,fr52,fr53],[10,12,1,6,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr70,fr71,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr78,fr79,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr86,fr87,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr94,fr95,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr99,fr100,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr104,fr105,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr109,fr110,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr114,fr115,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr119,fr120,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr125,fr126,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr130,fr131,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr48,fr49,fr50,fr135,fr136,fr52,fr53],[12,1,6,10,10,(-6),2]⟩,⟨[fr210,fr211,fr212,fr213,fr214],[(-1),1,1,3,1]⟩,⟨[fr54,fr221,fr222,fr223,fr224],[16,1,4,4,4]⟩,⟨[fr237,fr3,fr238,fr239,fr240,fr52],[2,1,1,1,(-3),1]⟩,⟨[fr242,fr238,fr243,fr240,fr52],[1,1,1,(-5),1]⟩,⟨[fr47,fr48,fr49,fr50,fr52,fr53,fr51],[10,12,1,6,(-6),2,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr70,fr71],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr78,fr79],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr86,fr87],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr94,fr95],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr99,fr100],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr104,fr105],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr109,fr110],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr114,fr115],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr119,fr120],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr125,fr126],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr130,fr131],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr135,fr136],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr287,fr288],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr289,fr290],[12,1,6,(-6),2,10,10]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr48,fr49,fr50,fr52,fr53,fr291,fr292],[12,1,6,(-6),2,10,10]⟩,⟨[fr48,fr49,fr50,fr52,fr53,fr293,fr294],[12,1,6,(-6),2,10,10]⟩,⟨[fr210,fr211,fr309,fr310,fr311],[1,2,2,3,2]⟩,⟨[fr54,fr221,fr317,fr318,fr319],[16,1,4,4,4]⟩,⟨[fr47,fr48,fr210,fr323,fr324],[1,1,1,1,3]⟩,⟨[fr182,fr210,fr335,fr336,fr337,fr311],[4,3,2,3,2,6]⟩,⟨[fr182,fr210,fr335,fr337,fr339,fr214],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr341,fr342],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr344,fr345],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr347,fr348],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr350,fr351],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr353,fr354],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr356,fr357],[4,3,2,2,3,6]⟩,⟨[fr182,fr210,fr335,fr337,fr359,fr360],[4,3,2,2,3,6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr195,fr197,fr281,fr282,fr283,fr284],[4,2,4,4,1,4]⟩,⟨[fr54,fr303,fr304,fr221,fr305,fr306,fr307,fr308],[10,2,(-1),1,(-6),2,5,2]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr237,fr251,fr252,fr238,fr253,fr240,fr254,fr255,fr256],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[fr237,fr251,fr252,fr238,fr253,fr240,fr254,fr258,fr259],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[fr237,fr251,fr252,fr238,fr253,fr240,fr254,fr261,fr262],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[fr237,fr251,fr252,fr238,fr253,fr240,fr254,fr264,fr265],[6,2,1,2,2,(-10),(-2),3,6]⟩,⟨[fr237,fr251,fr252,fr238,fr253,fr240,fr254,fr267,fr268],[6,2,1,2,2,(-10),(-2),3,6]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr193,fr194,fr1,fr195,fr196,fr197,fr198,fr199,fr200,fr201],[14,6,1,2,2,2,2,5,(-1),1]⟩,⟨[fr193,fr194,fr1,fr195,fr196,fr197,fr198,fr199,fr200,fr202],[14,6,1,2,2,1,2,5,(-1),1]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,1089710,6327627,11404940,1199,31351550,1493888,20004621614,10000000000,4622813,7917792,12029320,221044,474530,612376]⟩,⟨[fr270,fr1,fr194,fr4,fr5,fr36,fr6,fr271,fr7,fr9,fr272,fr12,fr13,fr14,fr233],[3,1956531,18970406,9027328,83242898,12214051,2630598,459675,13340592,10613544,2309315,394125,752319,1129053,15000000000]⟩,⟨[fr270,fr1,fr2,fr193,fr194,fr36,fr6,fr185,fr7,fr9,fr272,fr12,fr13,fr14,fr273],[1,652177,30756742,228305730,61818734,31818983,876866,5000000000,66266798,34447815,(-26977861),131375,250773,376351,83242898]⟩,⟨[fr270,fr1,fr4,fr5,fr6,fr185,fr271,fr8,fr10,fr272,fr12,fr13,fr14,fr274,fr46],[1,652177,756991,31818983,876866,4998685584,1871841,1314416,1819232,3021890,131375,250773,376351,10394819,26046102]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr15,fr9,fr10,fr11,fr12,fr13,fr16,fr17],[2,1089710,6327627,11404940,1199,31351550,20004621614,10000000000,1493888,4622813,7917792,12029320,221044,474530,1493888,612376]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr15,fr9,fr10,fr20,fr21],[2,1089710,221044,474530,18356947,11404940,1199,31351550,1493888,20004621614,10000000000,98,4622813,19947112,(-3007330),612376]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr4,fr5,fr7,fr8,fr15,fr9,fr10,fr20,fr16,fr17],[2,1089710,221044,474530,18356947,11404940,1199,31351550,20004621614,10000000000,3331114,4622813,19947112,(-3007330),1493888,612376]⟩,⟨[fr0,fr1,fr18,fr19,fr2,fr3,fr5,fr6,fr7,fr8,fr15,fr9,fr10,fr22,fr23,fr24],[2,1089710,221044,474530,18356947,11404940,31351550,1493888,20004624012,10000000000,1170300,4624012,19945913,1199,3007330,612376]⟩,⟨[fr0,fr1,fr18,fr3,fr5,fr6,fr7,fr8,fr25,fr15,fr26,fr11,fr27,fr28,fr29,fr30],[2,1089710,221044,12993906,31351550,1493888,19998408636,10000000000,3032648,1215125,6212978,19947112,4624012,3135451,474530,612376]⟩,⟨[fr0,fr1,fr18,fr19,fr3,fr5,fr7,fr8,fr25,fr15,fr26,fr11,fr27,fr28,fr16,fr17],[2,1089710,221044,474530,12993906,31351550,19998408636,10000000000,3032648,3459235,6212978,19947112,4624012,3135451,1493888,612376]⟩,⟨[fr0,fr1,fr18,fr19,fr3,fr5,fr6,fr7,fr8,fr25,fr15,fr26,fr11,fr27,fr31,fr32],[2,1089710,221044,474530,12993906,31351550,1493888,19998408636,10000000000,3032648,201790,6212978,19947112,4624012,2523075,612376]⟩,⟨[fr270,fr1,fr3,fr5,fr6,fr185,fr272,fr12,fr13,fr14,fr275,fr186,fr276,fr187,fr277,fr278],[1,652177,1819232,31818983,876866,5000000000,(-19586980),131375,250773,376351,12214051,29684566,12214051,2628832,3691073,27056934]⟩,⟨[fr270,fr1,fr2,fr194,fr5,fr36,fr6,fr185,fr8,fr10,fr272,fr12,fr13,fr14,fr279,fr280],[1,652177,3384623,8682034,30106198,1712785,876866,4998685584,1314416,7075696,4735875,131375,250773,376351,8683234,4341617]⟩,⟨[fr270,fr1,fr2,fr193,fr194,fr5,fr36,fr7,fr8,fr15,fr9,fr272,fr12,fr13,fr16,fr17],[3,1956531,9027328,18974006,18970406,83242898,12214051,30032314598,15000000000,2630598,20100547,2309315,394125,752319,2630598,1129053]⟩,⟨[fr270,fr1,fr18,fr19,fr2,fr193,fr194,fr4,fr5,fr6,fr7,fr8,fr15,fr10,fr20,fr21],[4,2608708,525500,1003092,34091912,20553420,41579276,10515328,127275932,3507464,39989484672,20000000000,325033,48856204,(-7372929),1505404]⟩,⟨[fr270,fr1,fr18,fr19,fr2,fr193,fr194,fr5,fr7,fr8,fr15,fr9,fr10,fr20,fr16,fr17],[4,2608708,525500,1003092,44607240,41584076,41579276,127275932,40010515328,20000000000,8348709,10515328,48856204,(-7372929),3507464,1505404]⟩,⟨[fr270,fr1,fr18,fr19,fr2,fr194,fr5,fr6,fr7,fr8,fr15,fr9,fr10,fr22,fr23,fr24],[4,2608708,525500,1003092,23815202,41579276,127275932,3507464,40010515328,20000000000,3181750,10515328,28064166,20792038,7372929,1505404]⟩,⟨[fr270,fr1,fr18,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr26,fr11,fr27,fr28,fr29,fr30],[2,1304354,262750,18665156,55870779,7767187,1753732,19994742336,10000000000,1465277,7382146,1126541,13024851,3734977,501546,752702]⟩,⟨[fr270,fr1,fr18,fr19,fr194,fr5,fr36,fr7,fr8,fr15,fr26,fr11,fr27,fr28,fr16,fr17],[2,1304354,262750,501546,18665156,55870779,7767187,19994742336,10000000000,4222867,7382146,1126541,13024851,3734977,1753732,752702]⟩,⟨[fr270,fr1,fr18,fr19,fr2,fr194,fr5,fr36,fr6,fr7,fr8,fr11,fr31,fr32,fr285,fr60],[4,2608708,525500,1003092,2602176,34728136,120424792,6851140,3507464,39989484672,20000000000,28302784,1622933,1505404,17366468,8318242]⟩,⟨[fr270,fr1,fr18,fr19,fr194,fr35,fr5,fr6,fr7,fr8,fr26,fr11,fr27,fr31,fr32,fr69],[2,1304354,262750,501546,18665156,7767187,63637966,1753732,19994742336,10000000000,7382146,16660915,5257664,2982275,752702,182496]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr35,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr32,fr38],[1,544855,110522,237265,3106439,3390464,1771124,12941631,2734144,746944,10011321343,5000000000,13633349,4679160,7101340,306188,5046150]⟩,⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr42,fr24,fr38],[3,1634565,331566,711795,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,17103945,24846268,475783,918564,16909574]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr43,fr12,fr24,fr38],[3,1634565,711795,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,16959728,24846268,475783,331566,918564,16909574]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr59,fr43,fr12,fr24,fr60,fr61,fr62],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr59,fr43,fr12,fr24,fr75,fr61,fr76],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr59,fr43,fr12,fr24,fr83,fr61,fr84],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr59,fr43,fr12,fr24,fr91,fr61,fr92],[6,3269130,1423590,69342446,74107538,19947112,4481664,60038578552,30000000000,52450588,15180514,9406353,663132,1837128,50628414,17945760,33819148]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr43,fr12,fr24,fr96,fr97,fr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr43,fr12,fr24,fr101,fr102,fr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr43,fr12,fr24,fr106,fr107,fr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr43,fr12,fr24,fr111,fr112,fr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr43,fr12,fr24,fr116,fr117,fr61],[3,1634565,711795,9319317,27080966,37053769,9973556,2240832,30026879533,15000000000,33815551,475783,331566,918564,16909574,16859420,8972880]⟩,⟨[fr33,fr18,fr19,fr34,fr3,fr5,fr6,fr7,fr8,fr25,fr121,fr15,fr156,fr157,fr158,fr159,fr24],[2,221044,474530,5944680,30547458,31083352,1493888,20043443046,10000000000,48067058,1089710,2685623,268198,4892210,18874320,2873231,612376]⟩,⟨[fr33,fr1,fr3,fr4,fr178,fr5,fr6,fr7,fr8,fr179,fr15,fr160,fr61,fr180,fr181,fr175,fr46],[3,1634565,7788093,3079262,4510995,47027325,2240832,30002383299,15000000000,9319317,153,951566,8972880,331566,711795,918564,69903511]⟩,⟨[fr33,fr1,fr3,fr5,fr36,fr6,fr185,fr15,fr59,fr164,fr61,fr180,fr181,fr175,fr186,fr187,fr188],[3,1634565,34671223,37053769,9973556,2240832,15000000000,153,7590257,1903132,8972880,331566,711795,918564,26225294,6936018,16909574]⟩,⟨[fr33,fr1,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr37,fr59,fr207,fr12,fr29,fr30,fr69,fr226],[3,1634565,34671223,37053769,9973556,2240832,30019289276,15000000000,26225294,7936694,7590257,475783,331566,711795,918564,3484639,16909574]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr6,fr7,fr8,fr25,fr15,fr229,fr230,fr61,fr231,fr12,fr17],[1,544855,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,448800,3588931,1276925,8098660,(-1503665),110522,306188]⟩,⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr194,fr5,fr6,fr25,fr15,fr229,fr230,fr61,fr232,fr24,fr233],[1,544855,110522,237265,552589,13604665,7902195,15675775,746944,2312006,4815,3588931,1276925,8098660,1503665,306188,5000000000]⟩,⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr5,fr6,fr7,fr8,fr25,fr15,fr229,fr230,fr61,fr24,fr244],[1,544855,110522,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,1508480,3588931,1276925,8098660,306188,1503665]⟩,⟨[fr33,fr18,fr19,fr34,fr3,fr5,fr6,fr7,fr8,fr25,fr15,fr229,fr230,fr63,fr64,fr30,fr247],[1,110522,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,235277,3588931,1276925,7553805,(-544855),306188,1503665]⟩,⟨[fr33,fr18,fr19,fr34,fr3,fr5,fr6,fr7,fr8,fr25,fr121,fr15,fr229,fr230,fr65,fr30,fr269],[1,110522,237265,552589,5702470,15675775,746944,10007902195,5000000000,10214201,544855,1158607,3588931,1276925,7553805,306188,1503665]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr194,fr35,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr32,fr38],[1,652177,131375,250773,3691023,13023651,2206897,28483265,3335718,876866,10000689211,5000000000,3318043,5502202,8393229,376351,5964550]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr42,fr24,fr38],[12,7826124,1576500,3009276,44292276,156283812,332971592,48856204,10522392,119972960180,60000000000,4506164,81372285,118373924,2309315,4516212,80402188]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr43,fr12,fr24,fr38],[12,7826124,3009276,44292276,156283812,332971592,48856204,10522392,119972960180,60000000000,4506164,80639470,118373924,2309315,1576500,4516212,80402188]⟩,⟨[fr286,fr1,fr19,fr5,fr6,fr7,fr8,fr15,fr59,fr156,fr45,fr158,fr43,fr12,fr24,fr46,fr61],[4,2608708,1003092,124247768,3507464,39989484672,20000000000,79094,1807564,3028164,13543492,36743548,(-5858847),525500,1505404,104818044,14143484]⟩,⟨[fr286,fr1,fr19,fr194,fr5,fr36,fr6,fr185,fr59,fr43,fr12,fr24,fr186,fr187,fr60,fr61,fr62],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr286,fr1,fr19,fr194,fr5,fr36,fr6,fr185,fr59,fr43,fr12,fr24,fr186,fr187,fr75,fr61,fr76],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr286,fr1,fr19,fr194,fr5,fr36,fr6,fr185,fr59,fr43,fr12,fr24,fr186,fr187,fr83,fr61,fr84],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr286,fr1,fr19,fr194,fr5,fr36,fr6,fr185,fr59,fr43,fr12,fr24,fr186,fr187,fr91,fr61,fr92],[6,3913062,1504638,19885856,166485796,24428102,5261196,30000000000,18054956,11204931,788250,2258106,42454176,15772992,60183000,21215226,40201094]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr186,fr187,fr96,fr97,fr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr186,fr187,fr101,fr102,fr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr186,fr187,fr106,fr107,fr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr186,fr187,fr111,fr112,fr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr186,fr187,fr116,fr117,fr61],[12,7826124,3009276,44292276,75881624,332971592,48856204,10522392,60000000000,2309315,1576500,4516212,84908352,31545984,80402188,80164906,42430452]⟩,⟨[fr286,fr18,fr19,fr34,fr3,fr5,fr6,fr7,fr8,fr25,fr121,fr15,fr156,fr157,fr158,fr159,fr24],[4,525500,1003092,13744644,4218584,126256484,3507464,40104145144,20000000000,114660472,2608708,6416799,1019448,11534776,44778412,6863205,1505404]⟩,⟨[fr286,fr1,fr4,fr5,fr6,fr7,fr8,fr295,fr15,fr59,fr160,fr61,fr180,fr181,fr175,fr46,fr296],[3,1956531,12727618,95456949,2630598,30014232291,15000000000,22118787,162,31184457,4841122,10607613,394125,752319,1129053,38504753,42257526]⟩,⟨[fr286,fr1,fr3,fr36,fr6,fr271,fr7,fr8,fr15,fr160,fr61,fr180,fr181,fr175,fr46,fr297,fr298],[6,3913062,128544984,22118787,5261196,40201094,59984227008,30000000000,324,2309315,21215226,788250,1504638,2258106,80394988,18054956,168795111]⟩,⟨[fr286,fr1,fr5,fr6,fr271,fr7,fr8,fr15,fr164,fr61,fr180,fr181,fr175,fr46,fr299,fr297,fr300],[1,652177,33638215,876866,14842883,9997371168,5000000000,54,(-7372929),3535871,131375,250773,376351,29684566,12214051,11151860,1819232]⟩,⟨[fr286,fr1,fr34,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr164,fr61,fr180,fr181,fr175,fr301],[2,1304354,7382046,26049702,26047302,48795083,14842883,1753732,19994742336,10000000000,108,14939908,7071742,262750,501546,752702,20100547]⟩,⟨[fr286,fr1,fr194,fr5,fr36,fr6,fr185,fr15,fr59,fr164,fr61,fr180,fr181,fr175,fr186,fr187,fr188],[3,1956531,9942928,83242898,12214051,2630598,15000000000,162,9027478,2309315,10607613,394125,752319,1129053,21227088,7886496,20100547]⟩,⟨[fr286,fr1,fr18,fr194,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr59,fr228,fr13,fr17,fr328],[12,7826124,1576500,39771712,332971592,48856204,10522392,120053362368,60000000000,84908352,24848661,37971736,36109912,2309315,3009276,4516212,80402188]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr6,fr7,fr8,fr25,fr15,fr229,fr230,fr61,fr231,fr12,fr17],[4,2608708,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,2527322,16905474,6390146,39704068,(-7372929),525500,1505404]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr194,fr5,fr6,fr7,fr8,fr25,fr15,fr229,fr230,fr61,fr24,fr244],[4,2608708,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,7715256,16905474,6390146,39704068,1505404,7372929]⟩,⟨[fr286,fr18,fr19,fr34,fr194,fr5,fr6,fr7,fr8,fr25,fr15,fr229,fr230,fr63,fr64,fr30,fr247],[4,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,1369007,16905474,6390146,37095360,(-2608708),1505404,7372929]⟩,⟨[fr286,fr18,fr19,fr34,fr194,fr5,fr6,fr7,fr8,fr25,fr121,fr15,fr229,fr230,fr65,fr30,fr269],[4,525500,1003092,1983800,41579276,127275932,3507464,39999021764,20000000000,9537092,2608708,5902513,16905474,6390146,37095360,1505404,7372929]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr40,fr32,fr41],[5,2724275,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,6753448,18864348,2080294,1530940,16909574]⟩,⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr42,fr24,fr41],[5,2724275,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3142214,18864348,3611234,1530940,16909574]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr45,fr43,fr12,fr24,fr41,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,16718,3144058,407841,110522,306188,1495480,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr43,fr12,fr24,fr41,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,24396488,3611234,552610,1530940,16909574,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr43,fr12,fr24,fr41,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,129782508,10833702,1657830,4592820,50728722,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr43,fr12,fr24,fr41,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,67573734,3611234,552610,1530940,16909574,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr69,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr69,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr69,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr69,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr77,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr77,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr77,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr77,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr85,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr85,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr85,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr85,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr93,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr93,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr93,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr93,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr98,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr98,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr98,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr98,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr103,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr103,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr103,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr103,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr108,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr108,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr108,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr108,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr113,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr113,fr63,fr64],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,24396488,(-21588623),(-2724275)]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr113,fr65,fr66],[15,3558975,46596585,101585682,168359271,66777354,11204160,150168216813,75000000000,50710737,50728722,10833702,1657830,4592820,50728722,129782508,(-62041594),2724275]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr43,fr12,fr24,fr41,fr113,fr67,fr68],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,3611234,552610,1530940,16909574,67573734,18864348,2724275]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr118,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr122,fr123],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr124,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr127,fr128],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr129,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr132,fr133],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr2,fr3,fr44,fr5,fr36,fr6,fr7,fr8,fr45,fr43,fr12,fr24,fr41,fr134,fr46],[1,544855,237265,37619,8030002,1495480,11852763,3823012,746944,9997687994,5000000000,3144058,407841,110522,306188,1495480,16718,9277877]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr137,fr138],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr39,fr37,fr45,fr43,fr12,fr24,fr41,fr139,fr140],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr141,fr142],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr39,fr37,fr45,fr43,fr12,fr24,fr41,fr143,fr144],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr145,fr146],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr39,fr37,fr45,fr43,fr12,fr24,fr41,fr147,fr148],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr149,fr150],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr3,fr5,fr36,fr6,fr7,fr8,fr39,fr37,fr45,fr43,fr12,fr24,fr41,fr151,fr152],[2,1089710,474530,11612920,21481984,9869566,1493888,20024360746,10000000000,9661586,13341252,6212878,1927453,221044,612376,9661586,11075908,11042472]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr43,fr12,fr24,fr41,fr153,fr154],[12,2847180,37277268,98539444,143322866,44786434,8963328,120117302552,60000000000,101016734,14676630,6538260,4349237,1326264,3674256,14676630,43177246,42976630]⟩,⟨[fr33,fr1,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr37,fr43,fr12,fr24,fr41,fr155],[5,2724275,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,18864348,3611234,552610,1530940,16909574,83590]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr164,fr12,fr165,fr166,fr162,fr167],[3,1634565,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,12005430,24846268,1903132,331566,711795,7742992,918564,8454787]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr164,fr172,fr170,fr13,fr171,fr167],[3,1634565,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,9518390,24846268,1903132,8454787,331566,711795,918564,8454787]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr164,fr176,fr165,fr177,fr175,fr167],[3,1634565,9319317,10171392,37053769,9973556,2240832,30026879533,15000000000,33815551,6368218,24846268,1903132,331566,711795,7411426,918564,8454787]⟩,⟨[fr33,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr121,fr15,fr160,fr191,fr176,fr165,fr189,fr192,fr167],[3,9319317,20368422,38005335,9021990,2240832,30004582341,15000000000,11518359,1634565,3140433,951566,11148596,331566,711795,4183641,918564,2880489]⟩,⟨[fr33,fr1,fr19,fr193,fr194,fr36,fr6,fr7,fr8,fr15,fr37,fr59,fr203,fr204,fr205,fr43,fr12,fr24],[1,544855,237265,17833137,794182,3683921,746944,9997687994,5000000000,16718,9000894,2889488,5995927,13070061,(-5995927),3336259,110522,306188]⟩,⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr205,fr206,fr21],[5,2724275,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,512566,18864348,(-16909574),3611234,1530940]⟩,⟨[fr33,fr1,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr15,fr37,fr59,fr205,fr207,fr12,fr29,fr30,fr208],[3,1634565,34671223,37053769,9973556,2240832,30019289276,15000000000,26225294,3484639,7936694,7590257,(-8454787),475783,331566,711795,918564,8454787]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr6,fr7,fr8,fr39,fr203,fr205,fr61,fr207,fr12,fr29,fr30,fr209,fr60],[12,6538260,46515700,49938388,49935376,8963328,120027729684,60000000000,18491252,69086962,(-48415517),(-60939514),16499501,1326264,2847180,3674256,39162697,15254182]⟩,⟨[fr33,fr1,fr3,fr5,fr36,fr6,fr7,fr8,fr59,fr205,fr61,fr207,fr12,fr29,fr30,fr77,fr215,fr216],[24,13076520,487172136,296430152,79788448,17926656,239944511856,120000000000,270524408,(-27608668),16565704,(-9306383),2652528,5694360,7348512,268444,80059256,52450588]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr205,fr61,fr207,fr12,fr29,fr30,fr217,fr83],[12,6538260,104915564,108323864,148215076,39894224,8963328,120107518132,60000000000,135262204,(-33819148),(-31746776),10357919,1326264,2847180,3674256,33819148,19880592]⟩,⟨[fr33,fr1,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr37,fr59,fr205,fr207,fr12,fr29,fr30,fr85,fr218],[3,1634565,34671223,37053769,9973556,2240832,30019289276,15000000000,26225294,7936694,7590257,(-8454787),475783,331566,711795,918564,3484639,8454787]⟩,⟨[fr33,fr1,fr3,fr5,fr6,fr7,fr8,fr39,fr37,fr59,fr203,fr205,fr207,fr12,fr29,fr30,fr219,fr220],[6,3269130,34636546,27384526,4481664,60006614328,30000000000,6828788,29261338,7250514,33335062,(-23603549),6040873,663132,1423590,1837128,10141629,6418672]⟩,⟨[fr33,fr1,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr37,fr59,fr203,fr205,fr207,fr12,fr29,fr30,fr93],[5,2724275,35239273,39210183,5349544,3734720,50020875744,25000000000,32435774,18864348,1377379,16909574,(-16909574),3611234,552610,1186325,1530940,171207]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr6,fr7,fr8,fr39,fr37,fr203,fr205,fr207,fr12,fr29,fr30,fr77,fr225],[36,19614780,139547100,149815164,149806128,26889984,360083189052,180000000000,55473756,261143936,207260886,(-184409248),49498503,3978792,8541540,11022768,32562848,78325394]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr6,fr7,fr8,fr39,fr37,fr203,fr205,fr207,fr12,fr29,fr30,fr69,fr227],[36,19614780,139547100,149815164,149806128,26889984,360083189052,180000000000,55473756,261143936,207260886,(-184409248),49498503,3978792,8541540,11022768,32562848,78325394]⟩,⟨[fr33,fr1,fr18,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr205,fr228,fr13,fr17],[5,2724275,552610,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,255568,18864348,(-16909574),3611234,1186325,1530940]⟩,⟨[fr33,fr1,fr18,fr19,fr3,fr44,fr5,fr6,fr185,fr8,fr15,fr234,fr205,fr229,fr61,fr232,fr24,fr46],[1,544855,110522,237265,5149881,552589,15675775,746944,4998843997,1156003,4815,3106439,8766728,1206828,8098660,1503665,306188,19742613]⟩,⟨[fr33,fr1,fr18,fr19,fr34,fr3,fr5,fr6,fr185,fr15,fr205,fr229,fr61,fr232,fr24,fr186,fr235,fr187],[1,544855,110522,237265,3106439,8256320,15675775,746944,5000000000,4815,2553850,7419706,8098660,1503665,306188,(-5108899),2553850,2312006]⟩,⟨[fr33,fr1,fr18,fr19,fr3,fr44,fr5,fr6,fr185,fr8,fr15,fr234,fr205,fr61,fr232,fr24,fr236,fr46],[1,544855,110522,237265,4948743,1156003,15675775,746944,4998843997,1156003,4815,3709853,9973556,8098660,1503665,306188,201138,24771063]⟩,⟨[fr33,fr1,fr18,fr19,fr2,fr3,fr5,fr6,fr185,fr8,fr15,fr234,fr205,fr61,fr232,fr24,fr241,fr46],[1,544855,110522,237265,4071423,1078458,15675775,746944,4998843997,1156003,4815,4865856,12285562,8098660,1503665,306188,2312006,24569925]⟩,⟨[fr33,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr205,fr63,fr64,fr30,fr245],[5,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,4689000,(-16909574),(-21588623),(-2724275),1530940,3611234]⟩,⟨[fr33,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr205,fr63,fr64,fr30,fr246,fr12],[5,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,1630376,(-16909574),(-21588623),(-2724275),1530940,3611234,552610]⟩,⟨[fr33,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr15,fr205,fr65,fr30,fr248],[5,552610,1186325,15532195,33861894,56119757,22259118,3734720,50056072271,25000000000,16903579,16909574,2724275,1885944,(-16909574),(-21588623),1530940,3611234]⟩,⟨[fr33,fr3,fr5,fr36,fr6,fr7,fr8,fr121,fr15,fr234,fr203,fr205,fr229,fr65,fr30,fr12,fr29,fr46],[6,38571713,62323583,4356893,4481664,59986127964,30000000000,3269130,16374,4951547,13687087,1167554,4541842,(-2794450),1837128,663132,1423590,57076262]⟩,⟨[fr33,fr3,fr5,fr6,fr185,fr121,fr15,fr59,fr205,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187,fr250],[1,34828705,15675775,746944,5000000000,544855,22261847,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,11129559]⟩,⟨[fr33,fr3,fr5,fr6,fr185,fr121,fr59,fr205,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187,fr69,fr257],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[fr33,fr3,fr5,fr6,fr185,fr121,fr59,fr205,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187,fr77,fr260],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[fr33,fr3,fr5,fr6,fr185,fr121,fr59,fr205,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187,fr85,fr263],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[fr33,fr3,fr5,fr6,fr185,fr121,fr59,fr205,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187,fr93,fr266],[1,34828705,15675775,746944,5000000000,544855,19152679,(-1156003),134099,306188,(-1503665),110522,237265,5417246,9973556,2312006,22261847,11129559]⟩,⟨[fr33,fr34,fr3,fr5,fr6,fr185,fr121,fr205,fr229,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187,fr98],[1,3106439,8256320,15675775,746944,5000000000,544855,2553850,7419706,7553805,306188,(-1503665),110522,237265,(-5108899),2553850,2312006,2729]⟩,⟨[fr33,fr18,fr19,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr15,fr205,fr229,fr68,fr30],[3,331566,711795,9319317,21761630,38005335,9021990,2240832,30010531465,15000000000,4364173,4367770,237340,1759276,(-4367770),7222468,1397225,918564]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr40,fr32,fr41],[20,13043540,2627500,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,32266416,90086956,9722203,7527020,80402188]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr42,fr24,fr41],[20,13043540,2627500,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,15017193,90086956,17249223,7527020,80402188]⟩,⟨[fr286,fr19,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr43,fr12,fr24,fr41,fr63,fr64],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,116569506,17249223,2627500,7527020,80402188,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr121,fr15,fr43,fr12,fr24,fr41,fr65],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,13043540,206656462,17249223,2627500,7527020,80402188,(-103130496)]⟩,⟨[fr286,fr19,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr43,fr12,fr24,fr41,fr67,fr68],[20,5015460,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,322830498,17249223,2627500,7527020,80402188,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr15,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,116569506,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr15,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,619969386,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr15,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,322830498,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr69,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr69,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr69,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr77,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr77,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr77,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr85,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr85,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr85,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr93,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr93,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr93,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr98,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr98,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr98,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr103,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr103,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr103,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr108,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr108,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr108,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr113,fr63,fr64],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,116569506,(-103130496),(-13043540)]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr113,fr65,fr66],[60,15046380,221461380,540212496,1584455772,324683208,52611960,300000000000,51747669,7882500,22581060,241206564,(-57871368),(-241206564),157729920,619969386,(-296347948),13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr113,fr67,fr68],[20,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,322830498,90086956,13043540]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr122,fr123],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr127,fr128],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr132,fr133],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr137,fr138],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr141,fr142],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr145,fr146],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr149,fr150],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr121,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr153,fr154],[4,1003092,14764092,29138800,109068068,18207864,3507464,20000000000,2608708,1731003,525500,1505404,5767388,16768008,(-5767388),10515328,17188416,17109322]⟩,⟨[fr286,fr1,fr19,fr34,fr194,fr5,fr36,fr6,fr185,fr37,fr43,fr12,fr24,fr41,fr186,fr235,fr187,fr155],[20,13043540,5015460,73820460,180070832,528151924,108227736,17537320,100000000000,90086956,17249223,2627500,7527020,80402188,(-19290456),(-80402188),52576640,395470]⟩,⟨[fr286,fr1,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr164,fr160,fr12,fr165,fr166,fr162,fr167],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,28549353,59186962,112466,2253082,788250,1504638,18595909,2258106,20100547]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr286,fr1,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr164,fr160,fr172,fr170,fr13,fr171,fr167],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,22820474,59186962,112466,2253082,20100547,788250,1504638,2258106,20100547]⟩,⟨[fr286,fr1,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr164,fr160,fr176,fr165,fr177,fr175,fr167],[6,3913062,22146138,80394988,168738878,22175020,5261196,59984227008,30000000000,15515095,59186962,112466,2253082,788250,1504638,17807659,2258106,20100547]⟩,⟨[fr286,fr34,fr194,fr5,fr36,fr6,fr271,fr7,fr8,fr121,fr15,fr164,fr191,fr176,fr165,fr189,fr192,fr167],[3,4990616,25779506,83242898,12214051,2630598,6082453,29992113504,15000000000,1956531,3820836,2309315,7208994,394125,752319,4967118,1129053,3404550]⟩,⟨[fr286,fr1,fr19,fr193,fr194,fr36,fr6,fr7,fr8,fr15,fr37,fr59,fr203,fr204,fr205,fr43,fr12,fr24],[4,2608708,1003092,362057880,124247768,35415092,3507464,39989484672,20000000000,79094,77717356,31166328,45930420,149249912,(-45930420),33299827,525500,1505404]⟩,⟨[fr286,fr1,fr18,fr19,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr59,fr203,fr205,fr206,fr21],[20,13043540,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,3099807,90086956,6581728,80402188,(-80402188),17249223,7527020]⟩,⟨[fr286,fr1,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr59,fr205,fr207,fr12,fr29,fr30,fr302,fr46],[12,7826124,39771712,332971592,48856204,10522392,119968454016,60000000000,16692776,37971736,36109912,(-40201094),2309315,1576500,3009276,4516212,40201094,84908352]⟩,⟨[fr286,fr1,fr3,fr5,fr6,fr185,fr15,fr59,fr205,fr61,fr207,fr12,fr29,fr30,fr186,fr235,fr187,fr208],[4,2608708,100740572,127275932,3507464,20000000000,21849660,93463644,(-5257664),3628156,(-7372929),525500,1003092,1505404,25274620,48856204,10515328,54113868]⟩,⟨[fr286,fr1,fr3,fr5,fr6,fr185,fr59,fr205,fr61,fr207,fr12,fr29,fr30,fr302,fr186,fr235,fr187,fr69],[4,2608708,100740572,127275932,3507464,20000000000,93463644,(-5257664),3628156,(-7372929),525500,1003092,1505404,54113868,25274620,48856204,10515328,21849660]⟩,⟨[fr286,fr1,fr5,fr36,fr6,fr7,fr8,fr37,fr59,fr203,fr205,fr207,fr12,fr29,fr30,fr69,fr312,fr313],[12,7826124,276366024,20553420,10522392,119968454016,60000000000,32845172,104184408,42454176,(-37637812),3361431,1576500,3009276,4516212,7357748,19277956,24094320]⟩,⟨[fr286,fr1,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr25,fr205,fr61,fr207,fr12,fr29,fr30,fr314,fr75],[24,15652248,249388928,151763248,665943184,97712408,21044784,240106724736,120000000000,169816704,(-80402188),(-75943472),24719177,3153000,6018552,9032424,80402188,47016636]⟩,⟨[fr286,fr1,fr194,fr5,fr36,fr6,fr7,fr8,fr37,fr59,fr203,fr205,fr207,fr12,fr29,fr30,fr77,fr315],[4,2608708,32125760,92122008,6851140,3507464,39989484672,20000000000,17374376,2602376,14151392,(-15758930),3128337,525500,1003092,1505404,847128,1607538]⟩,⟨[fr286,fr1,fr193,fr194,fr5,fr6,fr7,fr8,fr37,fr59,fr203,fr205,fr207,fr12,fr29,fr30,fr316,fr216],[8,5217416,41106840,71028544,156839456,7014928,79978969344,40000000000,41599892,12130008,48856204,(-34943430),8393023,1051000,2006184,3010808,8755890,5156884]⟩,⟨[fr286,fr1,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr37,fr59,fr203,fr205,fr207,fr12,fr29,fr30,fr85],[20,13043540,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,90086956,6581728,80402188,(-80402188),17249223,2627500,5015460,7527020,1020564]⟩,⟨[fr286,fr1,fr34,fr193,fr194,fr5,fr6,fr7,fr8,fr37,fr203,fr205,fr207,fr12,fr29,fr30,fr69,fr320],[6,3913062,6373146,30830130,62368914,117629592,5261196,59984227008,30000000000,38156306,36642153,(-29685766),7261683,788250,1504638,2258106,3088724,6956387]⟩,⟨[fr286,fr1,fr34,fr193,fr194,fr44,fr6,fr7,fr8,fr37,fr203,fr205,fr207,fr12,fr29,fr30,fr321,fr322],[2,1304354,80544110,127906302,59999502,39209864,1753732,19994742336,10000000000,50899058,31818983,(-50134694),12223027,262750,501546,752702,20894153,42298588]⟩,⟨[fr286,fr1,fr18,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr37,fr59,fr203,fr205,fr228,fr13,fr17,fr69],[20,13043540,2627500,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,90086956,6581728,80402188,(-80402188),17249223,5015460,7527020,1213341]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr194,fr5,fr6,fr25,fr15,fr234,fr205,fr229,fr230,fr61,fr232,fr24,fr233],[4,2608708,525500,1003092,1983800,41579276,127275932,3507464,10515328,342327,489118,1467354,16660915,6145587,39704068,7372929,1505404,20000000000]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr194,fr5,fr6,fr185,fr8,fr15,fr205,fr229,fr61,fr232,fr24,fr329,fr330],[12,7826124,1576500,3009276,54021876,67130260,381827796,10522392,59984227008,15772992,1026981,38340876,69886860,119112204,22118787,4516212,28803784,9537092]⟩,⟨[fr286,fr1,fr18,fr19,fr194,fr5,fr6,fr185,fr8,fr15,fr59,fr234,fr205,fr61,fr232,fr24,fr241,fr331],[4,2608708,525500,1003092,24853632,127275932,3507464,19994742336,5257664,342327,75175188,23295620,59371532,39704068,7372929,1505404,10515328,18709444]⟩,⟨[fr286,fr18,fr19,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr59,fr203,fr205,fr63,fr64,fr30,fr245],[20,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,23305525,6581728,80402188,(-80402188),(-103130496),(-13043540),7527020,17249223]⟩,⟨[fr286,fr19,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr15,fr59,fr203,fr205,fr63,fr64,fr30,fr246,fr12],[20,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,8683802,6581728,80402188,(-80402188),(-103130496),(-13043540),7527020,17249223,2627500]⟩,⟨[fr286,fr18,fr19,fr193,fr194,fr5,fr36,fr6,fr7,fr8,fr121,fr15,fr59,fr203,fr205,fr65,fr30,fr248],[20,2627500,5015460,19290456,173489104,447749736,27825548,17537320,199947423360,100000000000,13043540,9897143,6581728,80402188,(-80402188),(-103130496),7527020,17249223]⟩,⟨[fr286,fr34,fr193,fr194,fr5,fr36,fr6,fr39,fr121,fr15,fr203,fr205,fr65,fr30,fr249,fr12,fr29,fr233],[60,32831456,110448008,540212496,1395825848,136053284,52611960,52576640,39130620,872640,188629924,(-241206564),(-309391488),22581060,51747669,7882500,15046380,300000000000]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr15,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr332],[8,247885236,6666628,7014928,39989484672,10515328,5217416,66669898,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,33276773]⟩,⟨[fr286,fr34,fr193,fr194,fr44,fr6,fr185,fr8,fr121,fr203,fr205,fr65,fr30,fr249,fr12,fr29,fr333,fr334],[6,31728412,383718906,179998506,117629592,5261196,29992113504,7886496,3913062,95456949,(-213042909),(-198879736),2258106,36669081,788250,1504638,43632,104951959]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr69,fr338],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr77,fr340],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr85,fr343],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr93,fr346],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr98,fr349],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr103,fr352],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr108,fr355],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr113,fr358],[8,247885236,6666628,7014928,39989484672,10515328,5217416,5579489,34228530,3010808,(-11412544),1051000,2006184,38245962,610300,210199716,66669898,33276773]⟩,⟨[fr286,fr34,fr5,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr373,fr143],[4,16628992,127275932,3507464,19994742336,5257664,2608708,24428102,37095360,1505404,(-7372929),525500,1003092,20789638,3638464,115099800,11647810,58176]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr139,fr374],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr134,fr375],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr129,fr376],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr124,fr377],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr286,fr5,fr36,fr6,fr185,fr8,fr121,fr205,fr65,fr30,fr249,fr12,fr29,fr329,fr330,fr46,fr118,fr378],[4,123942618,3333314,3507464,19994742336,5257664,2608708,19428131,17114265,1505404,(-5706272),525500,1003092,19122981,305150,105099858,33334949,33276773]⟩,⟨[fr286,fr34,fr194,fr5,fr6,fr185,fr121,fr15,fr205,fr229,fr65,fr30,fr249,fr12,fr29,fr186,fr235,fr187],[4,14764092,28798984,127275932,3507464,20000000000,2608708,58176,12780292,36075912,37095360,1505404,(-7372929),525500,1003092,(-54364368),12780292,10515328]⟩,⟨[fr286,fr3,fr6,fr185,fr8,fr121,fr15,fr234,fr203,fr205,fr65,fr30,fr249,fr12,fr29,fr236,fr46,fr298],[36,612152512,31567176,179952681024,47318976,23478372,523584,83476644,94637952,155791980,81490368,13548636,(-19037385),4729500,9027828,15079256,705171824,956207484]⟩,⟨[fr286,fr193,fr194,fr5,fr36,fr6,fr185,fr8,fr121,fr15,fr59,fr205,fr65,fr30,fr249,fr12,fr29,fr241],[4,293305968,66858696,57389072,69886860,3507464,19994742336,5257664,2608708,58176,65638096,(-80402188),(-149269600),1505404,27570501,525500,1003092,80402188]⟩,⟨[fr286,fr18,fr19,fr34,fr194,fr5,fr36,fr6,fr7,fr8,fr121,fr15,fr234,fr203,fr205,fr229,fr68,fr30],[14,1839250,3510822,7633974,127978628,359793594,17548838,12276124,139963196352,70000000000,1336230,10442040,9978683,34061665,(-4125616),20290821,7794248,5268914]⟩]
private theorem frk17:FQ.allOk 17 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr160,fr12,fr29,fr161,fr162,fr163],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,14653739,37728696,14444936,1105220,2372650,8454787,3061880,8454787]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr160,fr168,fr169,fr170,fr171,fr163],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,26091442,37728696,14444936,2372650,6082137,1105220,3061880,8454787]⟩,⟨[fr33,fr1,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr15,fr37,fr160,fr173,fr168,fr174,fr175,fr163],[10,5448550,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,35318705,37728696,14444936,1105220,2372650,4976917,3061880,8454787]⟩,⟨[fr33,fr34,fr3,fr5,fr36,fr6,fr7,fr8,fr25,fr39,fr121,fr15,fr160,fr29,fr173,fr168,fr189,fr190,fr163],[10,31064390,53278852,126684450,30073300,7469440,100112144542,50000000000,33807158,33819148,5448550,70078505,14444936,1146843,1105220,1225807,43177246,3061880,8454787]⟩,⟨[fr286,fr1,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr164,fr12,fr29,fr161,fr162,fr163],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,34862869,90086956,68996892,2627500,5015460,20100547,7527020,20100547]⟩,⟨[fr286,fr1,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr164,fr168,fr169,fr170,fr171,fr163],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,62667882,90086956,68996892,5015460,15085087,2627500,7527020,20100547]⟩,⟨[fr286,fr1,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr15,fr37,fr164,fr173,fr168,fr174,fr175,fr163],[20,13043540,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,85217895,90086956,68996892,2627500,5015460,12457587,7527020,20100547]⟩,⟨[fr286,fr34,fr193,fr194,fr44,fr5,fr36,fr6,fr7,fr8,fr121,fr15,fr164,fr29,fr173,fr168,fr189,fr190,fr163],[20,73820460,19290456,180070832,80402188,528151924,108227736,17537320,199947423360,100000000000,13043540,168101445,68996892,2596453,2627500,2419007,103130496,7527020,20100547]⟩,⟨[fr286,fr1,fr18,fr34,fr193,fr194,fr6,fr7,fr8,fr325,fr326,fr203,fr205,fr61,fr228,fr13,fr17,fr327,fr60],[2,1304354,262750,80544110,127906302,59999502,1753732,19994742336,10000000000,39209864,39209864,31818983,(-71028847),(-30004905),12223027,501546,752702,104981047,31372980]⟩,⟨[fr286,fr1,fr18,fr19,fr34,fr5,fr6,fr185,fr8,fr325,fr326,fr15,fr234,fr205,fr61,fr232,fr24,fr236,fr46],[4,2608708,525500,1003092,66981546,127275932,3507464,19994742336,5257664,5257664,5257664,342327,18037956,48856204,39704068,7372929,1505404,23418470,142156734]⟩]
private theorem frk18:FQ.allOk 18 frc18=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stP128high0x64 {P:ℤ} (hp0:128≤P):Rules53 .p P ⟨31351801,15676026,-24569925,6014660,6270902,-3106489,-3958896,0,544855,50,0,5000000000,-2990960,746944,110522,237265,306188⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz kz z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz kz z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut hmin ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz un ut uv hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi un ut uv hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz un ut uv hmin ez kz kwz z0x0 z0x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg z0x0 z0x1 z0x2 d0x0
   ·rcases step53 r (129) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut hmin her z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 hmin hg z0x0 d0x0 d1x0 d2x1 d2x3
    ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitMultiple53 hwke (by decide) (96) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 hmin z0x0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 z0x2 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 z0x2 d0x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin z0x0 z0x1 z0x2 d0x0 d3x0 d3x1
     ·rcases step53 r (145) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 hg z0x0 d0x0 d2x0 d3x0 d4x1 d4x3
      ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitMultiple53 hwke (by decide) (108) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.he.2 z0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 4 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d2x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d2x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d2x0 d5x0 d5x1
       ·rcases step53 r (161) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 hg z0x0 d0x0 d4x0 d5x0 d6x1 d6x3
        ·rcases splitMultiple53 h.hd (by decide) (10) with d6x0|d6x0
         ·rcases h.bucket hg with d7x0|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩|⟨d7x0,d7x1⟩
          ·rcases splitMultiple53 hwke (by decide) (120) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 2 h.q.he.2 z0x0 d4x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 5 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d4x0 d7x0 d7x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d4x0 d7x0 d7x1
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d4x0 d7x0 d7x1
         ·rcases step53 r (177) with d7x0|d7x0
          ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 hg z0x0 d0x0 d6x0 d7x0 d8x1 d8x3
          ·rcases splitMultiple53 h.hd (by decide) (11) with d8x0|d8x0
           ·rcases h.bucket hg with d9x0|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩|⟨d9x0,d9x1⟩
            ·rcases splitMultiple53 hwke (by decide) (132) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 3 h.q.he.2 z0x0 d6x0 d7x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut uv ie z0x0 z0x1 z0x2 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d6x0 d9x0 d9x1
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d6x0 d9x0 d9x1
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d6x0 d9x0 d9x1
           ·rcases step53 r (193) with d9x0|d9x0
            ·rcases h.vCases with d10x0|⟨d10x0,d10x1,d10x2,d10x3,d10x4,d10x5⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d8x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 hg z0x0 d0x0 d8x0 d9x0 d10x1 d10x3
            ·rcases splitMultiple53 h.hd (by decide) (12) with d10x0|d10x0
             ·rcases h.bucket hg with d11x0|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩|⟨d11x0,d11x1⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d9x0 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d8x0 d11x0 d11x1
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 20 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d8x0 d11x0 d11x1
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d8x0 d11x0 d11x1
             ·rcases step53 r (209) with d11x0|d11x0
              ·rcases h.vCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4,d12x5⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 22 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d10x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 hg z0x0 d0x0 d10x0 d11x0 d12x1 d12x3
              ·rcases splitMultiple53 h.hd (by decide) (13) with d12x0|d12x0
               ·rcases h.bucket hg with d13x0|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩|⟨d13x0,d13x1⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d11x0 d12x0 d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 23 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d10x0 d13x0 d13x1
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 24 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d10x0 d13x0 d13x1
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 25 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d10x0 d13x0 d13x1
               ·rcases step53 r (225) with d13x0|d13x0
                ·rcases h.vCases with d14x0|⟨d14x0,d14x1,d14x2,d14x3,d14x4,d14x5⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d12x0 d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 6 hg z0x0 d0x0 d12x0 d13x0 d14x1 d14x3
                ·rcases splitMultiple53 h.hd (by decide) (14) with d14x0|d14x0
                 ·rcases h.bucket hg with d15x0|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩|⟨d15x0,d15x1⟩
                  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d13x0 d14x0 d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 27 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d12x0 d15x0 d15x1
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 28 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d12x0 d15x0 d15x1
                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 29 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d12x0 d15x0 d15x1
                 ·rcases step53 r (241) with d15x0|d15x0
                  ·rcases h.vCases with d16x0|⟨d16x0,d16x1,d16x2,d16x3,d16x4,d16x5⟩
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d14x0 d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 7 hg z0x0 d0x0 d14x0 d15x0 d16x1 d16x3
                  ·rcases splitMultiple53 h.hd (by decide) (15) with d16x0|d16x0
                   ·rcases h.bucket hg with d17x0|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩|⟨d17x0,d17x1⟩
                    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d15x0 d16x0 d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 31 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d14x0 d17x0 d17x1
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d14x0 d17x0 d17x1
                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d14x0 d17x0 d17x1
                   ·rcases step53 r (257) with d17x0|d17x0
                    ·rcases h.vCases with d18x0|⟨d18x0,d18x1,d18x2,d18x3,d18x4,d18x5⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d16x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 8 hg z0x0 d0x0 d16x0 d17x0 d18x1 d18x3
                    ·rcases splitMultiple53 h.hd (by decide) (16) with d18x0|d18x0
                     ·rcases h.bucket hg with d19x0|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩|⟨d19x0,d19x1⟩
                      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 z0x2 d17x0 d18x0 d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d16x0 d19x0 d19x1
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d16x0 d19x0 d19x1
                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av z0x0 z0x1 z0x2 d0x0 d16x0 d19x0 d19x1
                     ·rcases step53 r (273) with d19x0|d19x0
                      ·rcases h.vCases with d20x0|⟨d20x0,d20x1,d20x2,d20x3,d20x4,d20x5⟩
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d18x0 d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 9 hg z0x0 d0x0 d18x0 d19x0 d20x1 d20x3
                      ·rcases splitMultiple53 h.hd (by decide) (17) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d19x0 d20x0
                       ·rcases step53 r (289) with d21x0|d21x0
                        ·rcases h.vCases with d22x0|⟨d22x0,d22x1,d22x2,d22x3,d22x4,d22x5⟩
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d20x0 d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 10 hg z0x0 d0x0 d20x0 d21x0 d22x1 d22x3
                        ·rcases splitMultiple53 h.hd (by decide) (18) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d21x0 d22x0
                         ·rcases step53 r (305) with d23x0|d23x0
                          ·rcases h.vCases with d24x0|⟨d24x0,d24x1,d24x2,d24x3,d24x4,d24x5⟩
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d22x0 d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 11 hg z0x0 d0x0 d22x0 d23x0 d24x1 d24x3
                          ·rcases splitMultiple53 h.hd (by decide) (19) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d23x0 d24x0
                           ·rcases step53 r (321) with d25x0|d25x0
                            ·rcases h.vCases with d26x0|⟨d26x0,d26x1,d26x2,d26x3,d26x4,d26x5⟩
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz un ut her z0x0 z0x1 z0x2 d0x0 d24x0 d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 12 hg z0x0 d0x0 d24x0 d25x0 d26x1 d26x3
                            ·rcases splitMultiple53 h.hd (by decide) (20) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d25x0 d26x0
                             ·rcases step53 r (337) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d26x0 d27x0
                              ·rcases splitMultiple53 h.hd (by decide) (21) with d28x0|d28x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d27x0 d28x0
                               ·rcases step53 r (353) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d28x0 d29x0
                                ·rcases splitMultiple53 h.hd (by decide) (22) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d29x0 d30x0
                                 ·rcases step53 r (369) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d30x0 d31x0
                                  ·rcases splitMultiple53 h.hd (by decide) (23) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d31x0 d32x0
                                   ·rcases step53 r (385) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.so h.cz un ut av hg her z0x0 z0x1 z0x2 d0x0 d32x0 d33x0
                                    ·rcases splitMultiple53 h.hd (by decide) (24) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 21 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d33x0 d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg z0x0 z0x1 z0x2 d0x0 d34x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg hs lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hmin hg hk lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 13 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hmin hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 14 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pole.1 hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 3 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 26 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hmin hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg high.eq wax0 wax1
   ·rcases splitMultiple53 hgap (by decide) (12) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 29 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hmin hg ie high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut av la high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
     ·rcases splitMultiple53 hgre (by decide) (-30) with d2x0|d2x0
      ·rcases splitMultiple53 hrp (by decide) (-15) with d3x0|d3x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 13 high.eq g0x0 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 hgre (by decide) (-33) with d5x0|d5x0
         ·rcases splitMultiple53 hkpe (by decide) (25) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 31 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut ie high.eq g0x0 wax0 wax1 wax2 wax3 d4x0 d5x0 d6x0
          ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax1 wax2 wax3 d6x0 d7x0
           ·rcases splitMultiple53 hgap (by decide) (17) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie high.eq wax0 wax1 wax2 wax3 d7x0 d8x0
            ·rcases splitMultiple53 hkpe (by decide) (28) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.hi h.bi h.cz un ut av hg ie la high.eq wax0 wax1 wax2 wax3 d8x0 d9x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 14 h.q.he.2 wax0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie la high.eq wax0 wax1 wax2 wax3 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 wax3 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 15 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut uv hg ie wax0 wax1 wax2 wax3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 wax3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin hg high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv hmin high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq high.w2 g0x0 wax0 wax1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hmin high.eq high.w2 g0x0 wax0 wax1 d1x0 d1x1 d1x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 16 ie high.w2 d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 16 ie high.w2 d0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hmin high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin high.eq g0x0 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hi h.bi h.so h.cz un ut cm hmin lm la high.eq high.w2 g0x0 y d0x1 d0x2 d1x0
    ·rcases splitMultiple53 hgap (by decide) (63) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0 d3x0
      ·rcases splitMultiple53 hgap (by decide) (71) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d4x0 d5x0
        ·rcases splitMultiple53 hgap (by decide) (79) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d6x0 d7x0
          ·rcases splitMultiple53 hgap (by decide) (87) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (95) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hi h.bi h.cz h.pay.pole.1 cm ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 cm high.eq high.w2 g0x0 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d11x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hmin high.eq high.w2 g0x1 y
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ h.q.hc h.q.hv.2 h.q.hr h.bi h.so h.cz re un ezr z0x0 z0x1 z0x2 z0x3 d0x0
   ·rcases step53 k (-1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.q.hc h.q.hr h.bi h.cz h.pay.pole.1 re ut erz z0x0 z0x1 z0x2 z0x3 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 z0x2 z0x3 d0x1 d2x0 d2x1 d2x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut erz z0x0 z0x1 z0x2 z0x3 d0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut hmin ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz un ut hmin erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut hmin ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz un ut hmin ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.so un ut hmin ez kz kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hv.1 hmin ez kwz z0x0 d0x0
   ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.so h.cz un ut kz z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hK h.bi h.cz un ut ez kz kwz z0x0 z0x1 d1x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so h.cz un ut uv hmin hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 24 ζ h.q.hc h.q.hX h.bi h.cz un ut hmin ie ef her hw z0x0 z0x1 z0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin z0x0 z0x1 z0x2 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (129) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 17 hmin hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d3x0|d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hwke (by decide) (96) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 hmin z0x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 25 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 29 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d4x0 d4x1
      ·rcases step53 r (145) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 18 hg z0x0 d0x0 d1x1 d1x3 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
        ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
         ·rcases splitMultiple53 hwke (by decide) (108) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.he.2 z0x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 26 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 30 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 31 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d6x0 d6x1
        ·rcases step53 r (161) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 19 hg z0x0 d0x0 d1x1 d1x3 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (10) with d7x0|d7x0
          ·rcases h.bucket hg with d8x0|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩|⟨d8x0,d8x1⟩
           ·rcases splitMultiple53 hwke (by decide) (120) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 2 h.q.he.2 z0x0 d5x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 27 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 1 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 2 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 3 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d5x0 d8x0 d8x1
          ·rcases step53 r (177) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 20 hg z0x0 d0x0 d1x1 d1x3 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (11) with d9x0|d9x0
            ·rcases h.bucket hg with d10x0|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩|⟨d10x0,d10x1⟩
             ·rcases splitMultiple53 hwke (by decide) (132) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 3 h.q.he.2 z0x0 d7x0 d8x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 28 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ie z0x0 z0x1 z0x2 d1x0 d1x5 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 4 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 5 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 6 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d7x0 d10x0 d10x1
            ·rcases step53 r (193) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 21 hg z0x0 d0x0 d1x1 d1x3 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (12) with d11x0|d11x0
              ·rcases h.bucket hg with d12x0|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩|⟨d12x0,d12x1⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d10x0 d11x0 d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 7 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 8 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 9 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d9x0 d12x0 d12x1
              ·rcases step53 r (209) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 22 hg z0x0 d0x0 d1x1 d1x3 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (13) with d13x0|d13x0
                ·rcases h.bucket hg with d14x0|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩|⟨d14x0,d14x1⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d12x0 d13x0 d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 10 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 11 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 12 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d11x0 d14x0 d14x1
                ·rcases step53 r (225) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 23 hg z0x0 d0x0 d1x1 d1x3 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (14) with d15x0|d15x0
                  ·rcases h.bucket hg with d16x0|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩|⟨d16x0,d16x1⟩
                   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d14x0 d15x0 d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 13 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 14 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 15 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d13x0 d16x0 d16x1
                  ·rcases step53 r (241) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 24 hg z0x0 d0x0 d1x1 d1x3 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (15) with d17x0|d17x0
                    ·rcases h.bucket hg with d18x0|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩|⟨d18x0,d18x1⟩
                     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d16x0 d17x0 d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 16 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 17 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 18 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d15x0 d18x0 d18x1
                    ·rcases step53 r (257) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 25 hg z0x0 d0x0 d1x1 d1x3 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (16) with d19x0|d19x0
                      ·rcases h.bucket hg with d20x0|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩|⟨d20x0,d20x1⟩
                       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d18x0 d19x0 d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 19 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 20 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 21 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d17x0 d20x0 d20x1
                      ·rcases step53 r (273) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 26 hg z0x0 d0x0 d1x1 d1x3 d19x0 d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (17) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 22 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d20x0 d21x0
                        ·rcases step53 r (289) with d22x0|d22x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 27 hg z0x0 d0x0 d1x1 d1x3 d21x0 d22x0
                         ·rcases splitMultiple53 h.hd (by decide) (18) with d23x0|d23x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 23 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d22x0 d23x0
                          ·rcases step53 r (305) with d24x0|d24x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 28 hg z0x0 d0x0 d1x1 d1x3 d23x0 d24x0
                           ·rcases splitMultiple53 h.hd (by decide) (19) with d25x0|d25x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 24 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d24x0 d25x0
                            ·rcases step53 r (321) with d26x0|d26x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 29 hg z0x0 d0x0 d1x1 d1x3 d25x0 d26x0
                             ·rcases splitMultiple53 h.hd (by decide) (20) with d27x0|d27x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 25 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d26x0 d27x0
                              ·rcases step53 r (337) with d28x0|d28x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 30 hg z0x0 d0x0 d1x1 d1x3 d27x0 d28x0
                               ·rcases splitMultiple53 h.hd (by decide) (21) with d29x0|d29x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 26 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d28x0 d29x0
                                ·rcases step53 r (353) with d30x0|d30x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 31 hg z0x0 d0x0 d1x1 d1x3 d29x0 d30x0
                                 ·rcases splitMultiple53 h.hd (by decide) (22) with d31x0|d31x0
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 27 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d30x0 d31x0
                                  ·rcases step53 r (369) with d32x0|d32x0
                                   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 hg z0x0 d0x0 d1x1 d1x3 d31x0 d32x0
                                   ·rcases splitMultiple53 h.hd (by decide) (23) with d33x0|d33x0
                                    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 28 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d32x0 d33x0
                                    ·rcases step53 r (385) with d34x0|d34x0
                                     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 hg z0x0 d0x0 d1x1 d1x3 d33x0 d34x0
                                     ·rcases splitMultiple53 h.hd (by decide) (24) with d35x0|d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 29 ζ h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 cm z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d34x0 d35x0
                                      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hg z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d35x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm hmin ef gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs hL xmu wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk xmu wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut hmin hg hk lmu xmu wax0 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 1 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut hmin hg hk hs lmu xmu wax0 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (1) with d1x0|d1x0
     ·rcases step53 e (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hr h.bi h.cz un ut uk hmin ie hs g0x0 wax0 wax1 wax2 d0x0 d2x0
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.hi h.so h.cz re un ut hmin hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.bi h.cz re un ut hmin hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hk g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 hmin ie hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 7 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz un ut cm hmin hk hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 2 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz re un ut cm hmin hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hmin hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hmin hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie la high.eq wax0 wax1
   ·rcases splitMultiple53 hgre (by decide) (-25) with d0x0|d0x0
    ·rcases splitMultiple53 hgap (by decide) (13) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hmin hg ie high.eq wax0 wax1 wax2 wax3 d1x0 d2x0
      ·rcases splitMultiple53 hgap (by decide) (12) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 6 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 hmin ie high.eq g0x0 wax0 wax1 wax2 wax3 d2x0 d2x1 d2x5 d3x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 7 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d2x1 d2x5 d4x0
     ·rcases splitMultiple53 h.hd (by decide) (8) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 high.eq g0x0 d0x0 d1x0 d2x0
      ·rcases splitMultiple53 hgre (by decide) (-28) with d3x0|d3x0
       ·rcases splitMultiple53 hkpe (by decide) (22) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 8 ζ h.q.hc h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d2x0 d3x0 d4x0
        ·rcases splitMultiple53 h.hd (by decide) (9) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut uv high.eq g0x0 wax0 wax1 wax2 wax3 d4x0 d5x0
         ·rcases splitMultiple53 hgap (by decide) (16) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 10 ζ h.q.hc h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d5x0 d6x0
          ·rcases splitMultiple53 hkpe (by decide) (25) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d6x0 d7x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 wax0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 wax3 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d2x0 d3x0
    ·rcases splitMultiple53 hrp (by decide) (-14) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 hmin hg high.eq d0x0 d1x0
   ·rcases splitMultiple53 hrp (by decide) (-20) with d0x0|d0x0
    ·rcases splitMultiple53 h.hd (by decide) (8) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.cz un ut yn ya la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.so h.cz un ut uv hmin hg ie wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz uv hmin lm high.eq high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin high.eq high.w2 g0x0 wax0 wax1 d0x1 d0x2
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pole.1 ut yn ya hmin lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 ut hmin ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 19 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 20 ζ h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut hmin ie la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv hmin high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 21 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.so h.cz un ut cm hmin ie la high.eq g0x0 y d0x0
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 22 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz av cm hmin la high.eq g0x0 y d0x0 d0x1 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitMultiple53 hgap (by decide) (64) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 23 ζ h.bi h.so h.cz h.pay.pole.1 ut cm hmin high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d3x0
      ·rcases splitMultiple53 htri (by decide) (-1) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 24 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pole.1 ut cm la high.eq g0x0 y d0x0 d0x1 d0x2 d3x0 d4x0
       ·rcases splitMultiple53 h.hd (by decide) (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.2 high.eq g0x0 d3x0 d4x0 d5x0
        ·rcases splitMultiple53 hgap (by decide) (72) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 25 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d5x0 d6x0
         ·rcases splitMultiple53 h.hd (by decide) (9) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.he.2 high.eq g0x0 d4x0 d6x0 d7x0
          ·rcases splitMultiple53 hgap (by decide) (80) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 26 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d7x0 d8x0
           ·rcases splitMultiple53 h.hd (by decide) (10) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.2 high.eq g0x0 d4x0 d8x0 d9x0
            ·rcases splitMultiple53 hgap (by decide) (88) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 27 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d9x0 d10x0
             ·rcases splitMultiple53 h.hd (by decide) (11) with d11x0|d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.he.2 high.eq g0x0 d4x0 d10x0 d11x0
              ·rcases splitMultiple53 hgap (by decide) (96) with d12x0|d12x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 28 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d11x0 d12x0
               ·rcases splitMultiple53 h.hd (by decide) (12) with d13x0|d13x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 9 h.q.he.2 high.eq g0x0 d4x0 d12x0 d13x0
                ·rcases splitMultiple53 hgap (by decide) (104) with d14x0|d14x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 29 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d13x0 d14x0
                 ·rcases splitMultiple53 h.hd (by decide) (13) with d15x0|d15x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 h.q.he.2 high.eq g0x0 d4x0 d14x0 d15x0
                  ·rcases splitMultiple53 hgap (by decide) (112) with d16x0|d16x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 30 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d15x0 d16x0
                   ·rcases splitMultiple53 h.hd (by decide) (14) with d17x0|d17x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 11 h.q.he.2 high.eq g0x0 d4x0 d16x0 d17x0
                    ·rcases splitMultiple53 hgap (by decide) (120) with d18x0|d18x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk16 31 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d17x0 d18x0
                     ·rcases splitMultiple53 h.hd (by decide) (15) with d19x0|d19x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 12 h.q.he.2 high.eq g0x0 d4x0 d18x0 d19x0
                      ·rcases splitMultiple53 hgap (by decide) (128) with d20x0|d20x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 0 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d19x0 d20x0
                       ·rcases splitMultiple53 h.hd (by decide) (16) with d21x0|d21x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 13 h.q.he.2 high.eq g0x0 d4x0 d20x0 d21x0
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
                                  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 1 ζ h.q.he.2 h.bi h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d4x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 2 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d29x0 d30x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 3 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d27x0 d28x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 4 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d25x0 d26x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 5 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d23x0 d24x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 6 ζ h.bi h.so h.cz h.pay.pole.1 ut cm high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d1x2 d2x0 d21x0 d22x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 7 ζ h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 cm hmin high.eq high.w2 g0x0 y d0x0 d0x1 d0x2 d2x0 d2x1 d2x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 8 ζ h.q.hi h.cz h.pay.pole.1 ut cm hmin lm la high.eq g0x0 y d0x0 d0x1 d0x2 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 5 h.q.he.2 h.bi d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 15 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pole.1 ut cm hmin ie high.eq g0x0 y d0x0 d0x1 d0x2 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz un ut uv cm hmin high.w2 high.w5 g0x0 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz un ut cm hmin lm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
