import ProximityPrize.SubmissionBinaryLower.TThird60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 0))
private noncomputable def fr2:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr5:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 3)) (.v 4)) (.k 1))
private noncomputable def fr8:FQ.R:=.lt (.sub (.v 0) (.v 1)) (.k 1)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 73 (.v 0)) (.mul 68 (.v 1))) (.mul (-127) (.v 2))) (.mul (-61) (.v 3))) (.mul (-10) (.v 4))) (.mul 248 (.v 5))) (.mul (-66) (.v 6))) (.mul (-168) (.v 7))) (.mul 1 (.mul 2 (.v 8)))) (.mul 12 (.mul 2 (.v 9)))) (.mul 24 (.v 10))))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 11))))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 12) (.v 13))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.k 2) (.v 10))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.add (.v 0) (.v 5))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 3)) (.mul 4 (.v 7))) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr21:FQ.R:=.lt (.sub (.v 12) (.v 13)) (.k 0)
private noncomputable def fr22:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 11)))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr26:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.v 6) (.v 5))
private noncomputable def fr29:FQ.R:=.lt (.sub (.v 3) (.v 4)) (.k 0)
private noncomputable def fr30:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 1)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 11) (.v 12))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.v 3))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr38:FQ.R:=.lt (.sub (.v 11) (.v 12)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 11) (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr40:FQ.R:=.lt (.v 13) (.k 0)
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.v 3) (.v 0))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 12) (.v 13))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr46:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def fr51:FQ.R:=.lt (.sub (.v 12) (.v 13)) (.k 1)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr54:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def fr56:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6)))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 7)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 4 (.v 9))) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr63:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def fr64:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def fr65:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def fr66:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr67:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr68:FQ.R:=.le (.k 1) (.sub (.v 12) (.v 13))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 11) (.v 12))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr70:FQ.R:=.le (.k 1) (.sub (.v 11) (.v 12))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 12) (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr73:FQ.R:=.lt (.v 14) (.k 0)
private noncomputable def fr74:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 3) (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fr75:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 0) (.v 1))) (.mul 4 (.v 3)))
private noncomputable def fr77:FQ.R:=.lt (.v 3) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 12) (.v 13)) (.mul 4 (.v 14))) (.k 1))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 12)) (.mul 4 (.v 13))) (.k 1))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.sub (.v 12) (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.add (.v 10) (.k 0))
private noncomputable def fr83:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.mul 4 (.v 1))) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr85:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def fr86:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 8))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 8))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 3))
private noncomputable def fr93:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def fr94:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 12))))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 13))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 13)) (.v 1))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.v 5)) (.v 3))
private noncomputable def fr98:FQ.R:=.le (.k 4) (.v 11)
private noncomputable def fr99:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 11)))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 12)) (.v 1))
private noncomputable def fr103:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fr104:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 12)))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.k 2)) (.v 13))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.v 3))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 13)) (.v 11)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.mul 2 (.v 8)))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.k 2)) (.v 12))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.v 11)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.k 2)) (.v 11))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 11))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 11)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 4)) (.v 3)) (.mul 2 (.v 5)))
private noncomputable def fr118:FQ.R:=.lt (.v 5) (.k 4)
private noncomputable def fr119:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 3))
private noncomputable def fr120:FQ.R:=.lt (.v 8) (.k 4)
private noncomputable def fr121:FQ.R:=.le (.k 4) (.v 8)
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 12)))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 13)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr124:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fr125:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 12)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr126:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def fr127:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 13)) (.mul 4 (.v 14)))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 11)) (.v 1))
private noncomputable def fr131:FQ.R:=.lt (.v 14) (.k 1)
private noncomputable def fr132:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.mul 4 (.v 6))) (.k 1))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 8))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 7))) (.v 0)) (.v 4))
private noncomputable def fr137:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def fr138:FQ.R:=.lt (.v 3) (.k 6)
private noncomputable def fr139:FQ.R:=.lt (.v 5) (.k 11)
private noncomputable def fr140:FQ.R:=.lt (.v 2) (.k 6)
private noncomputable def fr141:FQ.R:=.le (.k 11) (.v 3)
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 5)) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr143:FQ.R:=.lt (.v 13) (.k 6)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 12)) (.v 13)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr146:FQ.R:=.lt (.v 0) (.k 6)
private noncomputable def fr147:FQ.R:=.le (.k 6) (.v 12)
private noncomputable def fr148:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 9))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 4))) (.v 0)) (.v 1))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 6)) (.mul 4 (.v 7))) (.v 5))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 6)) (.v 7))
private noncomputable def fr153:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def fr154:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def fr155:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 1))) (.k 1))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.v 5)) (.v 0)) (.v 6)))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.mul 4 (.v 7))) (.k 2))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 0)) (.v 8)) (.mul 4 (.v 9))) (.v 6))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 9))
private noncomputable def fr161:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def fr162:FQ.R:=.lt (.v 5) (.k 6)
private noncomputable def fr163:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def fr164:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 14)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.mul 4 (.v 15))) (.k 2))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr167:FQ.R:=.le (.k 1) (.v 15)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 1)) (.v 0))
private noncomputable def fr169:FQ.R:=.le (.k 6) (.v 0)
private noncomputable def fr170:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def fr171:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 13))))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 14))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 11)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1)))
private noncomputable def fr176:FQ.R:=.lt (.v 16) (.k 3)
private noncomputable def fr177:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def fr178:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 8 (.v 1))))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def fr180:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 2))) (.k 2))
private noncomputable def fr183:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def fr184:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 13)))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr187:FQ.R:=.lt (.v 15) (.k 3)
private noncomputable def fr188:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fr189:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 15)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.sub (.v 14) (.mul 2 (.v 16)))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 13)) (.v 1)))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 5))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr195:FQ.R:=.le (.k 3) (.v 11)
private noncomputable def fr196:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr197:FQ.R:=.lt (.v 0) (.k 7)
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr199:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr200:FQ.R:=.le (.k 7) (.v 0)
private noncomputable def fr201:FQ.R:=.lt (.v 1) (.k 7)
private noncomputable def fr202:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 11))))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 12)) (.v 1)))
private noncomputable def fr204:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def fr205:FQ.R:=.le (.k 7) (.v 1)
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.v 13) (.mul 2 (.v 15)))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 8 (.v 1)))
private noncomputable def fr209:FQ.R:=.lt (.v 0) (.k 10)
private noncomputable def fr210:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr211:FQ.R:=.le (.k 10) (.v 0)
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 8 (.v 2)))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 0)) (.v 4))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.mul 4 (.v 6))) (.v 3))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 6))
private noncomputable def fr216:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def fr217:FQ.R:=.lt (.v 4) (.k 11)
private noncomputable def fr218:FQ.R:=.le (.k 11) (.v 1)
private noncomputable def fr219:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.sub (.v 5) (.mul 8 (.v 6)))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 7)) (.v 1)) (.v 8)) (.v 2)) (.v 9))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 7)) (.mul 2 (.v 10)))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 9) (.mul 2 (.v 5))) (.v 0)) (.v 2))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr225:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fr226:FQ.R:=.le (.k 10) (.v 8)
private noncomputable def fr227:FQ.R:=.lt (.v 10) (.k 5)
private noncomputable def fr228:FQ.R:=.lt (.v 4) (.k 6)
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13)))
private noncomputable def fr230:FQ.R:=.lt (.v 15) (.k 5)
private noncomputable def fr231:FQ.R:=.le (.k 6) (.v 13)
private noncomputable def fr232:FQ.R:=.le (.k 11) (.v 0)
private noncomputable def fr233:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def fr234:FQ.R:=.lt (.v 15) (.k 6)
private noncomputable def fr235:FQ.R:=.le (.k 6) (.v 15)
private noncomputable def fr236:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 1)) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 5)))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.mul 4 (.v 7))) (.mul 3 (.v 8))) (.v 6))
private noncomputable def fr240:FQ.R:=.le (.k 5) (.v 5)
private noncomputable def fr241:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def fr242:FQ.R:=.lt (.v 2) (.k 11)
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 8 (.v 3)))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 1)) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 7) (.mul 2 (.v 2))) (.v 0)) (.v 6))
private noncomputable def fr246:FQ.R:=.le (.k 11) (.v 5)
private noncomputable def fr247:FQ.R:=.lt (.v 6) (.k 12)
private noncomputable def fr248:FQ.R:=.le (.k 12) (.v 0)
private noncomputable def fr249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 11)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr251:FQ.R:=.le (.k 5) (.v 14)
private noncomputable def fr252:FQ.R:=.lt (.v 13) (.k 11)
private noncomputable def fr253:FQ.R:=.lt (.v 4) (.k 18)
private noncomputable def fr254:FQ.R:=.le (.k 18) (.v 4)
private noncomputable def fr255:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)))
private noncomputable def fr256:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 0)) (.mul 4 (.v 5))) (.mul 2 (.v 7))) (.mul 5 (.v 8))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def fr257:FQ.R:=.le (.k 11) (.v 2)
private noncomputable def fr258:FQ.R:=.lt (.v 4) (.k 12)
private noncomputable def fr259:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 14)) (.mul 4 (.v 15)))
private noncomputable def fr260:FQ.R:=.lt (.v 13) (.k 3)
private noncomputable def fr261:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def fr262:FQ.R:=.le (.k 11) (.v 13)
private noncomputable def fr263:FQ.R:=.lt (.v 11) (.k 3)
private noncomputable def fr264:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr265:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.mul 4 (.v 14))) (.k 1))
private noncomputable def fr266:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr267:FQ.R:=.lt (.v 3) (.k 25)
private noncomputable def fr268:FQ.R:=.le (.k 25) (.v 3)
private noncomputable def fr269:FQ.R:=.lt (.v 3) (.k 31)
private noncomputable def fr270:FQ.R:=.le (.k 31) (.v 3)
private noncomputable def fr271:FQ.R:=.lt (.v 2) (.k 16)
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 5)))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 4))) (.v 0)) (.v 1))
private noncomputable def fr274:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 7))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def fr275:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr276:FQ.R:=.lt (.v 3) (.k 8)
private noncomputable def fr277:FQ.R:=.le (.k 16) (.v 0)
private noncomputable def fr278:FQ.R:=.lt (.v 13) (.k 4)
private noncomputable def fr279:FQ.R:=.lt (.v 15) (.k 4)
private noncomputable def fr280:FQ.R:=.lt (.v 12) (.k 4)
private noncomputable def fr281:FQ.R:=.lt (.v 14) (.k 4)
private noncomputable def fr282:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.mul 4 (.v 16))) (.k 1))
private noncomputable def fr283:FQ.R:=.le (.k 8) (.v 11)
private noncomputable def fr284:FQ.R:=.le (.k 4) (.v 16)
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 2))) (.v 0))
private noncomputable def fr286:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def fr287:FQ.R:=.le (.k 4) (.v 1)
private noncomputable def fr288:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 16 (.v 5)))
private noncomputable def fr289:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr290:FQ.R:=.lt (.v 3) (.k 11)
private noncomputable def fr291:FQ.R:=.le (.k 11) (.v 11)
private noncomputable def fr292:FQ.R:=.lt (.v 4) (.k 33)
private noncomputable def fr293:FQ.R:=.le (.k 33) (.v 0)
private noncomputable def fr294:FQ.R:=.lt (.v 1) (.k 5)
private noncomputable def fr295:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 1)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 6))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr296:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def fr297:FQ.R:=.le (.k 5) (.v 2)
private noncomputable def fr298:FQ.R:=.lt (.v 4) (.k 27)
private noncomputable def fr299:FQ.R:=.le (.k 5) (.v 12)
private noncomputable def fr300:FQ.R:=.lt (.v 0) (.k 27)
private noncomputable def fr301:FQ.R:=.lt (.v 3) (.k 53)
private noncomputable def fr302:FQ.R:=.le (.k 27) (.v 0)
private noncomputable def fr303:FQ.R:=.le (.k 53) (.v 3)
private noncomputable def fr304:FQ.R:=.lt (.v 13) (.k 27)
private noncomputable def fr305:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 3))) (.mul 2 (.v 6))) (.mul 5 (.v 7))) (.k 2)) (.mul 5 (.v 4)))
private noncomputable def fr306:FQ.R:=.le (.k 27) (.v 3)
private noncomputable def fr307:FQ.R:=.lt (.v 5) (.k 41)
private noncomputable def fr308:FQ.R:=.lt (.v 2) (.k 28)
private noncomputable def fr309:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 11)) (.v 1)))
private noncomputable def fr310:FQ.R:=.lt (.v 4) (.k 41)
private noncomputable def fr311:FQ.R:=.le (.k 28) (.v 0)
private noncomputable def fr312:FQ.R:=.le (.k 41) (.v 0)
private noncomputable def fr313:FQ.R:=.le (.k 6) (.v 5)
private noncomputable def fr314:FQ.R:=.lt (.v 3) (.k 16)
private noncomputable def fr315:FQ.R:=.le (.k 16) (.v 11)
private noncomputable def fr316:FQ.R:=.lt (.v 4) (.k 49)
private noncomputable def fr317:FQ.R:=.le (.k 49) (.v 0)
private noncomputable def fr318:FQ.R:=.le (.k 7) (.v 2)
private noncomputable def fr319:FQ.R:=.lt (.v 4) (.k 38)
private noncomputable def fr320:FQ.R:=.le (.k 38) (.v 0)
private noncomputable def fr321:FQ.R:=.lt (.v 2) (.k 19)
private noncomputable def fr322:FQ.R:=.le (.k 19) (.v 12)
private noncomputable def fr323:FQ.R:=.lt (.v 0) (.k 39)
private noncomputable def fr324:FQ.R:=.le (.k 19) (.v 11)
private noncomputable def fr325:FQ.R:=.le (.k 39) (.v 0)
private noncomputable def fr326:FQ.R:=.lt (.v 4) (.k 59)
private noncomputable def fr327:FQ.R:=.le (.k 59) (.v 0)
private noncomputable def fr328:FQ.R:=.lt (.v 1) (.k 8)
private noncomputable def fr329:FQ.R:=.le (.k 8) (.v 2)
private noncomputable def fr330:FQ.R:=.lt (.v 4) (.k 43)
private noncomputable def fr331:FQ.R:=.le (.k 43) (.v 1)
private noncomputable def fr332:FQ.R:=.lt (.v 11) (.k 9)
private noncomputable def fr333:FQ.R:=.le (.k 9) (.v 12)
private noncomputable def fr334:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 12)) (.v 1))
private noncomputable def fr335:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr336:FQ.R:=.le (.k 11) (.v 12)
private noncomputable def fr337:FQ.R:=.lt (.v 3) (.k 23)
private noncomputable def fr338:FQ.R:=.le (.k 23) (.v 3)
private noncomputable def fr339:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 7)) (.mul 4 (.v 8))) (.v 6))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 8))
private noncomputable def fr341:FQ.R:=.le (.k 8) (.v 12)
private noncomputable def fr342:FQ.R:=.lt (.v 0) (.k 17)
private noncomputable def fr343:FQ.R:=.le (.k 17) (.v 0)
private noncomputable def fr344:FQ.R:=.lt (.v 3) (.k 36)
private noncomputable def fr345:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 0)) (.v 3)) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr347:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 3)) (.v 4))
private noncomputable def fr348:FQ.R:=.le (.k 36) (.v 5)
private noncomputable def fr349:FQ.R:=.lt (.v 2) (.k 9)
private noncomputable def fr350:FQ.R:=.lt (.v 0) (.k 19)
private noncomputable def fr351:FQ.R:=.le (.k 19) (.v 0)
private noncomputable def fr352:FQ.R:=.lt (.v 3) (.k 40)
private noncomputable def fr353:FQ.R:=.le (.k 40) (.v 5)
private noncomputable def fr354:FQ.R:=.lt (.v 2) (.k 10)
private noncomputable def fr355:FQ.R:=.le (.k 10) (.v 12)
private noncomputable def fr356:FQ.R:=.lt (.v 0) (.k 21)
private noncomputable def fr357:FQ.R:=.le (.k 21) (.v 0)
private noncomputable def fr358:FQ.R:=.lt (.v 1) (.k 22)
private noncomputable def fr359:FQ.R:=.le (.k 22) (.v 0)
private noncomputable def fr360:FQ.R:=.le (.k 6) (.v 14)
private noncomputable def fr361:FQ.R:=.le (.k 0) (.add (.v 10) (.k 1))
private noncomputable def fr362:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 4 (.v 2)))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 6))) (.k 2)) (.mul 5 (.v 5)))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 12)) (.mul 2 (.v 14)))
private noncomputable def fr365:FQ.R:=.lt (.v 4) (.k 9)
private noncomputable def fr366:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fr367:FQ.R:=.le (.k 9) (.v 4)
private noncomputable def fr368:FQ.R:=.lt (.v 0) (.k 5)
private noncomputable def fr369:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 12))))
private noncomputable def fr370:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def fr371:FQ.R:=.lt (.v 12) (.k 3)
private noncomputable def fr372:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13))))
private noncomputable def fr374:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr375:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 16)) (.v 14))
private noncomputable def fr376:FQ.R:=.lt (.v 16) (.k 2)
private noncomputable def fr377:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr378:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 4 (.v 6)))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 8))) (.v 4))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.mul 4 (.v 8))) (.mul 3 (.v 7))) (.v 5))
private noncomputable def fr381:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def fr382:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul 2 (.v 9)))
private noncomputable def fr383:FQ.R:=.lt (.v 3) (.k 12)
private noncomputable def fr384:FQ.R:=.le (.k 12) (.v 3)
private noncomputable def fr385:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.mul 4 (.v 7))) (.k 2))
private noncomputable def fr387:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 0))) (.v 8)) (.v 5)))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr389:FQ.R:=.lt (.v 4) (.k 8)
private noncomputable def fr390:FQ.R:=.le (.k 7) (.v 5)
private noncomputable def fr391:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 15)) (.v 13))
private noncomputable def fr392:FQ.R:=.lt (.v 15) (.k 2)
private noncomputable def fr393:FQ.R:=.le (.k 8) (.v 0)
private noncomputable def fr394:FQ.R:=.lt (.v 1) (.k 4)
private noncomputable def fr395:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul 2 (.v 14)))
private noncomputable def fr396:FQ.R:=.le (.k 4) (.v 14)
private noncomputable def fr397:FQ.R:=.lt (.v 3) (.k 15)
private noncomputable def fr398:FQ.R:=.le (.k 15) (.v 3)
private noncomputable def fr399:FQ.R:=.le (.k 8) (.v 1)
private noncomputable def fr400:FQ.R:=.le (.k 4) (.v 15)
private noncomputable def fr401:FQ.R:=.lt (.v 0) (.k 11)
private noncomputable def fr402:FQ.R:=.lt (.v 3) (.k 22)
private noncomputable def fr403:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 2) (.mul 2 (.v 0))) (.v 3)) (.v 4))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr405:FQ.R:=.lt (.v 2) (.k 22)
private noncomputable def fr406:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 0)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 4))) (.k 2)) (.mul 5 (.v 5)))
private noncomputable def fr407:FQ.R:=.lt (.v 2) (.k 12)
private noncomputable def fr408:FQ.R:=.le (.k 22) (.v 5)
private noncomputable def fr409:FQ.R:=.lt (.v 14) (.k 3)
private noncomputable def fr410:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fr411:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 15)) (.mul 4 (.v 16)))
private noncomputable def fr412:FQ.R:=.lt (.v 1) (.k 12)
private noncomputable def fr413:FQ.R:=.le (.k 6) (.v 16)
private noncomputable def fr414:FQ.R:=.le (.k 6) (.v 11)
private noncomputable def fr415:FQ.R:=.lt (.v 0) (.k 16)
private noncomputable def fr416:FQ.R:=.lt (.v 14) (.k 16)
private noncomputable def fr417:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private noncomputable def fr419:FQ.R:=.lt (.v 13) (.k 16)
private noncomputable def fr420:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def fr421:FQ.R:=.le (.k 8) (.v 16)
private noncomputable def fr422:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 11)) (.v 12)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr424:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr425:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr426:FQ.R:=.le (.k 8) (.v 13)
private noncomputable def fr427:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 16 (.v 12)))
private noncomputable def fr428:FQ.R:=.lt (.v 12) (.k 5)
private noncomputable def fr429:FQ.R:=.le (.k 5) (.v 13)
private noncomputable def fr430:FQ.R:=.lt (.v 14) (.k 27)
private noncomputable def fr431:FQ.R:=.le (.k 27) (.v 12)
private noncomputable def fr432:FQ.R:=.lt (.v 0) (.k 28)
private noncomputable def fr433:FQ.R:=.lt (.v 3) (.k 64)
private noncomputable def fr434:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def fr435:FQ.R:=.lt (.v 12) (.k 16)
private noncomputable def fr436:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def fr437:FQ.R:=.lt (.v 4) (.k 50)
private noncomputable def fr438:FQ.R:=.le (.k 50) (.v 0)
private noncomputable def fr439:FQ.R:=.le (.k 7) (.v 13)
private noncomputable def fr440:FQ.R:=.lt (.v 12) (.k 19)
private noncomputable def fr441:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr53,fr54,fr55],[1,2,1]⟩,⟨[fr53,fr54,fr55],[1,2,1]⟩,⟨[fr53,fr54,fr55],[1,2,1]⟩,⟨[fr53,fr54,fr55],[1,2,1]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr155,fr156,fr65],[1,1,4]⟩,⟨[fr155,fr168],[1,1]⟩,⟨[fr178,fr179,fr180],[1,1,8]⟩,⟨[fr155,fr156,fr65],[1,1,4]⟩,⟨[fr155,fr168],[1,1]⟩,⟨[fr208,fr209,fr210],[1,1,8]⟩,⟨[fr178,fr211,fr180],[1,1,8]⟩,⟨[fr178,fr293,fr294],[1,1,8]⟩,⟨[fr178,fr312,fr170],[1,1,8]⟩,⟨[fr178,fr317,fr201],[1,1,8]⟩,⟨[fr178,fr327,fr328],[1,1,8]⟩,⟨[fr372,fr156,fr210],[1,1,2]⟩,⟨[fr372,fr385,fr65],[1,1,2]⟩,⟨[fr178,fr179,fr180],[1,1,8]⟩,⟨[fr372,fr156,fr210],[1,1,2]⟩,⟨[fr181,fr277,fr328],[1,1,2]⟩,⟨[fr178,fr312,fr170],[1,1,8]⟩,⟨[fr178,fr438,fr201],[1,1,8]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr3,fr4,fr0,fr5],[1,1,1,2]⟩,⟨[fr3,fr49,fr4,fr30],[1,1,1,2]⟩,⟨[fr3,fr49,fr4,fr30],[1,1,1,2]⟩,⟨[fr3,fr4,fr0,fr5],[1,1,1,2]⟩,⟨[fr3,fr49,fr4,fr30],[1,1,1,2]⟩,⟨[fr3,fr4,fr169,fr163],[1,1,1,2]⟩,⟨[fr181,fr182,fr46,fr183],[1,1,4,2]⟩,⟨[fr3,fr232,fr233,fr140],[1,1,1,2]⟩,⟨[fr3,fr4,fr248,fr140],[1,1,1,2]⟩,⟨[fr208,fr285,fr286,fr287],[1,1,16,8]⟩,⟨[fr3,fr4,fr320,fr321],[1,1,1,2]⟩,⟨[fr3,fr4,fr359,fr242],[1,1,1,2]⟩,⟨[fr181,fr362,fr46,fr180],[1,1,4,2]⟩,⟨[fr3,fr4,fr169,fr163],[1,1,1,2]⟩,⟨[fr181,fr362,fr46,fr180],[1,1,4,2]⟩,⟨[fr181,fr362,fr216,fr394],[1,1,4,2]⟩,⟨[fr3,fr4,fr248,fr140],[1,1,1,2]⟩,⟨[fr181,fr362,fr410,fr170],[1,1,4,2]⟩,⟨[fr3,fr4,fr248,fr140],[1,1,1,2]⟩,⟨[fr208,fr285,fr286,fr287],[1,1,16,8]⟩,⟨[fr3,fr4,fr359,fr242],[1,1,1,2]⟩]
private theorem frk1:FQ.allOk 3 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr57,fr76,fr62,fr77],[1,1,2,4]⟩,⟨[fr3,fr91,fr92,fr4,fr93],[1,1,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr6,fr7,fr8],[1,1,2]⟩,⟨[fr31,fr32,fr33],[1,1,2]⟩,⟨[fr0,fr37,fr84,fr85,fr30,fr86],[1,4,1,1,2,3]⟩,⟨[fr0,fr37,fr84,fr140,fr141,fr86],[1,4,1,2,1,3]⟩,⟨[fr0,fr37,fr84,fr86,fr270,fr271],[1,4,1,3,1,2]⟩,⟨[fr208,fr403,fr404,fr210,fr258,fr405],[2,1,1,16,1,1]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr3,fr91,fr117,fr4,fr86,fr118,fr30],[1,1,1,1,1,2,2]⟩,⟨[fr3,fr345,fr346,fr347,fr4,fr348,fr349],[2,1,5,1,2,1,4]⟩,⟨[fr3,fr345,fr346,fr347,fr4,fr353,fr354],[2,1,5,1,2,1,4]⟩,⟨[fr178,fr406,fr85,fr407,fr183,fr408,fr86],[4,1,2,4,32,5,5]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr3,fr27,fr28,fr4,fr29,fr30],[1,1,1,1,2,2]⟩,⟨[fr0,fr212,fr213,fr214,fr105,fr215,fr216,fr217],[1,2,1,1,5,1,16,3]⟩,⟨[fr0,fr212,fr213,fr295,fr66,fr296,fr297,fr298],[5,6,5,1,2,5,48,9]⟩,⟨[fr0,fr212,fr213,fr295,fr66,fr296,fr318,fr319],[5,6,5,1,2,5,48,9]⟩,⟨[fr0,fr212,fr213,fr295,fr66,fr296,fr329,fr330],[5,6,5,1,2,5,48,9]⟩,⟨[fr0,fr148,fr89,fr150,fr363,fr17,fr296,fr153],[5,9,6,5,1,7,5,18]⟩,⟨[fr0,fr212,fr213,fr214,fr105,fr215,fr216,fr217],[1,2,1,1,5,1,16,3]⟩,⟨[fr0,fr212,fr213,fr214,fr105,fr215,fr258,fr410],[1,2,1,1,5,1,3,16]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr27,fr74,fr28,fr4,fr75,fr30],[1,1,2,1,1,4,2]⟩,⟨[fr0,fr132,fr133,fr134,fr135,fr136,fr137,fr138,fr139],[1,1,2,2,1,1,8,1,2]⟩,⟨[fr0,fr148,fr149,fr150,fr151,fr25,fr152,fr17,fr153],[1,3,2,1,1,5,1,3,6]⟩,⟨[fr0,fr37,fr243,fr244,fr245,fr127,fr246,fr217,fr247],[1,1,2,1,1,16,1,2,2]⟩,⟨[fr0,fr148,fr272,fr273,fr274,fr17,fr261,fr275,fr276],[5,9,6,5,1,7,5,48,18]⟩,⟨[fr0,fr148,fr288,fr273,fr274,fr17,fr261,fr289,fr290],[5,9,6,5,1,7,5,96,18]⟩,⟨[fr236,fr238,fr305,fr137,fr261,fr306,fr302,fr307,fr308],[5,5,1,2,5,1,10,4,5]⟩,⟨[fr0,fr148,fr272,fr273,fr274,fr17,fr261,fr313,fr314],[5,9,6,5,1,7,5,48,18]⟩,⟨[fr0,fr148,fr149,fr150,fr151,fr25,fr152,fr17,fr153],[1,3,2,1,1,5,1,3,6]⟩,⟨[fr0,fr37,fr243,fr244,fr245,fr127,fr246,fr247,fr217],[1,1,2,1,1,16,1,2,2]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr236,fr237,fr105,fr238,fr25,fr239,fr141,fr240,fr241,fr242],[1,2,1,1,4,1,1,4,3,3]⟩,⟨[fr178,fr255,fr48,fr256,fr246,fr161,fr241,fr257,fr183,fr258],[4,5,5,1,1,2,5,10,32,5]⟩,⟨[fr0,fr148,fr272,fr273,fr339,fr60,fr340,fr17,fr275,fr276],[1,3,2,1,1,5,1,3,16,6]⟩,⟨[fr236,fr23,fr378,fr238,fr379,fr60,fr340,fr380,fr140,fr225],[2,1,4,2,1,12,4,1,4,16]⟩,⟨[fr178,fr255,fr386,fr48,fr387,fr388,fr161,fr180,fr389,fr390],[2,1,2,1,1,1,8,16,1,2]⟩,⟨[fr236,fr237,fr105,fr238,fr25,fr239,fr141,fr240,fr242,fr241],[1,2,1,1,4,1,1,4,3,3]⟩,⟨[fr0,fr148,fr272,fr273,fr339,fr60,fr340,fr17,fr275,fr276],[1,3,2,1,1,5,1,3,16,6]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr3,fr157,fr158,fr14,fr159,fr20,fr160,fr4,fr161,fr162,fr163],[1,1,2,1,1,5,1,1,8,1,2]⟩,⟨[fr3,fr157,fr158,fr14,fr159,fr20,fr160,fr4,fr162,fr161,fr163],[1,1,2,1,1,5,1,1,1,8,2]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr57,fr58,fr59,fr60,fr20,fr61,fr62,fr63,fr64,fr25,fr65],[1,1,2,1,4,1,2,3,3,4,1]⟩,⟨[fr9,fr23,fr10,fr82,fr14,fr35,fr72,fr50,fr37,fr19,fr56,fr30],[1,105,29,24,10,23,1,20,44,37,24,127]⟩,⟨[fr9,fr23,fr10,fr82,fr14,fr55,fr48,fr72,fr50,fr17,fr19,fr56],[1,128,29,24,10,67,23,1,20,127,37,24]⟩,⟨[fr0,fr37,fr219,fr220,fr221,fr222,fr223,fr224,fr225,fr226,fr227,fr228],[1,1,2,2,1,2,1,2,16,1,4,4]⟩]
private theorem frk9:FQ.allOk 11 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr9,fr23,fr10,fr24,fr14,fr16,fr36,fr50,fr17,fr19,fr20,fr26,fr48],[1,134,30,69,10,1,24,24,58,36,24,138,26]⟩,⟨[fr9,fr23,fr10,fr24,fr82,fr14,fr72,fr50,fr17,fr19,fr20,fr26,fr48],[1,128,29,67,24,10,1,20,60,37,24,134,23]⟩,⟨[fr9,fr10,fr24,fr82,fr14,fr35,fr72,fr50,fr17,fr19,fr20,fr45,fr52],[1,29,44,24,10,23,1,20,83,37,24,88,105]⟩,⟨[fr9,fr23,fr10,fr45,fr87,fr88,fr13,fr89,fr90,fr35,fr50,fr17,fr19],[2,213,59,24,24,4,48,67,87,49,44,254,73]⟩,⟨[fr9,fr23,fr10,fr114,fr115,fr89,fr25,fr112,fr116,fr109,fr17,fr19,fr20],[3,123,64,72,536,277,32,49,152,3,381,134,72]⟩,⟨[fr9,fr23,fr10,fr24,fr119,fr25,fr112,fr109,fr17,fr19,fr20,fr120,fr26],[3,248,64,125,72,32,49,30,256,134,72,54,250]⟩,⟨[fr9,fr105,fr114,fr119,fr25,fr112,fr116,fr109,fr17,fr19,fr20,fr66,fr127],[4,7,72,24,412,250,18,4,508,271,96,157,277]⟩,⟨[fr9,fr10,fr45,fr88,fr13,fr89,fr130,fr142,fr25,fr17,fr20,fr169,fr170],[1,66,121,2,24,232,121,182,560,127,24,73,417]⟩,⟨[fr9,fr23,fr10,fr87,fr88,fr13,fr309,fr142,fr194,fr17,fr19,fr310,fr311],[5,641,306,60,10,120,60,186,7,621,24,198,317]⟩,⟨[fr9,fr23,fr10,fr24,fr88,fr13,fr194,fr44,fr17,fr20,fr324,fr325,fr326],[5,605,330,96,10,120,61,840,417,120,192,365,294]⟩,⟨[fr9,fr23,fr10,fr202,fr88,fr13,fr194,fr44,fr17,fr19,fr20,fr331,fr332],[10,845,295,296,20,240,49,220,1172,365,240,484,2368]⟩,⟨[fr9,fr10,fr45,fr88,fr13,fr130,fr142,fr50,fr17,fr20,fr66,fr343,fr344],[2,132,10,4,48,10,63,84,254,48,385,146,69]⟩,⟨[fr9,fr10,fr45,fr88,fr13,fr130,fr142,fr50,fr17,fr20,fr66,fr351,fr352],[2,132,10,4,48,10,63,84,254,48,385,146,69]⟩,⟨[fr9,fr10,fr45,fr88,fr13,fr130,fr142,fr25,fr17,fr20,fr66,fr357,fr358],[1,66,5,2,24,5,66,96,127,24,116,73,69]⟩,⟨[fr9,fr45,fr88,fr36,fr89,fr130,fr142,fr25,fr17,fr19,fr20,fr368,fr66],[1,26,2,24,42,26,21,180,127,66,24,59,29]⟩,⟨[fr9,fr10,fr45,fr88,fr361,fr89,fr130,fr142,fr25,fr17,fr20,fr169,fr170],[1,66,121,2,24,232,121,182,560,127,24,73,417]⟩,⟨[fr9,fr23,fr10,fr382,fr88,fr36,fr130,fr142,fr17,fr19,fr56,fr383,fr205],[2,207,59,10,4,48,10,11,254,73,68,48,104]⟩,⟨[fr9,fr45,fr88,fr361,fr130,fr25,fr17,fr19,fr20,fr218,fr401,fr66],[1,5,2,24,5,96,127,66,24,63,59,50]⟩,⟨[fr9,fr23,fr10,fr87,fr88,fr361,fr309,fr142,fr194,fr17,fr19,fr310,fr311],[5,641,306,60,10,120,60,186,7,621,24,198,317]⟩]
private theorem frk10:FQ.allOk 12 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr9,fr23,fr10,fr34,fr14,fr35,fr16,fr36,fr37,fr19,fr20,fr38,fr30],[1,90,24,12,10,8,1,24,49,42,24,24,127]⟩,⟨[fr9,fr23,fr10,fr34,fr14,fr35,fr16,fr36,fr37,fr19,fr38,fr56,fr30],[1,90,24,12,10,8,1,24,49,42,24,24,127]⟩,⟨[fr9,fr23,fr10,fr34,fr14,fr55,fr48,fr16,fr36,fr17,fr19,fr38,fr56],[1,98,24,12,10,57,8,1,24,127,42,24,24]⟩,⟨[fr9,fr23,fr10,fr69,fr13,fr14,fr55,fr48,fr16,fr50,fr17,fr20,fr70],[1,350,66,72,24,10,141,134,1,168,127,24,144]⟩,⟨[fr9,fr23,fr10,fr34,fr82,fr14,fr44,fr72,fr17,fr85,fr38,fr67,fr56],[1,182,66,67,24,10,168,1,127,7,134,141,24]⟩,⟨[fr9,fr23,fr10,fr69,fr82,fr14,fr35,fr44,fr72,fr17,fr85,fr70,fr56],[1,41,66,74,24,10,141,168,1,127,7,148,24]⟩,⟨[fr9,fr23,fr10,fr100,fr101,fr88,fr13,fr90,fr102,fr97,fr50,fr17,fr19,fr103],[2,237,59,42,24,4,48,110,24,25,44,254,73,336]⟩,⟨[fr9,fr23,fr10,fr45,fr111,fr89,fr112,fr44,fr113,fr109,fr17,fr19,fr20,fr67],[1,145,48,12,24,15,55,96,12,1,127,18,24,92]⟩,⟨[fr9,fr23,fr10,fr45,fr111,fr89,fr25,fr112,fr55,fr113,fr109,fr17,fr19,fr20],[3,251,52,36,72,45,80,73,92,36,3,381,146,72]⟩,⟨[fr9,fr24,fr94,fr105,fr119,fr25,fr107,fr19,fr20,fr99,fr45,fr63,fr121,fr54],[1,127,10,54,24,312,59,120,24,80,254,112,2,226]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr119,fr112,fr44,fr17,fr20,fr99,fr45,fr121,fr67],[1,182,66,7,10,24,61,168,120,24,80,14,2,134]⟩,⟨[fr9,fr23,fr10,fr100,fr111,fr112,fr44,fr125,fr109,fr17,fr20,fr103,fr67],[1,175,66,3,24,61,168,6,1,127,24,24,134]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr119,fr25,fr112,fr17,fr19,fr20,fr26,fr99,fr121],[3,278,64,155,30,72,32,49,226,134,72,310,240,6]⟩,⟨[fr9,fr10,fr24,fr111,fr119,fr107,fr125,fr109,fr50,fr19,fr20,fr45,fr66,fr126],[4,247,508,72,24,258,18,4,604,17,96,1016,1276,485]⟩,⟨[fr9,fr45,fr104,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr146,fr66,fr154],[1,5,63,2,24,5,96,64,66,24,59,50,126]⟩,⟨[fr9,fr45,fr122,fr105,fr88,fr13,fr130,fr25,fr50,fr17,fr19,fr20,fr197,fr124],[1,68,126,63,2,24,68,487,139,127,129,24,185,1008]⟩,⟨[fr9,fr45,fr122,fr105,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr124,fr218,fr209],[3,65,100,50,6,72,65,488,381,248,72,800,139,277]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr88,fr13,fr203,fr142,fr194,fr17,fr19,fr268,fr263],[4,69,118,412,48,8,96,48,22,69,370,146,317,3296]⟩,⟨[fr9,fr23,fr10,fr45,fr122,fr88,fr13,fr130,fr50,fr17,fr19,fr20,fr154,fr269],[2,262,59,136,252,4,48,136,44,254,73,48,2016,185]⟩,⟨[fr9,fr23,fr10,fr24,fr101,fr88,fr13,fr203,fr142,fr194,fr17,fr19,fr291,fr292],[10,965,295,634,120,20,240,120,55,14,608,365,1268,396]⟩,⟨[fr9,fr45,fr122,fr105,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr63,fr299,fr300],[1,68,126,63,2,24,68,348,127,129,24,139,1008,185]⟩,⟨[fr9,fr23,fr10,fr45,fr122,fr88,fr13,fr130,fr142,fr17,fr19,fr20,fr299,fr301],[2,207,59,114,208,4,48,114,11,254,73,48,1664,152]⟩,⟨[fr9,fr23,fr10,fr24,fr101,fr88,fr13,fr203,fr142,fr194,fr17,fr19,fr315,fr316],[10,965,295,634,120,20,240,120,55,14,608,365,1268,396]⟩,⟨[fr9,fr23,fr45,fr104,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr322,fr323],[1,50,5,63,2,24,5,96,64,66,24,126,59]⟩,⟨[fr9,fr23,fr10,fr45,fr122,fr88,fr13,fr130,fr142,fr194,fr17,fr19,fr20,fr333],[18,1103,531,418,48,36,432,418,99,152,1982,657,432,384]⟩,⟨[fr9,fr23,fr10,fr24,fr101,fr88,fr13,fr334,fr142,fr194,fr335,fr17,fr19,fr324],[2,127,59,8,24,4,48,42,11,16,66,214,73,16]⟩,⟨[fr9,fr10,fr202,fr101,fr88,fr13,fr203,fr194,fr50,fr17,fr19,fr66,fr338,fr263],[2,59,228,24,4,48,24,40,44,174,73,62,175,1824]⟩,⟨[fr9,fr45,fr104,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr66,fr341,fr342],[1,5,63,2,24,5,96,64,66,24,50,126,59]⟩,⟨[fr9,fr45,fr104,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr66,fr333,fr350],[1,5,63,2,24,5,96,64,66,24,50,126,59]⟩,⟨[fr9,fr45,fr104,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr66,fr355,fr356],[1,5,63,2,24,5,96,64,66,24,50,126,59]⟩,⟨[fr9,fr10,fr45,fr369,fr88,fr36,fr130,fr142,fr25,fr17,fr20,fr370,fr66,fr371],[1,66,5,69,2,24,5,66,96,196,24,73,116,138]⟩,⟨[fr9,fr45,fr104,fr88,fr361,fr130,fr25,fr17,fr19,fr20,fr146,fr66,fr154],[1,5,63,2,24,5,96,64,66,24,59,50,126]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr88,fr36,fr203,fr142,fr17,fr19,fr381,fr204,fr205],[2,207,59,96,38,4,48,38,11,254,73,28,768,152]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr88,fr361,fr203,fr142,fr194,fr17,fr19,fr204,fr393],[5,641,306,198,60,10,120,60,186,7,621,24,1584,317]⟩,⟨[fr9,fr23,fr45,fr104,fr88,fr361,fr130,fr25,fr17,fr19,fr20,fr341,fr415],[1,50,5,63,2,24,5,96,64,66,24,126,59]⟩,⟨[fr9,fr10,fr45,fr427,fr88,fr361,fr130,fr142,fr25,fr17,fr19,fr20,fr124,fr358],[2,59,169,318,4,48,169,218,828,254,73,48,5088,469]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr9,fr45,fr122,fr105,fr88,fr361,fr130,fr142,fr25,fr17,fr19,fr20,fr299,fr300],[8,266,452,87,16,192,266,139,1672,1016,615,192,3616,646]⟩,⟨[fr9,fr23,fr10,fr45,fr122,fr88,fr361,fr130,fr142,fr17,fr19,fr20,fr147,fr433],[2,207,59,114,208,4,48,114,11,254,73,48,1664,152]⟩,⟨[fr9,fr10,fr45,fr369,fr88,fr361,fr130,fr142,fr25,fr17,fr19,fr20,fr434,fr435],[2,59,10,310,4,48,10,218,828,564,73,48,159,620]⟩,⟨[fr9,fr23,fr10,fr24,fr88,fr361,fr203,fr142,fr17,fr19,fr20,fr315,fr436,fr437],[2,207,59,152,4,48,38,11,102,73,48,304,38,96]⟩,⟨[fr9,fr23,fr10,fr45,fr104,fr88,fr361,fr130,fr142,fr194,fr17,fr19,fr20,fr322],[2,127,59,42,8,4,48,42,11,16,214,73,48,16]⟩,⟨[fr9,fr23,fr10,fr24,fr88,fr361,fr334,fr142,fr194,fr17,fr19,fr20,fr315,fr441],[2,127,59,8,4,48,42,11,16,214,73,48,16,42]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22],[1,24,41,110,24,10,90,1,168,98,42,24,220,82]⟩,⟨[fr9,fr23,fr10,fr24,fr12,fr13,fr14,fr16,fr25,fr17,fr19,fr20,fr21,fr26],[3,278,64,155,52,72,30,3,32,226,134,72,104,310]⟩,⟨[fr9,fr23,fr10,fr24,fr12,fr13,fr14,fr16,fr25,fr17,fr19,fr20,fr21,fr26],[3,278,64,155,52,72,30,3,32,226,134,72,104,310]⟩,⟨[fr9,fr23,fr10,fr34,fr39,fr14,fr15,fr16,fr36,fr17,fr18,fr19,fr20,fr40],[1,41,24,69,138,10,49,1,24,127,57,42,24,276]⟩,⟨[fr9,fr23,fr10,fr34,fr39,fr14,fr41,fr16,fr36,fr17,fr18,fr19,fr20,fr40],[1,90,24,69,138,10,49,1,24,127,8,42,24,276]⟩,⟨[fr9,fr10,fr24,fr12,fr14,fr16,fr25,fr36,fr17,fr19,fr20,fr45,fr51,fr52],[3,64,155,52,30,3,32,72,226,134,72,310,104,278]⟩,⟨[fr9,fr23,fr10,fr34,fr39,fr14,fr15,fr16,fr36,fr17,fr18,fr19,fr56,fr40],[1,41,24,69,138,10,49,1,24,127,57,42,24,276]⟩,⟨[fr9,fr23,fr10,fr34,fr39,fr14,fr41,fr16,fr36,fr17,fr18,fr19,fr56,fr40],[1,90,24,69,138,10,49,1,24,127,8,42,24,276]⟩,⟨[fr9,fr10,fr24,fr12,fr14,fr16,fr25,fr36,fr17,fr19,fr45,fr66,fr51,fr56],[3,64,155,52,30,3,32,72,226,134,310,278,104,72]⟩,⟨[fr9,fr23,fr10,fr24,fr12,fr14,fr44,fr16,fr36,fr17,fr45,fr67,fr51,fr56],[1,182,66,7,62,10,168,1,24,120,14,134,124,24]⟩,⟨[fr9,fr23,fr10,fr24,fr42,fr13,fr14,fr35,fr44,fr16,fr20,fr45,fr68,fr48],[1,168,66,127,72,24,10,14,168,1,24,254,144,120]⟩,⟨[fr9,fr10,fr24,fr42,fr13,fr14,fr35,fr44,fr16,fr17,fr20,fr45,fr68,fr52],[1,66,7,72,24,10,134,168,1,120,24,14,144,48]⟩,⟨[fr9,fr23,fr10,fr24,fr42,fr13,fr14,fr35,fr44,fr16,fr17,fr45,fr68,fr56],[1,48,66,7,72,24,10,134,168,1,120,14,144,24]⟩,⟨[fr9,fr23,fr10,fr69,fr13,fr79,fr14,fr55,fr48,fr72,fr50,fr17,fr20,fr80],[1,350,66,74,24,148,10,141,134,1,168,127,24,592]⟩,⟨[fr9,fr23,fr10,fr69,fr13,fr79,fr14,fr55,fr48,fr72,fr50,fr17,fr80,fr56],[1,350,66,74,24,148,10,141,134,1,168,127,592,24]⟩,⟨[fr9,fr10,fr24,fr12,fr82,fr14,fr72,fr25,fr17,fr19,fr45,fr51,fr66,fr56],[3,64,155,46,72,30,3,32,226,134,310,92,278,72]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr88,fr13,fr96,fr97,fr50,fr17,fr19,fr98,fr99],[2,237,59,110,68,24,4,48,24,25,44,144,73,220,544]⟩,⟨[fr9,fr45,fr104,fr105,fr106,fr89,fr25,fr107,fr108,fr109,fr17,fr19,fr20,fr110,fr54],[3,36,193,49,72,45,484,28,36,3,188,247,72,386,303]⟩,⟨[fr9,fr24,fr122,fr105,fr106,fr25,fr107,fr123,fr109,fr19,fr20,fr124,fr45,fr63,fr54],[1,127,3,61,24,340,66,6,1,127,24,24,254,140,247]⟩,⟨[fr9,fr23,fr10,fr24,fr122,fr106,fr25,fr112,fr123,fr109,fr17,fr19,fr20,fr26,fr124],[3,257,64,134,9,72,32,49,18,3,247,134,72,268,72]⟩,⟨[fr9,fr45,fr110,fr128,fr88,fr36,fr130,fr142,fr25,fr17,fr19,fr20,fr141,fr66,fr143],[1,5,59,59,2,24,5,2,104,127,66,24,61,48,118]⟩,⟨[fr9,fr45,fr144,fr88,fr36,fr145,fr130,fr142,fr25,fr50,fr17,fr19,fr20,fr146,fr147],[1,5,63,2,24,63,5,63,361,13,127,66,24,122,126]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr128,fr88,fr13,fr130,fr17,fr19,fr20,fr302,fr303,fr304],[1,98,24,5,63,63,2,24,5,127,42,24,52,39,126]⟩,⟨[fr9,fr10,fr45,fr144,fr88,fr13,fr145,fr130,fr50,fr17,fr20,fr218,fr66,fr336,fr337],[1,66,5,73,2,24,73,5,168,127,24,136,350,146,139]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr88,fr361,fr193,fr142,fr194,fr19,fr99,fr195,fr201],[10,965,295,1242,396,120,20,240,120,55,14,365,3168,2484,608]⟩,⟨[fr9,fr23,fr10,fr45,fr94,fr249,fr88,fr36,fr17,fr19,fr56,fr384,fr143,fr169,fr99],[1,98,24,68,10,68,2,24,127,42,24,49,136,57,80]⟩,⟨[fr9,fr23,fr10,fr202,fr144,fr88,fr36,fr145,fr194,fr44,fr17,fr56,fr147,fr204,fr205],[5,240,330,586,365,10,120,365,134,840,367,120,730,4688,169]⟩,⟨[fr9,fr23,fr10,fr45,fr144,fr88,fr361,fr145,fr130,fr44,fr17,fr20,fr218,fr336,fr402],[1,182,66,5,73,2,24,73,5,168,127,24,136,146,139]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr88,fr361,fr193,fr142,fr194,fr17,fr19,fr291,fr428],[10,965,295,634,396,120,20,240,120,55,14,608,365,1268,3168]⟩,⟨[fr9,fr10,fr87,fr144,fr88,fr361,fr145,fr309,fr142,fr194,fr17,fr20,fr431,fr310,fr432],[2,132,7,249,4,48,249,7,84,56,142,34,498,258,103]⟩,⟨[fr9,fr10,fr45,fr369,fr184,fr88,fr361,fr130,fr142,fr25,fr17,fr19,fr20,fr439,fr440],[2,59,169,469,318,4,48,169,218,828,723,73,48,2544,938]⟩]
private theorem frk13:FQ.allOk 14 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr9,fr23,fr10,fr24,fr42,fr43,fr14,fr44,fr16,fr36,fr20,fr45,fr46,fr47,fr48],[1,182,66,141,72,144,10,168,1,24,24,282,14,288,134]⟩,⟨[fr9,fr10,fr11,fr12,fr71,fr13,fr14,fr15,fr72,fr17,fr18,fr19,fr20,fr73,fr22],[1,24,41,108,216,24,10,90,1,168,98,42,24,432,82]⟩,⟨[fr9,fr23,fr10,fr24,fr12,fr71,fr13,fr14,fr72,fr25,fr17,fr19,fr20,fr73,fr26],[3,278,64,155,46,92,72,30,3,32,226,134,72,184,310]⟩,⟨[fr9,fr23,fr10,fr24,fr12,fr71,fr13,fr14,fr72,fr25,fr17,fr19,fr20,fr73,fr26],[3,278,64,155,46,92,72,30,3,32,226,134,72,184,310]⟩,⟨[fr9,fr23,fr10,fr24,fr42,fr13,fr78,fr14,fr35,fr44,fr72,fr20,fr45,fr47,fr48],[1,168,66,127,74,24,148,10,14,168,1,24,254,592,120]⟩,⟨[fr9,fr10,fr24,fr42,fr13,fr78,fr14,fr35,fr72,fr50,fr17,fr20,fr45,fr47,fr52],[1,66,7,74,24,148,10,134,1,168,120,24,14,592,216]⟩,⟨[fr9,fr23,fr10,fr24,fr42,fr13,fr78,fr14,fr35,fr44,fr72,fr17,fr45,fr47,fr56],[1,48,66,7,74,24,148,10,134,168,1,120,14,592,24]⟩,⟨[fr9,fr23,fr10,fr24,fr42,fr81,fr43,fr82,fr14,fr44,fr19,fr20,fr45,fr47,fr48],[1,168,59,127,59,2,116,24,10,140,7,24,254,236,113]⟩,⟨[fr9,fr23,fr10,fr24,fr42,fr81,fr43,fr82,fr14,fr44,fr45,fr83,fr47,fr56,fr46],[1,182,66,141,73,2,144,24,10,168,282,134,292,24,14]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr128,fr88,fr13,fr129,fr89,fr130,fr25,fr17,fr19,fr20,fr131],[1,72,11,31,37,37,2,24,74,52,31,52,127,55,24,296]⟩,⟨[fr9,fr23,fr10,fr45,fr104,fr249,fr250,fr13,fr25,fr17,fr19,fr20,fr251,fr252,fr147,fr253],[3,278,64,49,155,49,6,72,32,226,134,72,12,104,310,30]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr128,fr250,fr13,fr130,fr25,fr17,fr19,fr20,fr251,fr252,fr254],[1,72,11,31,37,37,2,24,31,52,127,55,24,4,76,52]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr164,fr88,fr13,fr166,fr203,fr142,fr17,fr19,fr262,fr263,fr161],[4,331,173,136,48,110,8,96,110,48,215,508,91,220,1088,552]⟩,⟨[fr9,fr23,fr10,fr45,fr144,fr88,fr13,fr265,fr145,fr130,fr142,fr194,fr17,fr20,fr266,fr267],[3,290,198,67,219,6,72,438,219,67,126,26,329,72,1752,213]⟩,⟨[fr9,fr23,fr45,fr94,fr249,fr105,fr88,fr13,fr129,fr17,fr19,fr20,fr270,fr280,fr281,fr161],[2,73,136,20,136,9,4,48,272,254,141,48,155,160,1088,228]⟩,⟨[fr9,fr10,fr45,fr110,fr128,fr250,fr13,fr130,fr50,fr17,fr19,fr20,fr211,fr251,fr66,fr252],[1,63,5,63,63,2,24,5,156,127,3,24,130,4,332,128]⟩,⟨[fr9,fr10,fr45,fr144,fr88,fr13,fr265,fr145,fr130,fr142,fr25,fr17,fr19,fr20,fr66,fr360],[2,61,10,4,4,48,8,4,10,65,208,254,71,48,157,32]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr128,fr88,fr129,fr361,fr89,fr130,fr25,fr17,fr19,fr20,fr131],[1,72,11,31,37,37,2,74,24,52,31,52,127,55,24,296]⟩,⟨[fr9,fr23,fr10,fr24,fr144,fr364,fr361,fr145,fr25,fr17,fr19,fr20,fr365,fr146,fr366,fr195],[1,58,4,69,1,2,24,1,80,58,62,24,10,52,4,138]⟩,⟨[fr9,fr45,fr144,fr364,fr105,fr361,fr145,fr130,fr25,fr17,fr19,fr20,fr367,fr146,fr366,fr63],[1,69,1,2,65,24,1,69,356,127,131,24,128,190,4,145]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr128,fr88,fr129,fr361,fr89,fr130,fr17,fr19,fr20,fr131,fr169],[2,196,48,49,87,87,4,174,48,78,49,254,84,48,696,65]⟩,⟨[fr9,fr23,fr10,fr45,fr144,fr364,fr395,fr361,fr145,fr130,fr142,fr194,fr17,fr20,fr396,fr397],[3,290,198,67,219,6,432,72,219,67,126,26,329,72,876,213]⟩,⟨[fr9,fr10,fr45,fr144,fr364,fr395,fr361,fr145,fr130,fr142,fr25,fr17,fr20,fr396,fr398,fr328],[1,66,5,73,2,144,24,73,5,182,560,127,24,292,43,228]⟩,⟨[fr9,fr23,fr10,fr45,fr144,fr364,fr361,fr145,fr130,fr142,fr25,fr19,fr20,fr30,fr396,fr399],[1,79,30,5,1,2,24,1,5,31,100,36,24,127,4,2]⟩,⟨[fr9,fr10,fr45,fr94,fr249,fr88,fr129,fr361,fr142,fr50,fr17,fr20,fr232,fr409,fr371,fr66],[1,66,54,10,54,2,108,24,7,140,127,24,127,432,80,315]⟩,⟨[fr9,fr23,fr10,fr45,fr144,fr364,fr395,fr361,fr145,fr130,fr142,fr194,fr17,fr20,fr360,fr337],[3,290,198,67,219,6,432,72,219,67,126,26,329,72,876,213]⟩,⟨[fr9,fr10,fr45,fr144,fr364,fr395,fr361,fr145,fr130,fr142,fr25,fr17,fr20,fr360,fr338,fr412],[1,66,5,73,2,144,24,73,5,182,560,127,24,292,43,228]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr171,fr185,fr88,fr361,fr130,fr44,fr17,fr20,fr277,fr278,fr416],[2,364,132,7,129,6,129,4,48,7,336,254,48,275,48,258]⟩,⟨[fr9,fr23,fr10,fr45,fr122,fr249,fr88,fr361,fr417,fr418,fr17,fr19,fr20,fr154,fr277,fr419],[2,196,48,87,78,87,4,48,49,49,254,84,48,624,65,174]⟩,⟨[fr9,fr23,fr10,fr423,fr424,fr361,fr425,fr417,fr142,fr418,fr17,fr19,fr20,fr315,fr426,fr161],[2,157,61,4,4,48,4,10,65,10,254,71,48,4,8,208]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr184,fr185,fr88,fr361,fr130,fr17,fr19,fr20,fr429,fr302,fr430],[2,196,48,49,87,78,87,4,48,49,254,84,48,624,65,174]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr9,fr45,fr104,fr164,fr105,fr88,fr13,fr165,fr166,fr130,fr25,fr17,fr19,fr20,fr167,fr146,fr154],[3,15,239,50,50,6,72,100,50,15,488,142,248,72,400,327,478]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr184,fr185,fr186,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr187,fr188],[1,72,11,31,37,52,37,74,2,24,31,52,127,55,24,148,416]⟩,⟨[fr9,fr23,fr10,fr45,fr104,fr164,fr198,fr13,fr166,fr130,fr142,fr25,fr20,fr154,fr199,fr200,fr201],[1,115,66,5,127,1,2,24,1,5,67,100,24,254,4,72,197]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr164,fr198,fr13,fr166,fr203,fr194,fr44,fr17,fr204,fr199,fr200,fr205],[1,132,66,74,12,1,2,24,1,12,10,168,107,592,4,72,41]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr164,fr198,fr206,fr13,fr166,fr203,fr142,fr207,fr17,fr204,fr199,fr205],[1,140,66,194,12,73,2,144,24,73,92,42,80,127,1552,292,149]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr229,fr185,fr186,fr88,fr13,fr130,fr25,fr17,fr19,fr20,fr230,fr231],[3,268,59,15,59,130,59,118,6,72,15,52,251,139,72,236,260]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr229,fr185,fr186,fr88,fr13,fr130,fr25,fr19,fr20,fr30,fr231,fr234],[3,268,59,15,59,130,59,118,6,72,15,52,139,72,251,260,236]⟩,⟨[fr9,fr23,fr10,fr45,fr104,fr164,fr198,fr13,fr166,fr130,fr142,fr25,fr19,fr20,fr30,fr147,fr235],[1,79,30,5,2,1,2,24,1,5,31,100,36,24,125,4,4]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr171,fr185,fr88,fr13,fr259,fr130,fr17,fr20,fr187,fr260,fr248,fr261],[2,364,132,7,129,6,129,4,48,258,7,254,48,1032,48,275,336]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr184,fr185,fr88,fr13,fr259,fr130,fr25,fr17,fr19,fr20,fr187,fr264],[1,72,11,31,37,52,37,2,24,74,31,52,127,55,24,296,416]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr171,fr185,fr88,fr13,fr259,fr130,fr17,fr20,fr277,fr278,fr279,fr261],[2,364,132,7,129,6,129,4,48,258,7,254,48,275,48,1032,336]⟩,⟨[fr9,fr10,fr45,fr110,fr229,fr185,fr88,fr13,fr259,fr130,fr25,fr17,fr19,fr20,fr66,fr262,fr234],[3,59,15,59,130,59,6,72,118,15,52,251,139,72,268,260,472]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr164,fr88,fr361,fr165,fr166,fr203,fr194,fr44,fr17,fr167,fr204,fr205],[5,300,330,658,60,365,10,120,730,365,60,122,840,391,2920,5264,277]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr128,fr250,fr361,fr391,fr130,fr17,fr19,fr20,fr366,fr169,fr392,fr205],[1,98,24,5,24,24,2,24,50,5,127,42,24,4,13,200,39]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr184,fr185,fr88,fr259,fr361,fr130,fr25,fr17,fr19,fr20,fr392,fr188],[1,72,11,31,37,52,37,2,74,24,31,52,127,55,24,296,416]⟩,⟨[fr9,fr23,fr10,fr202,fr101,fr164,fr198,fr361,fr166,fr203,fr142,fr194,fr17,fr19,fr204,fr400,fr398],[4,71,120,412,48,4,8,96,4,48,24,69,370,144,3296,16,313]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr184,fr185,fr186,fr88,fr361,fr130,fr25,fr17,fr19,fr20,fr188,fr230],[1,72,11,31,37,52,37,74,2,24,31,52,127,55,24,416,148]⟩,⟨[fr9,fr23,fr10,fr45,fr110,fr184,fr185,fr88,fr259,fr361,fr130,fr25,fr17,fr19,fr20,fr187,fr264],[1,72,11,31,37,52,37,2,74,24,31,52,127,55,24,296,416]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr9,fr23,fr10,fr45,fr104,fr171,fr172,fr173,fr174,fr88,fr36,fr175,fr17,fr19,fr20,fr154,fr176,fr177],[1,98,24,11,65,26,8,11,22,2,24,8,62,42,8,130,44,208]⟩,⟨[fr9,fr10,fr24,fr94,fr95,fr189,fr190,fr191,fr13,fr192,fr193,fr142,fr194,fr19,fr195,fr196,fr197,fr99],[7,192,605,806,84,661,14,1308,168,661,84,24,142,270,1210,2644,690,6448]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr189,fr88,fr13,fr282,fr192,fr193,fr142,fr194,fr17,fr283,fr280,fr284],[1,60,66,5,98,12,73,2,24,146,73,12,42,16,90,10,784,584]⟩,⟨[fr9,fr45,fr110,fr373,fr185,fr374,fr105,fr361,fr375,fr89,fr130,fr25,fr17,fr19,fr20,fr376,fr377,fr260],[3,342,277,415,277,6,50,72,560,654,342,488,796,248,72,2240,12,830]⟩,⟨[fr9,fr23,fr10,fr45,fr104,fr171,fr172,fr173,fr88,fr411,fr361,fr175,fr142,fr17,fr19,fr176,fr147,fr260],[1,100,26,7,69,34,12,7,2,14,24,12,2,58,40,56,138,272]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr189,fr190,fr191,fr361,fr192,fr193,fr142,fr194,fr17,fr413,fr414,fr371],[1,60,66,5,98,12,73,2,144,24,73,12,42,16,90,292,10,784]⟩,⟨[fr9,fr24,fr94,fr95,fr189,fr190,fr105,fr361,fr192,fr193,fr25,fr17,fr19,fr283,fr280,fr420,fr421,fr342],[3,341,102,36,101,6,50,72,101,36,488,40,248,682,816,196,12,378]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr189,fr190,fr361,fr192,fr193,fr194,fr44,fr17,fr283,fr280,fr421,fr343],[1,132,66,41,74,12,1,2,24,1,12,10,168,66,82,592,4,72]⟩,⟨[fr9,fr23,fr10,fr24,fr94,fr95,fr189,fr190,fr361,fr192,fr193,fr422,fr46,fr283,fr280,fr421,fr343,fr261],[1,182,66,131,134,12,1,2,24,1,62,50,4,262,1072,4,72,168]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3hi63 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 73*k+68*r-127*e-61*w-10*g+248*i-66*b-168*v+1*(2*D)+12*(a-a%2)+24*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h19 : 0 ≤ 2+y := by omega
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h23 : 0 ≤ r+i-w := by omega
  have hyp67:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h28 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h30 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((73)*k+(68)*r+(-127)*e+(-61)*w+(-10)*g+(248)*i+(-66)*b+(-168)*v+(1)*(2*D)+(12)*(2*(a/2))+(24)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk0 0 ⟨h10,h14.2,hh0,trivial⟩
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·exact FQ.f3 frk1 0 ⟨h11.2,h6,h7,hh1,trivial⟩
   ·rcases h28 with h28|h28
    ·rcases lt_or_ge (u-z/2) (1) with hh3|hh3
     ·rcases h30 with h30|h30|h30
      ·exact FQ.f5 frk3 0 ⟨h15.1,h30,hh3,trivial⟩
      ·rcases lt_or_ge (u-z/2) (0) with hh5|hh5
       ·rcases h25 with h25|h25
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exact FQ.f14 frk13 0 ⟨bad,h1,h11.2,h15.1,h19,h22.2,h25,h28,h6,h8,h9,hh0,hh5,hh7,trivial⟩
         ·exact FQ.f14 frk13 1 ⟨bad,h0,h1,h11.1,h15.1,h19,h22.2,h28,h3,h6,h9,hh0,hh5,hh7,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exact FQ.f7 frk5 0 ⟨h11.2,h15.1,h25,h6,hh5,hh7,trivial⟩
         ·exact FQ.f14 frk13 2 ⟨bad,h0,h1,h11.1,h15.1,h19,h22.2,h28,h3,h6,h9,hh0,hh5,hh7,trivial⟩
       ·exact FQ.f5 frk3 1 ⟨h15.2,h30,hh5,trivial⟩
      ·rcases pol0 with pol0|pol0|pol0
       ·rcases lt_or_ge e (1) with hh6|hh6
        ·exact FQ.f13 frk11 0 ⟨bad,h0,h1,h15.1,h22.2,h23,h28,h30,h7,h9,hh0,hh3,hh6,trivial⟩
        ·rcases lt_or_ge ((u-z/2)/2) (0) with hh7|hh7
         ·rcases h25 with h25|h25
          ·exact FQ.f14 frk13 3 ⟨bad,h0,h1,h15.1,h17.2,h22.2,h25,h28,h30,h6,h8,h9,hh0,hh7,trivial⟩
          ·exact FQ.f14 frk13 4 ⟨bad,h0,h1,h15.1,h17.2,h22.2,h25,h28,h30,h6,h8,h9,hh0,hh7,trivial⟩
         ·rcases h26 with h26|h26
          ·exact FQ.f15 frk14 0 ⟨bad,h0,h1,h11.1,h15.2,h17.1,h22.2,h26,h28,h30,hh0,hh1,hh6,hh7,pol0,trivial⟩
          ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
           ·exact FQ.f3 frk1 1 ⟨h11.2,h26.1,h6,hh9,trivial⟩
           ·exact FQ.f12 frk10 0 ⟨bad,h0,h1,h11.1,h22.2,h28,h30,h4,h6,h9,hh0,hh9,pol0,trivial⟩
       ·exact FQ.f14 frk13 5 ⟨bad,h1,h11.1,h15.1,h22.2,h28,h3,h30,h6,h9,hh0,hh1,hh3,pol0,trivial⟩
       ·rcases lt_or_ge (a/2) (1) with hh6|hh6
        ·exact FQ.f2 frk0 1 ⟨h14.2,hh6,pol0,trivial⟩
        ·rcases lt_or_ge ((u-z/2)/2) (0) with hh7|hh7
         ·rcases h25 with h25|h25
          ·exact FQ.f14 frk13 6 ⟨bad,h0,h1,h15.1,h17.2,h22.2,h25,h28,h30,h6,h8,h9,hh6,hh7,trivial⟩
          ·exact FQ.f14 frk13 7 ⟨bad,h0,h1,h15.1,h17.2,h22.2,h25,h28,h30,h6,h8,h9,hh6,hh7,trivial⟩
         ·rcases lt_or_ge e (1) with hh8|hh8
          ·exact FQ.f13 frk11 1 ⟨bad,h0,h1,h15.1,h22.2,h23,h28,h30,h7,h9,hh3,hh6,hh8,trivial⟩
          ·rcases h26 with h26|h26
           ·rcases lt_or_ge k (1) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·exact FQ.f11 frk9 0 ⟨h11.1,h15.2,h17.1,h2,h3,h9,hh1,hh10,hh11,hh7,hh8,trivial⟩
             ·exact FQ.f14 frk13 8 ⟨bad,h1,h11.1,h15.1,h22.2,h28,h3,h30,h6,h9,hh1,hh11,hh3,hh6,trivial⟩
            ·exact FQ.f14 frk13 9 ⟨bad,h0,h1,h11.1,h15.1,h22.2,h26,h28,h30,h6,hh1,hh10,hh3,hh6,trivial⟩
           ·exact FQ.f13 frk11 2 ⟨bad,h0,h1,h15.1,h22.2,h26.1,h26.2,h28,h30,h6,h9,hh3,hh6,trivial⟩
     ·rcases h26 with h26|h26
      ·rcases pol0 with pol0|pol0|pol0
       ·exact FQ.f14 frk13 10 ⟨bad,h0,h1,h11.1,h15.2,h19,h22.2,h23,h26,h28,hh0,hh1,hh3,pol0,trivial⟩
       ·exact FQ.f14 frk13 11 ⟨bad,h1,h11.1,h15.2,h19,h22.2,h23,h26,h28,h6,hh0,hh1,hh3,pol0,trivial⟩
       ·rcases lt_or_ge (a/2) (1) with hh6|hh6
        ·exact FQ.f2 frk0 2 ⟨h14.2,hh6,pol0,trivial⟩
        ·exact FQ.f14 frk13 12 ⟨bad,h0,h1,h11.1,h15.2,h19,h22.2,h23,h26,h28,h6,hh1,hh3,hh6,trivial⟩
      ·exact FQ.f13 frk11 3 ⟨bad,h0,h1,h15.2,h19,h22.2,h26.1,h26.2,h28,h4,h6,hh0,hh3,trivial⟩
    ·rcases lt_or_ge ((u-z/2)/2) (0) with hh4|hh4
     ·rcases h25 with h25|h25
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·exact FQ.f15 frk14 1 ⟨bad,h1,h11.2,h15.1,h17.2,h19,h22.2,h25,h28,h6,h8,h9,hh0,hh4,hh6,trivial⟩
       ·exact FQ.f15 frk14 2 ⟨bad,h0,h1,h11.1,h15.1,h17.2,h19,h22.2,h28,h3,h6,h9,hh0,hh4,hh6,trivial⟩
      ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
       ·exact FQ.f8 frk6 0 ⟨h11.2,h15.1,h17.2,h25,h6,hh4,hh6,trivial⟩
       ·exact FQ.f15 frk14 3 ⟨bad,h0,h1,h11.1,h15.1,h17.2,h19,h22.2,h28,h3,h6,h9,hh0,hh4,hh6,trivial⟩
     ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
      ·exact FQ.f4 frk2 0 ⟨h17.1,h20.2,hh4,hh5,trivial⟩
      ·rcases h21 with h21|h21
       ·rcases pol0 with pol0|pol0|pol0
        ·rcases h26 with h26|h26
         ·exact FQ.f15 frk14 4 ⟨bad,h0,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,hh0,hh1,hh5,pol0,trivial⟩
         ·exact FQ.f14 frk13 13 ⟨bad,h0,h1,h15.2,h19,h21,h22.2,h26.1,h26.2,h28,h4,h6,hh0,hh5,trivial⟩
        ·exact FQ.f15 frk14 5 ⟨bad,h1,h11.1,h15.2,h19,h21,h22.2,h23,h28,h4,h6,hh0,hh1,hh5,pol0,trivial⟩
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·exact FQ.f2 frk0 3 ⟨h14.2,hh8,pol0,trivial⟩
         ·rcases h26 with h26|h26
          ·exact FQ.f15 frk14 6 ⟨bad,h0,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,h6,hh1,hh5,hh8,trivial⟩
          ·exact FQ.f14 frk13 14 ⟨bad,h0,h1,h15.2,h19,h21,h22.2,h26.1,h26.2,h28,h4,h6,hh5,hh8,trivial⟩
       ·rcases pol0 with pol0|pol0|pol0
        ·rcases h26 with h26|h26
         ·exact FQ.f15 frk14 7 ⟨bad,h0,h1,h11.1,h15.2,h16,h17.1,h21,h22.2,h26,h9,hh0,hh1,hh4,pol0,trivial⟩
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact FQ.f3 frk1 2 ⟨h11.2,h26.1,h6,hh9,trivial⟩
          ·exact FQ.f12 frk10 1 ⟨bad,h0,h1,h11.1,h21,h22.2,h28,h4,h6,h9,hh0,hh9,pol0,trivial⟩
        ·exact FQ.f12 frk10 2 ⟨bad,h1,h11.1,h21,h22.2,h23,h28,h4,h6,h9,hh0,hh1,pol0,trivial⟩
        ·rcases lt_or_ge (a/2) (1) with hh8|hh8
         ·exact FQ.f2 frk0 4 ⟨h14.2,hh8,pol0,trivial⟩
         ·rcases lt_or_ge e (1) with hh9|hh9
          ·exact FQ.f11 frk9 1 ⟨bad,h0,h1,h21,h22.2,h23,h28,h4,h7,h9,hh8,hh9,trivial⟩
          ·rcases h26 with h26|h26
           ·rcases lt_or_ge w (1) with hh11|hh11
            ·exact FQ.f15 frk14 8 ⟨bad,h0,h1,h11.1,h15.2,h16,h17.1,h21,h22.2,h26,hh1,hh11,hh4,hh8,hh9,trivial⟩
            ·rcases lt_or_ge (u-z/2) (1) with hh13|hh13
             ·rcases lt_or_ge k (1) with hh14|hh14
              ·rcases lt_or_ge i (1) with hh15|hh15
               ·exact FQ.f5 frk3 2 ⟨h2,h3,h9,hh11,hh14,hh15,trivial⟩
               ·exact FQ.f14 frk13 15 ⟨bad,h1,h11.1,h15.1,h21,h22.2,h28,h3,h6,h9,hh1,hh13,hh15,hh8,trivial⟩
              ·exact FQ.f13 frk11 4 ⟨bad,h0,h1,h15.1,h21,h22.2,h26,h28,h6,hh11,hh13,hh14,hh8,trivial⟩
             ·exact FQ.f13 frk11 5 ⟨bad,h0,h1,h15.2,h21,h22.2,h23,h26,h28,h6,hh11,hh13,hh8,trivial⟩
           ·exact FQ.f11 frk9 2 ⟨bad,h0,h1,h21,h22.2,h26.1,h26.2,h28,h4,h6,h9,hh8,trivial⟩
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h32 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((73)*k+(68)*r+(-127)*e+(-61)*w+(-10)*g+(248)*i+(-66)*b+(-168)*v+(1)*(2*D)+(12)*(2*(a/2))+(24)*y) := by clear * - bad64;omega
  rcases h31 with h31|h31
  ·exact FQ.f12 frk10 3 ⟨bad,h0,h1,h10,h15.2,h20,h21,h25,h28,h31,h4,h6,h9,trivial⟩
  ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
   ·exact FQ.f4 frk2 1 ⟨h12.2,h25,h28,h6,hh2,trivial⟩
   ·rcases lt_or_ge (g/8) (2) with hh5|hh5
    ·exact FQ.f14 frk13 16 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h21,h31.2,h32,h4,h6,h9,hh2,hh5,trivial⟩
    ·exact FQ.f13 frk11 6 ⟨bad,h0,h1,h13.1,h15.2,h20,h21,h28,h31.2,h32,h4,h6,h9,hh5,trivial⟩
 ·have hn:=hnu un np
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((73)*k+(68)*r+(-127)*e+(-61)*w+(-10)*g+(248)*i+(-66)*b+(-168)*v+(1)*(2*D)+(12)*(2*(a/2))+(24)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk0 5 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
   ·exact FQ.f3 frk1 3 ⟨h12.2,h6,h7,hh3,trivial⟩
   ·rcases h34 with h34|h34
    ·rcases h33 with h33|h33
     ·rcases lt_or_ge k (1) with hh6|hh6
      ·exact FQ.f14 frk13 17 ⟨bad,h10,h12.1,h2,h25,h27,h3,h30.1,h34,h35,h6,h9,hh0,hh3,hh6,trivial⟩
      ·exact FQ.f13 frk11 7 ⟨bad,h0,h1,h10,h25,h27,h30.2,h33,h34,h35,h6,h9,hh0,hh6,trivial⟩
     ·exact FQ.f13 frk11 8 ⟨bad,h0,h1,h10,h25,h27,h3,h30.2,h33,h34,h35,h6,h9,hh0,trivial⟩
    ·rcases h26 with h26|h26
     ·exact FQ.f12 frk10 4 ⟨bad,h0,h1,h25,h26,h27,h3,h30.2,h34,h35,h6,h9,hh0,trivial⟩
     ·rcases lt_or_ge i (1) with hh7|hh7
      ·rcases lt_or_ge D (4) with hh8|hh8
       ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
        ·exact FQ.f6 frk4 0 ⟨h12.2,h27,h35,h6,hh7,hh8,hh9,trivial⟩
        ·exact FQ.f12 frk10 5 ⟨bad,h0,h1,h12.1,h26,h3,h30.2,h35,h6,h9,hh0,hh8,hh9,trivial⟩
       ·rcases lt_or_ge k (1) with hh9|hh9
        ·rcases lt_or_ge (g/8) (2) with hh10|hh10
         ·exact FQ.f13 frk11 9 ⟨bad,h12.1,h13.2,h2,h26,h3,h30.1,h9,hh0,hh10,hh3,hh7,hh8,hh9,trivial⟩
         ·exact FQ.f14 frk13 18 ⟨bad,h12.1,h13.1,h2,h25,h3,h30.1,h34,h35,h9,hh0,hh10,hh3,hh7,hh9,trivial⟩
        ·rcases h33 with h33|h33
         ·rcases lt_or_ge (g/8) (2) with hh11|hh11
          ·exact FQ.f13 frk11 10 ⟨bad,h0,h1,h12.1,h13.2,h26,h30.2,h33,h6,hh0,hh11,hh3,hh8,hh9,trivial⟩
          ·exact FQ.f13 frk11 11 ⟨bad,h0,h1,h13.1,h25,h30.2,h33,h34,h35,h6,hh0,hh11,hh9,trivial⟩
         ·rcases lt_or_ge ((r-e)/2) (1) with hh11|hh11
          ·exact FQ.f3 frk1 4 ⟨h12.2,h33,h6,hh11,trivial⟩
          ·rcases lt_or_ge (g/8) (2) with hh12|hh12
           ·exact FQ.f13 frk11 12 ⟨bad,h0,h1,h12.1,h13.2,h26,h3,h30.2,h6,h9,hh0,hh11,hh12,hh8,trivial⟩
           ·exact FQ.f14 frk13 19 ⟨bad,h0,h1,h12.1,h13.1,h25,h3,h30.2,h34,h35,h6,h9,hh0,hh11,hh12,trivial⟩
      ·rcases lt_or_ge w (2) with hh8|hh8
       ·exact FQ.f13 frk11 13 ⟨bad,h1,h12.1,h25,h26,h30.1,h34,h35,h4,h9,hh0,hh3,hh7,hh8,trivial⟩
       ·exact FQ.f12 frk10 6 ⟨bad,h2,h25,h26,h3,h30.2,h34,h35,h6,h9,hh0,hh7,hh8,trivial⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ z := by omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h22 : 0 ≤ u-4*(u/4) ∧ 0 ≤ 3-u+4*(u/4) := by omega
  have h23 : 0 ≤ u-4*(u/4)-1 ∨ 0 ≤ y+1 := by omega
  have h24 : 0 ≤ y ∨ 0 ≤ g-9 ∨ 0 ≤ -u ∨ 0 ≤ u-4*(u/4)-2 ∨ 0 ≤ 4*(u/4)-u := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h26 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h31 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((73)*k+(68)*r+(-127)*e+(-61)*w+(-10)*g+(248)*i+(-66)*b+(-168)*v+(1)*(2*D)+(12)*(2*(a/2))+(24)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh1|hh1
  ·exact FQ.f2 frk0 6 ⟨h10,h15.2,hh1,trivial⟩
  ·rcases h23 with h23|h23
   ·rcases lt_or_ge (u/4) (1) with hh3|hh3
    ·exact FQ.f15 frk14 9 ⟨bad,h0,h1,h10,h11,h17.1,h20,h21,h22.2,h25,h28.1,h3,h6,h9,hh1,hh3,trivial⟩
    ·rcases lt_or_ge k (6) with hh4|hh4
     ·rcases lt_or_ge w (11) with hh5|hh5
      ·exact FQ.f8 frk6 1 ⟨h10,h17.2,h23,h25,h26.2,h28.1,hh3,hh4,hh5,trivial⟩
      ·rcases lt_or_ge i (1) with hh6|hh6
       ·exact FQ.f5 frk3 3 ⟨h2,h3,h9,hh4,hh5,hh6,trivial⟩
       ·rcases h24 with h24|h24|h24|h24|h24
        ·rcases lt_or_ge u (6) with hh9|hh9
         ·exact FQ.f14 frk13 20 ⟨bad,h10,h11,h17.1,h20,h24,h28.1,h29,h3,h6,h9,hh1,hh5,hh6,hh9,trivial⟩
         ·exact FQ.f14 frk13 21 ⟨bad,h10,h17.2,h20,h24,h26.2,h28.1,h29,h3,h4,h6,h9,hh1,hh4,hh9,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
         ·exact FQ.f8 frk6 2 ⟨h10,h12.2,h24,h28.1,h29,h3,h4,h6,hh9,trivial⟩
         ·exact FQ.f13 frk11 14 ⟨bad,h10,h12.1,h20,h21,h28.1,h3,h6,h9,hh1,hh4,hh6,hh9,trivial⟩
        ·exact FQ.f2 frk0 7 ⟨h23,h24,hh3,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
         ·exact FQ.f10 frk8 0 ⟨h12.2,h17.2,h24,h26.2,h29,h3,h4,h6,hh3,hh4,hh9,trivial⟩
         ·exact FQ.f16 frk15 0 ⟨bad,h10,h12.1,h17.2,h2,h20,h21,h24,h26.2,h28.1,h3,h6,h9,hh1,hh3,hh4,hh9,trivial⟩
        ·exact FQ.f2 frk0 8 ⟨h23,h24,trivial⟩
     ·rcases lt_or_ge r (6) with hh5|hh5
      ·exact FQ.f12 frk10 7 ⟨bad,h1,h10,h20,h21,h25,h28.1,h29,h3,h6,hh1,hh4,hh5,trivial⟩
      ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
       ·exact FQ.f3 frk1 5 ⟨h12.2,h6,hh5,hh6,trivial⟩
       ·rcases lt_or_ge (u/2) (3) with hh7|hh7
        ·rcases lt_or_ge (g/8) (2) with hh9|hh9
         ·rcases h24 with h24|h24|h24|h24|h24
          ·exact FQ.f17 frk16 0 ⟨bad,h0,h1,h11,h12.1,h13.2,h15.2,h17.1,h19.2,h20,h24,h28.2,h6,h9,hh1,hh6,hh7,hh9,trivial⟩
          ·exact FQ.f2 frk0 9 ⟨h13.2,h24,hh9,trivial⟩
          ·exact FQ.f2 frk0 10 ⟨h23,h24,hh3,trivial⟩
          ·exact FQ.f3 frk1 6 ⟨h19.2,h24,hh3,hh7,trivial⟩
          ·exact FQ.f2 frk0 11 ⟨h23,h24,trivial⟩
         ·exact FQ.f16 frk15 1 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h19.2,h20,h21,h28.1,h3,h6,h9,hh1,hh7,hh9,trivial⟩
        ·rcases lt_or_ge k (7) with hh8|hh8
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·exact FQ.f17 frk16 1 ⟨bad,h1,h12.1,h13.2,h15.2,h17.2,h18,h19.1,h21,h26.2,h28.2,h29,h30,h9,hh6,hh7,hh8,hh9,trivial⟩
          ·exact FQ.f13 frk11 15 ⟨bad,h10,h13.1,h2,h20,h21,h28.1,h3,h4,h6,h9,hh1,hh8,hh9,trivial⟩
         ·rcases lt_or_ge r (7) with hh9|hh9
          ·exact FQ.f16 frk15 2 ⟨bad,h0,h1,h10,h12.1,h17.2,h18,h21,h26.2,h28.1,h29,h3,hh1,hh6,hh7,hh8,hh9,trivial⟩
          ·rcases lt_or_ge g (10) with hh10|hh10
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·rcases h31 with h31|h31
             ·exact FQ.f16 frk15 3 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h21,h26.2,h28.2,h30,h31,h6,hh11,hh7,hh8,hh9,trivial⟩
             ·exact FQ.f16 frk15 4 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h19.1,h21,h26.2,h28.2,h29,h31.2,h6,hh11,hh7,hh9,trivial⟩
            ·exact FQ.f2 frk0 12 ⟨h13.1,hh10,hh11,trivial⟩
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·exact FQ.f2 frk0 13 ⟨h13.2,hh10,hh11,trivial⟩
            ·rcases lt_or_ge r (11) with hh12|hh12
             ·exact FQ.f7 frk5 1 ⟨h10,h13.1,h28.1,h29,h3,h4,hh11,hh12,trivial⟩
             ·rcases lt_or_ge k (10) with hh13|hh13
              ·exact FQ.f13 frk11 16 ⟨bad,h10,h13.1,h2,h20,h21,h28.1,h3,h6,h9,hh1,hh11,hh12,hh13,trivial⟩
              ·rcases lt_or_ge (u/2) (5) with hh15|hh15
               ·rcases lt_or_ge ((r-e)/2) (6) with hh16|hh16
                ·exact FQ.f11 frk9 3 ⟨h10,h11,h12.2,h13.1,h17.1,h19.2,h28.1,h6,hh11,hh13,hh15,hh16,trivial⟩
                ·exact FQ.f16 frk15 5 ⟨bad,h0,h1,h10,h11,h12.1,h17.1,h19.2,h20,h21,h28.1,h3,h6,h9,hh1,hh15,hh16,trivial⟩
               ·rcases lt_or_ge e (1) with hh16|hh16
                ·rcases lt_or_ge ((r-e)/2) (6) with hh17|hh17
                 ·exact FQ.f3 frk1 7 ⟨h12.2,hh12,hh16,hh17,trivial⟩
                 ·rcases lt_or_ge (u/2) (6) with hh18|hh18
                  ·exact FQ.f16 frk15 6 ⟨bad,h0,h1,h10,h11,h12.1,h17.1,h19.2,h20,h21,h28.1,h3,h9,hh1,hh16,hh17,hh18,trivial⟩
                  ·exact FQ.f16 frk15 7 ⟨bad,h0,h1,h10,h12.1,h17.2,h18,h21,h26.2,h28.1,h29,h3,h9,hh1,hh16,hh17,hh18,trivial⟩
                ·rcases lt_or_ge i (1) with hh17|hh17
                 ·rcases lt_or_ge k (11) with hh18|hh18
                  ·exact FQ.f9 frk7 0 ⟨h17.2,h19.1,h2,h26.2,h3,h9,hh12,hh15,hh17,hh18,trivial⟩
                  ·rcases lt_or_ge u (11) with hh19|hh19
                   ·rcases lt_or_ge r (12) with hh20|hh20
                    ·exact FQ.f8 frk6 3 ⟨h10,h11,h13.1,h17.1,h28.1,hh11,hh18,hh19,hh20,trivial⟩
                    ·rcases lt_or_ge ((r-e)/2) (6) with hh21|hh21
                     ·exact FQ.f3 frk1 8 ⟨h12.2,h6,hh20,hh21,trivial⟩
                     ·rcases lt_or_ge g (18) with hh22|hh22
                      ·exact FQ.f15 frk14 10 ⟨bad,h0,h1,h11,h12.1,h17.1,h18,h21,h3,h6,h9,hh1,hh15,hh19,hh21,hh22,trivial⟩
                      ·exact FQ.f15 frk14 11 ⟨bad,h0,h1,h10,h11,h17.1,h18,h21,h28.1,h3,h6,h9,hh1,hh15,hh19,hh22,trivial⟩
                   ·rcases lt_or_ge (u/4) (3) with hh20|hh20
                    ·rcases lt_or_ge (g/8) (3) with hh21|hh21
                     ·rcases lt_or_ge k (12) with hh23|hh23
                      ·exact FQ.f9 frk7 1 ⟨h13.2,h17.2,h26.2,h30,hh12,hh16,hh17,hh19,hh21,hh23,trivial⟩
                      ·rcases lt_or_ge v (1) with hh24|hh24
                       ·exact FQ.f16 frk15 8 ⟨bad,h0,h1,h10,h11,h13.2,h17.1,h20,h21,h22.2,h28.1,h6,hh1,hh20,hh21,hh23,hh24,trivial⟩
                       ·exact FQ.f15 frk14 12 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h20,h21,h26.2,h28.2,h29,h6,h9,hh19,hh21,hh24,trivial⟩
                     ·exact FQ.f16 frk15 9 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h20,h21,h22.2,h28.1,h3,h6,h9,hh1,hh20,hh21,trivial⟩
                    ·rcases lt_or_ge w (25) with hh21|hh21
                     ·exact FQ.f15 frk14 13 ⟨bad,h0,h1,h10,h17.2,h20,h21,h23,h26.2,h28.1,h29,h30,h6,hh1,hh20,hh21,trivial⟩
                     ·rcases lt_or_ge (g/8) (3) with hh23|hh23
                      ·exact FQ.f13 frk11 17 ⟨bad,h0,h1,h13.2,h15.2,h20,h21,h28.2,h29,h30,h6,h9,hh21,hh23,trivial⟩
                      ·rcases lt_or_ge w (31) with hh24|hh24
                       ·exact FQ.f13 frk11 18 ⟨bad,h0,h1,h10,h13.1,h20,h21,h28.1,h4,h6,h9,hh1,hh23,hh24,trivial⟩
                       ·rcases lt_or_ge k (16) with hh25|hh25
                        ·exact FQ.f5 frk3 4 ⟨h2,h3,h9,hh17,hh24,hh25,trivial⟩
                        ·rcases lt_or_ge ((r-e)/2) (8) with hh27|hh27
                         ·exact FQ.f8 frk6 4 ⟨h10,h12.2,h13.1,h28.1,h30,h6,hh17,hh23,hh27,trivial⟩
                         ·rcases lt_or_ge (g/16) (2) with hh28|hh28
                          ·rcases lt_or_ge (g/8) (4) with hh29|hh29
                           ·rcases lt_or_ge (u/4) (4) with hh31|hh31
                            ·rcases lt_or_ge v (1) with hh32|hh32
                             ·exact FQ.f16 frk15 10 ⟨bad,h0,h1,h10,h11,h13.2,h17.1,h20,h21,h22.2,h28.1,h6,hh1,hh25,hh29,hh31,hh32,trivial⟩
                             ·exact FQ.f15 frk14 14 ⟨bad,h0,h11,h13.2,h17.1,h2,h20,h21,h22.2,h6,h9,hh1,hh24,hh29,hh31,hh32,trivial⟩
                            ·exact FQ.f17 frk16 2 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h20,h21,h23,h26.2,h28.2,h29,h30,h6,hh27,hh29,hh31,trivial⟩
                           ·exact FQ.f3 frk1 9 ⟨h13.1,h14.2,hh28,hh29,trivial⟩
                          ·rcases lt_or_ge ((r-e)/2) (11) with hh29|hh29
                           ·exact FQ.f8 frk6 5 ⟨h10,h12.2,h14.1,h28.1,h30,h6,hh17,hh28,hh29,trivial⟩
                           ·rcases lt_or_ge g (33) with hh31|hh31
                            ·exact FQ.f13 frk11 19 ⟨bad,h0,h1,h12.1,h15.2,h20,h21,h28.2,h29,h30,h6,h9,hh29,hh31,trivial⟩
                            ·rcases lt_or_ge (g/8) (5) with hh33|hh33
                             ·exact FQ.f2 frk0 14 ⟨h13.2,hh31,hh33,trivial⟩
                             ·rcases lt_or_ge r (27) with hh34|hh34
                              ·exact FQ.f7 frk5 2 ⟨h10,h13.1,h28.1,h30,hh16,hh17,hh33,hh34,trivial⟩
                              ·rcases lt_or_ge k (27) with hh35|hh35
                               ·exact FQ.f13 frk11 20 ⟨bad,h10,h13.1,h2,h20,h21,h28.1,h3,h6,h9,hh1,hh17,hh33,hh35,trivial⟩
                               ·rcases lt_or_ge w (53) with hh36|hh36
                                ·exact FQ.f13 frk11 21 ⟨bad,h0,h1,h10,h13.1,h20,h21,h28.1,h29,h6,h9,hh1,hh33,hh36,trivial⟩
                                ·rcases lt_or_ge u (27) with hh37|hh37
                                 ·exact FQ.f14 frk13 22 ⟨bad,h0,h1,h10,h11,h17.1,h20,h21,h28.1,h6,h9,hh1,hh35,hh36,hh37,trivial⟩
                                 ·rcases lt_or_ge g (41) with hh38|hh38
                                  ·rcases lt_or_ge k (28) with hh39|hh39
                                   ·exact FQ.f8 frk6 6 ⟨h17.2,h26.2,h30,hh16,hh17,hh34,hh37,hh38,hh39,trivial⟩
                                   ·exact FQ.f12 frk10 8 ⟨bad,h0,h1,h15.2,h20,h21,h28.2,h29,h30,h6,h9,hh38,hh39,trivial⟩
                                  ·rcases lt_or_ge (g/8) (6) with hh39|hh39
                                   ·exact FQ.f2 frk0 15 ⟨h13.2,hh38,hh39,trivial⟩
                                   ·rcases lt_or_ge ((r-e)/2) (16) with hh40|hh40
                                    ·exact FQ.f8 frk6 7 ⟨h10,h12.2,h13.1,h28.1,h30,h6,hh17,hh39,hh40,trivial⟩
                                    ·rcases lt_or_ge g (49) with hh42|hh42
                                     ·exact FQ.f13 frk11 22 ⟨bad,h0,h1,h12.1,h15.2,h20,h21,h28.2,h29,h30,h6,h9,hh40,hh42,trivial⟩
                                     ·rcases lt_or_ge (g/8) (7) with hh43|hh43
                                      ·exact FQ.f2 frk0 16 ⟨h13.2,hh42,hh43,trivial⟩
                                      ·rcases lt_or_ge r (38) with hh45|hh45
                                       ·exact FQ.f7 frk5 3 ⟨h10,h13.1,h28.1,h30,hh16,hh17,hh43,hh45,trivial⟩
                                       ·rcases lt_or_ge ((r-e)/2) (19) with hh46|hh46
                                        ·exact FQ.f3 frk1 10 ⟨h12.2,h6,hh45,hh46,trivial⟩
                                        ·rcases h31 with h31|h31
                                         ·rcases lt_or_ge k (39) with hh48|hh48
                                          ·exact FQ.f13 frk11 23 ⟨bad,h0,h10,h12.1,h20,h21,h28.1,h3,h6,h9,hh1,hh46,hh48,trivial⟩
                                          ·rcases lt_or_ge g (59) with hh49|hh49
                                           ·exact FQ.f12 frk10 9 ⟨bad,h0,h1,h12.1,h20,h21,h30,h31,h6,hh1,hh46,hh48,hh49,trivial⟩
                                           ·rcases lt_or_ge (g/8) (8) with hh50|hh50
                                            ·exact FQ.f2 frk0 17 ⟨h13.2,hh49,hh50,trivial⟩
                                            ·rcases lt_or_ge r (43) with hh51|hh51
                                             ·exact FQ.f7 frk5 4 ⟨h10,h13.1,h28.1,h30,hh16,hh17,hh50,hh51,trivial⟩
                                             ·rcases lt_or_ge (g/8) (9) with hh52|hh52
                                              ·exact FQ.f12 frk10 10 ⟨bad,h0,h1,h13.2,h20,h21,h30,h31,h6,h9,hh1,hh51,hh52,trivial⟩
                                              ·exact FQ.f13 frk11 24 ⟨bad,h0,h1,h10,h13.1,h20,h21,h28.1,h29,h30,h6,h9,hh1,hh52,trivial⟩
                                         ·exact FQ.f13 frk11 25 ⟨bad,h0,h1,h12.1,h15.2,h20,h21,h28.1,h29,h30,h31.1,h6,h9,hh46,trivial⟩
                 ·rcases lt_or_ge u (11) with hh18|hh18
                  ·exact FQ.f15 frk14 15 ⟨bad,h1,h10,h11,h17.1,h18,h21,h28.1,h4,h6,h9,hh1,hh13,hh15,hh17,hh18,trivial⟩
                  ·rcases lt_or_ge w (23) with hh19|hh19
                   ·exact FQ.f14 frk13 23 ⟨bad,h1,h10,h17.2,h20,h21,h26.2,h28.1,h4,h6,hh1,hh12,hh17,hh18,hh19,trivial⟩
                   ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                    ·exact FQ.f13 frk11 26 ⟨bad,h1,h13.2,h15.2,h20,h21,h28.2,h30,h4,h6,h9,hh17,hh19,hh20,trivial⟩
                    ·rcases lt_or_ge ((r-e)/2) (8) with hh21|hh21
                     ·exact FQ.f9 frk7 2 ⟨h10,h12.2,h13.1,h28.1,h29,h3,h4,h6,hh20,hh21,trivial⟩
                     ·rcases lt_or_ge k (17) with hh22|hh22
                      ·exact FQ.f13 frk11 27 ⟨bad,h10,h12.1,h20,h21,h28.1,h3,h6,h9,hh1,hh17,hh21,hh22,trivial⟩
                      ·rcases lt_or_ge w (36) with hh23|hh23
                       ·exact FQ.f12 frk10 11 ⟨bad,h1,h10,h20,h21,h28.1,h29,h4,h6,hh1,hh17,hh22,hh23,trivial⟩
                       ·rcases lt_or_ge ((r-e)/2) (9) with hh24|hh24
                        ·exact FQ.f6 frk4 1 ⟨h12.2,h29,h3,h4,h6,hh23,hh24,trivial⟩
                        ·rcases lt_or_ge k (19) with hh25|hh25
                         ·exact FQ.f13 frk11 28 ⟨bad,h10,h12.1,h20,h21,h28.1,h3,h6,h9,hh1,hh17,hh24,hh25,trivial⟩
                         ·rcases lt_or_ge w (40) with hh26|hh26
                          ·exact FQ.f12 frk10 12 ⟨bad,h1,h10,h20,h21,h28.1,h29,h4,h6,hh1,hh17,hh25,hh26,trivial⟩
                          ·rcases lt_or_ge ((r-e)/2) (10) with hh27|hh27
                           ·exact FQ.f6 frk4 2 ⟨h12.2,h29,h3,h4,h6,hh26,hh27,trivial⟩
                           ·rcases lt_or_ge k (21) with hh28|hh28
                            ·exact FQ.f13 frk11 29 ⟨bad,h10,h12.1,h20,h21,h28.1,h3,h6,h9,hh1,hh17,hh27,hh28,trivial⟩
                            ·rcases lt_or_ge r (22) with hh29|hh29
                             ·exact FQ.f12 frk10 13 ⟨bad,h1,h10,h20,h21,h28.1,h29,h3,h6,hh1,hh17,hh28,hh29,trivial⟩
                             ·rcases lt_or_ge ((r-e)/2) (11) with hh30|hh30
                              ·exact FQ.f3 frk1 11 ⟨h12.2,h6,hh29,hh30,trivial⟩
                              ·rcases lt_or_ge (u/4) (6) with hh31|hh31
                               ·exact FQ.f16 frk15 11 ⟨bad,h1,h10,h11,h12.1,h17.1,h20,h21,h22.2,h28.1,h3,h6,h9,hh1,hh17,hh30,hh31,trivial⟩
                               ·exact FQ.f15 frk14 16 ⟨bad,h1,h10,h17.2,h20,h21,h23,h26.2,h28.1,h29,h3,h6,h9,hh1,hh17,hh31,trivial⟩
   ·rcases lt_or_ge k (6) with hh3|hh3
    ·rcases lt_or_ge (u/4) (2) with hh4|hh4
     ·rcases lt_or_ge (u/4) (1) with hh5|hh5
      ·exact FQ.f15 frk14 17 ⟨bad,h0,h1,h10,h11,h17.1,h20,h22.2,h23,h25,h28.1,h3,h6,h9,hh1,hh5,trivial⟩
      ·rcases lt_or_ge (u/2) (2) with hh6|hh6
       ·exact FQ.f3 frk1 12 ⟨h19.2,h22.1,hh5,hh6,trivial⟩
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
         ·exact FQ.f7 frk5 5 ⟨h10,h12.2,h25,h28.1,h30,h6,hh8,hh9,trivial⟩
         ·rcases lt_or_ge g (9) with hh10|hh10
          ·exact FQ.f15 frk14 18 ⟨bad,h0,h1,h12.1,h17.2,h18,h23,h26.2,h3,h6,h9,hh1,hh10,hh3,hh6,hh9,trivial⟩
          ·exact FQ.f15 frk14 19 ⟨bad,h10,h17.2,h18,h2,h23,h26.2,h28.1,h3,h6,h9,hh1,hh10,hh3,hh6,hh8,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
         ·rcases h24 with h24|h24|h24|h24|h24
          ·rcases lt_or_ge k (5) with hh11|hh11
           ·exact FQ.f12 frk10 14 ⟨bad,h10,h20,h24,h25,h28.1,h29,h3,h6,h9,hh1,hh11,hh8,trivial⟩
           ·exact FQ.f13 frk11 30 ⟨bad,h1,h10,h12.2,h20,h24,h28.1,h29,h3,h6,hh1,hh11,hh8,hh9,trivial⟩
          ·exact FQ.f8 frk6 8 ⟨h10,h12.2,h24,h28.1,h29,h3,h4,h6,hh9,trivial⟩
          ·exact FQ.f2 frk0 18 ⟨h19.1,h24,hh6,trivial⟩
          ·exact FQ.f10 frk8 1 ⟨h12.2,h17.2,h24,h26.2,h29,h3,h4,h6,hh3,hh5,hh9,trivial⟩
          ·exact FQ.f17 frk16 3 ⟨bad,h10,h11,h12.2,h17.1,h18,h2,h23,h24,h25,h28.1,h3,h6,h9,hh1,hh4,hh6,hh9,trivial⟩
         ·exact FQ.f13 frk11 31 ⟨bad,h10,h12.1,h20,h23,h28.1,h3,h6,h9,hh1,hh3,hh8,hh9,trivial⟩
     ·exact FQ.f9 frk7 3 ⟨h17.2,h2,h22.1,h26.2,h29,h3,h4,h9,hh3,hh4,trivial⟩
    ·rcases lt_or_ge r (6) with hh4|hh4
     ·exact FQ.f12 frk10 15 ⟨bad,h1,h10,h20,h23,h25,h28.1,h29,h3,h6,hh1,hh3,hh4,trivial⟩
     ·rcases lt_or_ge (u/4) (2) with hh5|hh5
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
        ·exact FQ.f3 frk1 13 ⟨h12.2,h6,hh4,hh7,trivial⟩
        ·rcases lt_or_ge k (8) with hh8|hh8
         ·rcases lt_or_ge r (7) with hh9|hh9
          ·exact FQ.f14 frk13 24 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h23,h28.2,h29,h30,h9,hh6,hh7,hh9,trivial⟩
          ·rcases lt_or_ge (u/4) (1) with hh10|hh10
           ·exact FQ.f15 frk14 20 ⟨bad,h0,h1,h10,h11,h17.1,h20,h22.2,h23,h25,h28.1,h6,h9,hh1,hh10,hh3,trivial⟩
           ·rcases lt_or_ge (u/2) (2) with hh11|hh11
            ·exact FQ.f3 frk1 14 ⟨h19.2,h22.1,hh10,hh11,trivial⟩
            ·rcases h24 with h24|h24|h24|h24|h24
             ·rcases lt_or_ge (a/2) (1) with hh13|hh13
              ·exact FQ.f13 frk11 32 ⟨bad,h0,h1,h13.2,h15.2,h20,h24,h28.2,h29,h6,h9,hh13,hh6,hh9,trivial⟩
              ·rcases lt_or_ge w (12) with hh14|hh14
               ·exact FQ.f12 frk10 16 ⟨bad,h0,h1,h15.1,h20,h24,h28.1,h29,h6,h9,hh13,hh14,hh9,trivial⟩
               ·rcases lt_or_ge u (6) with hh18|hh18
                ·exact FQ.f14 frk13 25 ⟨bad,h0,h1,h11,h13.2,h17.1,h20,h24,h6,h9,hh13,hh14,hh18,hh3,hh6,trivial⟩
                ·rcases h31 with h31|h31
                 ·exact FQ.f14 frk13 26 ⟨bad,h0,h1,h13.2,h17.2,h20,h24,h26.2,h30,h31,h6,hh13,hh18,hh6,hh9,trivial⟩
                 ·exact FQ.f2 frk0 19 ⟨h15.1,h31.2,hh13,trivial⟩
             ·exact FQ.f2 frk0 20 ⟨h13.2,h24,hh6,trivial⟩
             ·exact FQ.f2 frk0 21 ⟨h19.1,h24,hh11,trivial⟩
             ·rcases h31 with h31|h31
              ·exact FQ.f16 frk15 12 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h20,h23,h24,h26.2,h28.2,h30,h31,h6,hh10,hh6,hh9,trivial⟩
              ·exact FQ.f9 frk7 4 ⟨h13.2,h17.2,h24,h26.2,h28.2,h31.2,hh10,hh6,hh8,hh9,trivial⟩
             ·exact FQ.f16 frk15 13 ⟨bad,h0,h1,h10,h11,h17.1,h18,h23,h24,h28.1,h6,h9,hh1,hh11,hh3,hh5,hh9,trivial⟩
         ·exact FQ.f13 frk11 33 ⟨bad,h0,h1,h13.2,h15.2,h20,h23,h28.2,h29,h30,h6,h9,hh6,hh8,trivial⟩
       ·exact FQ.f16 frk15 14 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h20,h22.2,h23,h28.1,h3,h6,h9,hh1,hh5,hh6,trivial⟩
      ·rcases lt_or_ge (u/2) (4) with hh6|hh6
       ·exact FQ.f3 frk1 15 ⟨h19.2,h22.1,hh5,hh6,trivial⟩
       ·rcases lt_or_ge w (15) with hh7|hh7
        ·exact FQ.f15 frk14 21 ⟨bad,h0,h1,h10,h17.2,h18,h19.1,h23,h26.2,h28.1,h29,h30,h6,hh1,hh6,hh7,trivial⟩
        ·rcases lt_or_ge r (8) with hh8|hh8
         ·exact FQ.f15 frk14 22 ⟨bad,h1,h10,h17.2,h18,h19.1,h23,h26.2,h28.1,h29,h3,h6,hh1,hh6,hh7,hh8,trivial⟩
         ·rcases lt_or_ge e (1) with hh10|hh10
          ·exact FQ.f15 frk14 23 ⟨bad,h0,h1,h10,h17.2,h18,h23,h26.2,h28.1,h29,h3,h9,hh1,hh10,hh6,hh8,trivial⟩
          ·rcases lt_or_ge (g/8) (2) with hh11|hh11
           ·exact FQ.f16 frk15 15 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h23,h26.2,h28.2,h29,h30,h6,h9,hh11,hh6,hh7,trivial⟩
           ·rcases lt_or_ge r (11) with hh12|hh12
            ·exact FQ.f7 frk5 6 ⟨h10,h13.1,h28.1,h29,h3,h4,hh11,hh12,trivial⟩
            ·rcases lt_or_ge (u/2) (5) with hh13|hh13
             ·exact FQ.f16 frk15 16 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h19.2,h20,h23,h28.1,h3,h6,h9,hh1,hh11,hh13,trivial⟩
             ·rcases lt_or_ge k (11) with hh14|hh14
              ·rcases lt_or_ge i (1) with hh15|hh15
               ·exact FQ.f9 frk7 5 ⟨h17.2,h19.1,h2,h26.2,h3,h9,hh12,hh13,hh14,hh15,trivial⟩
               ·exact FQ.f12 frk10 17 ⟨bad,h10,h20,h23,h28.1,h3,h6,h9,hh1,hh12,hh14,hh15,trivial⟩
              ·rcases lt_or_ge (u/4) (3) with hh15|hh15
               ·rcases lt_or_ge r (12) with hh16|hh16
                ·rcases lt_or_ge u (11) with hh17|hh17
                 ·exact FQ.f8 frk6 9 ⟨h10,h11,h13.1,h17.1,h28.1,hh11,hh14,hh16,hh17,trivial⟩
                 ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                  ·rcases lt_or_ge w (22) with hh20|hh20
                   ·rcases h31 with h31|h31
                    ·exact FQ.f14 frk13 27 ⟨bad,h0,h1,h10,h17.2,h20,h23,h26.2,h28.1,h31,h6,hh1,hh12,hh17,hh20,trivial⟩
                    ·exact FQ.f5 frk3 5 ⟨h13.1,h28.1,h31.1,hh11,hh16,hh20,trivial⟩
                   ·rcases lt_or_ge i (1) with hh21|hh21
                    ·exact FQ.f6 frk4 3 ⟨h13.2,h30,hh10,hh16,hh18,hh20,hh21,trivial⟩
                    ·exact FQ.f15 frk14 24 ⟨bad,h1,h11,h13.2,h17.1,h20,h22.2,h23,h29,h4,h6,hh1,hh14,hh15,hh18,hh21,trivial⟩
                  ·exact FQ.f7 frk5 7 ⟨h10,h13.1,h28.1,h29,h3,h4,hh16,hh18,trivial⟩
                ·rcases lt_or_ge ((r-e)/2) (6) with hh17|hh17
                 ·exact FQ.f3 frk1 16 ⟨h12.2,h6,hh16,hh17,trivial⟩
                 ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                  ·exact FQ.f17 frk16 4 ⟨bad,h0,h1,h11,h12.1,h13.2,h15.2,h17.1,h20,h22.2,h23,h28.2,h29,h6,h9,hh15,hh17,hh18,trivial⟩
                  ·exact FQ.f16 frk15 17 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h20,h22.2,h23,h28.1,h3,h6,h9,hh1,hh15,hh18,trivial⟩
               ·rcases lt_or_ge (u/2) (6) with hh16|hh16
                ·exact FQ.f3 frk1 17 ⟨h19.2,h22.1,hh15,hh16,trivial⟩
                ·rcases lt_or_ge w (23) with hh17|hh17
                 ·exact FQ.f15 frk14 25 ⟨bad,h0,h1,h10,h17.2,h18,h19.1,h23,h26.2,h28.1,h29,h30,h6,hh1,hh16,hh17,trivial⟩
                 ·rcases lt_or_ge r (12) with hh18|hh18
                  ·exact FQ.f15 frk14 26 ⟨bad,h1,h10,h17.2,h18,h19.1,h23,h26.2,h28.1,h29,h3,h6,hh1,hh16,hh17,hh18,trivial⟩
                  ·rcases lt_or_ge ((r-e)/2) (6) with hh19|hh19
                   ·exact FQ.f3 frk1 18 ⟨h12.2,h6,hh18,hh19,trivial⟩
                   ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                    ·exact FQ.f17 frk16 5 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h19.1,h23,h26.2,h28.2,h29,h30,h6,hh16,hh19,hh20,trivial⟩
                    ·rcases lt_or_ge ((r-e)/2) (8) with hh21|hh21
                     ·exact FQ.f9 frk7 6 ⟨h10,h12.2,h13.1,h28.1,h29,h3,h4,h6,hh20,hh21,trivial⟩
                     ·rcases lt_or_ge k (16) with hh22|hh22
                      ·exact FQ.f13 frk11 34 ⟨bad,h0,h10,h12.1,h20,h23,h28.1,h3,h6,h9,hh1,hh21,hh22,trivial⟩
                      ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                       ·rcases lt_or_ge (g/8) (4) with hh24|hh24
                        ·rcases lt_or_ge u (16) with hh26|hh26
                         ·rcases h31 with h31|h31
                          ·exact FQ.f15 frk14 27 ⟨bad,h0,h1,h10,h11,h13.2,h17.1,h20,h23,h28.1,h31,h6,hh1,hh22,hh24,hh26,trivial⟩
                          ·exact FQ.f15 frk14 28 ⟨bad,h0,h1,h11,h13.1,h17.1,h20,h23,h28.1,h31.1,h6,h9,hh1,hh20,hh22,hh26,trivial⟩
                         ·rcases lt_or_ge (u/2) (8) with hh27|hh27
                          ·exact FQ.f2 frk0 22 ⟨h19.2,hh26,hh27,trivial⟩
                          ·rcases lt_or_ge k (17) with hh28|hh28
                           ·exact FQ.f17 frk16 6 ⟨bad,h12.1,h13.2,h15.2,h17.2,h18,h2,h23,h26.2,h28.2,h3,h6,h9,hh21,hh24,hh26,hh27,hh28,trivial⟩
                           ·rcases h31 with h31|h31
                            ·exact FQ.f17 frk16 7 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h23,h26.2,h28.2,h30,h31,h6,hh21,hh24,hh27,hh28,trivial⟩
                            ·rcases lt_or_ge v (1) with hh30|hh30
                             ·exact FQ.f17 frk16 8 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h23,h26.2,h28.2,h31.2,hh10,hh21,hh24,hh27,hh28,hh30,trivial⟩
                             ·exact FQ.f15 frk14 29 ⟨bad,h0,h1,h17.2,h18,h23,h26.2,h28.1,h29,h31.1,h6,h9,hh1,hh26,hh27,hh30,trivial⟩
                        ·exact FQ.f3 frk1 19 ⟨h13.1,h14.2,hh23,hh24,trivial⟩
                       ·rcases lt_or_ge r (22) with hh24|hh24
                        ·exact FQ.f13 frk11 35 ⟨bad,h1,h10,h14.1,h20,h23,h28.1,h29,h3,h6,h9,hh1,hh23,hh24,trivial⟩
                        ·rcases lt_or_ge ((r-e)/2) (11) with hh25|hh25
                         ·exact FQ.f3 frk1 20 ⟨h12.2,h6,hh24,hh25,trivial⟩
                         ·rcases lt_or_ge (g/8) (5) with hh26|hh26
                          ·exact FQ.f14 frk13 28 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h23,h28.2,h29,h30,h6,h9,hh25,hh26,trivial⟩
                          ·rcases lt_or_ge k (27) with hh27|hh27
                           ·exact FQ.f13 frk12 0 ⟨bad,h10,h13.1,h2,h20,h23,h28.1,h29,h3,h6,h9,hh1,hh26,hh27,trivial⟩
                           ·rcases lt_or_ge u (27) with hh29|hh29
                            ·exact FQ.f15 frk14 30 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h20,h23,h28.1,h6,h9,hh1,hh26,hh27,hh29,trivial⟩
                            ·rcases lt_or_ge g (41) with hh30|hh30
                             ·rcases lt_or_ge k (28) with hh31|hh31
                              ·exact FQ.f14 frk13 29 ⟨bad,h1,h15.2,h17.2,h20,h23,h26.2,h28.2,h29,h30,h6,hh1,hh29,hh30,hh31,trivial⟩
                              ·exact FQ.f12 frk10 18 ⟨bad,h0,h1,h15.2,h20,h23,h28.2,h29,h30,h6,h9,hh30,hh31,trivial⟩
                             ·rcases lt_or_ge (g/8) (6) with hh31|hh31
                              ·exact FQ.f2 frk0 23 ⟨h13.2,hh30,hh31,trivial⟩
                              ·rcases lt_or_ge w (64) with hh32|hh32
                               ·exact FQ.f13 frk12 1 ⟨bad,h0,h1,h10,h13.1,h20,h23,h28.1,h29,h6,h9,hh1,hh31,hh32,trivial⟩
                               ·rcases lt_or_ge ((r-e)/2) (16) with hh33|hh33
                                ·exact FQ.f13 frk12 2 ⟨bad,h1,h10,h12.2,h20,h23,h28.1,h29,h3,h6,h9,hh1,hh32,hh33,trivial⟩
                                ·rcases lt_or_ge a (1) with hh35|hh35
                                 ·rcases lt_or_ge g (50) with hh36|hh36
                                  ·exact FQ.f13 frk12 3 ⟨bad,h0,h1,h12.1,h20,h23,h28.2,h29,h6,h9,hh1,hh33,hh35,hh36,trivial⟩
                                  ·rcases lt_or_ge (g/8) (7) with hh37|hh37
                                   ·exact FQ.f2 frk0 24 ⟨h13.2,hh36,hh37,trivial⟩
                                   ·rcases lt_or_ge ((r-e)/2) (19) with hh39|hh39
                                    ·exact FQ.f14 frk13 30 ⟨bad,h1,h10,h12.2,h13.1,h20,h23,h28.1,h29,h3,h6,h9,hh1,hh37,hh39,trivial⟩
                                    ·exact FQ.f13 frk12 4 ⟨bad,h0,h1,h10,h12.1,h20,h23,h28.1,h29,h30,h6,h9,hh1,hh39,trivial⟩
                                 ·exact FQ.f13 frk12 5 ⟨bad,h0,h1,h12.1,h20,h23,h28.1,h29,h30,h6,h9,hh1,hh33,hh35,trivial⟩
end ProximityPrize.SubmissionBinaryLower.T60
