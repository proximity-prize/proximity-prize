import ProximityPrize.SubmissionBinaryLower.TThird60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 0))
private noncomputable def fr2:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 0))) (.v 1))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr5:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr8:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 41 (.v 0)) (.mul 27 (.v 1))) (.mul (-23) (.v 2))) (.mul (-27) (.v 3))) (.mul (-15) (.v 4))) (.mul 123 (.v 5))) (.mul (-36) (.v 6))) (.mul (-81) (.v 7))) (.mul 9 (.mul 2 (.v 8)))) (.mul 4 (.mul 2 (.v 9)))) (.mul 10 (.mul 16 (.v 10)))) (.mul 16 (.v 11))))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.k 2) (.v 11))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.v 3))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr19:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def fr20:FQ.R:=.lt (.v 8) (.k 0)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 3)) (.v 4)) (.k 1))
private noncomputable def fr23:FQ.R:=.lt (.sub (.v 0) (.v 1)) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 12) (.v 13))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.v 0) (.v 5))
private noncomputable def fr27:FQ.R:=.lt (.sub (.v 12) (.v 13)) (.k 0)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 1)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 12)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 13) (.v 14))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr35:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 3)) (.mul 4 (.v 7))) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr38:FQ.R:=.lt (.sub (.v 13) (.v 14)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 12) (.v 13))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr40:FQ.R:=.le (.k 1) (.sub (.v 12) (.v 13))
private noncomputable def fr41:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 12))))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 13) (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr49:FQ.R:=.lt (.v 15) (.k 0)
private noncomputable def fr50:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def fr52:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def fr53:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 1))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 13) (.v 14))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.sub (.v 13) (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.v 6) (.v 5))
private noncomputable def fr60:FQ.R:=.lt (.sub (.v 3) (.v 4)) (.k 0)
private noncomputable def fr61:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 8))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 41 (.v 0)) (.mul 27 (.v 1))) (.mul 13 (.v 2))) (.mul (-27) (.v 3))) (.mul (-15) (.v 4))) (.mul 123 (.v 5))) (.mul (-36) (.v 6))) (.mul (-81) (.v 7))) (.mul 9 (.mul 2 (.v 8)))) (.mul 4 (.mul 2 (.v 9)))) (.mul 10 (.mul 16 (.v 10)))) (.mul 16 (.v 11))))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 8))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 1)) (.mul 2 (.v 4)))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr70:FQ.R:=.lt (.v 14) (.k 1)
private noncomputable def fr71:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 12)) (.v 13)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 12)) (.mul 2 (.v 14)))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr74:FQ.R:=.le (.k 1) (.v 14)
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.mul 2 (.v 4)))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 12)) (.v 1))
private noncomputable def fr81:FQ.R:=.lt (.v 15) (.k 1)
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def fr83:FQ.R:=.lt (.v 0) (.k 5)
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 12)) (.v 1))
private noncomputable def fr86:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def fr87:FQ.R:=.lt (.v 3) (.k 10)
private noncomputable def fr88:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13))))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 14))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 14)) (.v 1))
private noncomputable def fr92:FQ.R:=.lt (.v 13) (.k 5)
private noncomputable def fr93:FQ.R:=.le (.k 10) (.v 3)
private noncomputable def fr94:FQ.R:=.lt (.v 15) (.k 4)
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13)))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr97:FQ.R:=.le (.k 5) (.v 13)
private noncomputable def fr98:FQ.R:=.lt (.v 14) (.k 4)
private noncomputable def fr99:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr100:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def fr101:FQ.R:=.le (.k 4) (.v 0)
private noncomputable def fr102:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr103:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def fr104:FQ.R:=.lt (.v 3) (.k 15)
private noncomputable def fr105:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 8 (.v 1))))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 12)))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 10))) (.v 4))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 14)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr112:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr113:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 2))) (.k 2))
private noncomputable def fr116:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def fr117:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.v 13) (.mul 2 (.v 15)))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr120:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr121:FQ.R:=.lt (.v 0) (.k 7)
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 13))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 13)) (.v 1))
private noncomputable def fr125:FQ.R:=.le (.k 7) (.v 0)
private noncomputable def fr126:FQ.R:=.lt (.v 14) (.k 7)
private noncomputable def fr127:FQ.R:=.le (.k 7) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 1))) (.k 1))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 1)) (.v 0))
private noncomputable def fr130:FQ.R:=.le (.k 15) (.v 3)
private noncomputable def fr131:FQ.R:=.lt (.v 15) (.k 3)
private noncomputable def fr132:FQ.R:=.lt (.v 9) (.k 3)
private noncomputable def fr133:FQ.R:=.le (.k 0) (.neg (.sub (.v 1) (.mul 8 (.v 2))))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 0)) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 8)) (.mul 2 (.v 1))) (.v 4)) (.v 7))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 6)) (.v 8)) (.mul 4 (.v 11))) (.mul 3 (.v 12))) (.v 10))
private noncomputable def fr139:FQ.R:=.lt (.v 3) (.k 4)
private noncomputable def fr140:FQ.R:=.lt (.v 9) (.k 4)
private noncomputable def fr141:FQ.R:=.le (.k 15) (.v 8)
private noncomputable def fr142:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 13)))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.v 14) (.mul 2 (.v 9)))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1))
private noncomputable def fr147:FQ.R:=.lt (.v 16) (.k 4)
private noncomputable def fr148:FQ.R:=.le (.k 3) (.v 9)
private noncomputable def fr149:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fr150:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr151:FQ.R:=.le (.k 4) (.v 15)
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.v 13) (.mul 2 (.v 9)))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 13)) (.v 1))
private noncomputable def fr154:FQ.R:=.le (.k 4) (.v 9)
private noncomputable def fr155:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr157:FQ.R:=.le (.k 4) (.v 1)
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.v 5)) (.v 3))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 12))))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 15)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.mul 4 (.v 16))) (.k 2))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr163:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr164:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 8))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 3))
private noncomputable def fr167:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 13))))
private noncomputable def fr169:FQ.R:=.le (.k 4) (.v 12)
private noncomputable def fr170:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def fr171:FQ.R:=.le (.k 0) (.add (.v 11) (.k 1))
private noncomputable def fr172:FQ.R:=.lt (.v 0) (.k 6)
private noncomputable def fr173:FQ.R:=.le (.k 6) (.v 0)
private noncomputable def fr174:FQ.R:=.lt (.v 14) (.k 5)
private noncomputable def fr175:FQ.R:=.lt (.v 9) (.k 2)
private noncomputable def fr176:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr177:FQ.R:=.lt (.v 3) (.k 13)
private noncomputable def fr178:FQ.R:=.le (.k 13) (.v 3)
private noncomputable def fr179:FQ.R:=.lt (.v 12) (.k 5)
private noncomputable def fr180:FQ.R:=.lt (.v 14) (.k 6)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 1)) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.v 0)) (.mul 2 (.v 6)))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 8))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 8))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.mul 4 (.v 9))) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr187:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr188:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def fr189:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def fr190:FQ.R:=.lt (.v 2) (.k 8)
private noncomputable def fr191:FQ.R:=.le (.k 8) (.v 0)
private noncomputable def fr192:FQ.R:=.lt (.v 3) (.k 16)
private noncomputable def fr193:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr195:FQ.R:=.le (.k 4) (.v 16)
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.k 2)) (.v 13))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 13)) (.v 12)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.mul 2 (.v 8)))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.k 2)) (.v 12))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 12))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 12)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 3))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 13)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 1)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 2)) (.mul 4 (.v 7)))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 8))) (.v 0)) (.v 4))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.mul 4 (.v 9))) (.mul 3 (.v 10))) (.v 6))
private noncomputable def fr209:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def fr210:FQ.R:=.lt (.v 4) (.k 8)
private noncomputable def fr211:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 14)) (.mul 4 (.v 15)))
private noncomputable def fr212:FQ.R:=.le (.k 8) (.v 1)
private noncomputable def fr213:FQ.R:=.le (.k 1) (.v 15)
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 15)) (.mul 4 (.v 16)))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1)))
private noncomputable def fr216:FQ.R:=.lt (.v 16) (.k 1)
private noncomputable def fr217:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 14)))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr219:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fr220:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 14))))
private noncomputable def fr221:FQ.R:=.lt (.v 16) (.k 3)
private noncomputable def fr222:FQ.R:=.lt (.v 14) (.k 3)
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.mul 4 (.v 16))) (.k 1))
private noncomputable def fr224:FQ.R:=.le (.k 1) (.v 16)
private noncomputable def fr225:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr226:FQ.R:=.lt (.v 3) (.k 11)
private noncomputable def fr227:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def fr228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.mul 4 (.v 1))) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr229:FQ.R:=.lt (.v 2) (.k 6)
private noncomputable def fr230:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def fr231:FQ.R:=.le (.k 11) (.v 3)
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 0)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 1))) (.v 8)) (.v 5)))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr236:FQ.R:=.le (.k 6) (.v 4)
private noncomputable def fr237:FQ.R:=.lt (.v 7) (.k 3)
private noncomputable def fr238:FQ.R:=.le (.k 11) (.v 6)
private noncomputable def fr239:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def fr240:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 7)))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 5)) (.v 8)) (.mul 4 (.v 9))) (.v 6))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 0)) (.mul 4 (.v 5))) (.mul 2 (.v 10))) (.mul 5 (.v 8))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def fr244:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr245:FQ.R:=.lt (.v 4) (.k 7)
private noncomputable def fr246:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def fr247:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 9))
private noncomputable def fr248:FQ.R:=.lt (.v 4) (.k 6)
private noncomputable def fr249:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 5)) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 5))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.sub (.v 14) (.mul 2 (.v 16)))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 13)) (.v 1)))
private noncomputable def fr253:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr254:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr256:FQ.R:=.lt (.v 15) (.k 7)
private noncomputable def fr257:FQ.R:=.le (.k 7) (.v 14)
private noncomputable def fr258:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 8 (.v 1)))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 2))) (.v 0))
private noncomputable def fr260:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr261:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def fr262:FQ.R:=.lt (.v 4) (.k 20)
private noncomputable def fr263:FQ.R:=.le (.k 20) (.v 0)
private noncomputable def fr264:FQ.R:=.lt (.v 0) (.k 16)
private noncomputable def fr265:FQ.R:=.lt (.v 3) (.k 32)
private noncomputable def fr266:FQ.R:=.le (.k 16) (.v 0)
private noncomputable def fr267:FQ.R:=.le (.k 32) (.v 3)
private noncomputable def fr268:FQ.R:=.lt (.v 15) (.k 8)
private noncomputable def fr269:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.mul 4 (.v 17))) (.k 1))
private noncomputable def fr270:FQ.R:=.le (.k 8) (.v 16)
private noncomputable def fr271:FQ.R:=.le (.k 4) (.v 17)
private noncomputable def fr272:FQ.R:=.lt (.v 12) (.k 4)
private noncomputable def fr273:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr274:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def fr275:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 9))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 2) (.mul 2 (.v 1))) (.v 0)) (.v 3))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.mul 4 (.v 5))) (.v 2))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 4)) (.v 5))
private noncomputable def fr279:FQ.R:=.lt (.v 3) (.k 6)
private noncomputable def fr280:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 8))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 7))) (.v 0)) (.v 4))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 8))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.mul 4 (.v 8))) (.mul 3 (.v 9))) (.v 6))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 9))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 7)) (.v 2))
private noncomputable def fr287:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def fr288:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def fr289:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fr290:FQ.R:=.lt (.v 15) (.k 2)
private noncomputable def fr291:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 6)))
private noncomputable def fr293:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fr294:FQ.R:=.lt (.v 5) (.k 10)
private noncomputable def fr295:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.mul 4 (.v 6))) (.mul 3 (.v 7))) (.v 5))
private noncomputable def fr296:FQ.R:=.le (.k 6) (.v 3)
private noncomputable def fr297:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 6))
private noncomputable def fr298:FQ.R:=.lt (.v 2) (.k 5)
private noncomputable def fr299:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 14))))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 15))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 16)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 16)) (.mul 4 (.v 17)))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 15)) (.v 1)))
private noncomputable def fr304:FQ.R:=.lt (.v 17) (.k 1)
private noncomputable def fr305:FQ.R:=.le (.k 4) (.v 13)
private noncomputable def fr306:FQ.R:=.lt (.v 14) (.k 2)
private noncomputable def fr307:FQ.R:=.lt (.v 16) (.k 2)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 16)) (.v 14))
private noncomputable def fr309:FQ.R:=.lt (.v 1) (.k 7)
private noncomputable def fr310:FQ.R:=.le (.k 7) (.v 1)
private noncomputable def fr311:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 15)) (.v 14))
private noncomputable def fr312:FQ.R:=.lt (.v 3) (.k 9)
private noncomputable def fr313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 0)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr314:FQ.R:=.le (.k 9) (.v 4)
private noncomputable def fr315:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def fr316:FQ.R:=.le (.k 9) (.v 3)
private noncomputable def fr317:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 17)) (.v 14))
private noncomputable def fr318:FQ.R:=.lt (.v 17) (.k 2)
private noncomputable def fr319:FQ.R:=.lt (.v 15) (.k 5)
private noncomputable def fr320:FQ.R:=.le (.k 0) (.neg (.sub (.v 3) (.mul 8 (.v 4))))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 7) (.mul 2 (.v 3))) (.v 6)) (.v 0)))
private noncomputable def fr324:FQ.R:=.le (.k 11) (.v 7)
private noncomputable def fr325:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def fr326:FQ.R:=.lt (.v 4) (.k 2)
private noncomputable def fr327:FQ.R:=.le (.k 5) (.v 14)
private noncomputable def fr328:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def fr329:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 0)) (.v 1))
private noncomputable def fr330:FQ.R:=.le (.k 5) (.v 1)
private noncomputable def fr331:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 4 (.v 2)))
private noncomputable def fr333:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def fr334:FQ.R:=.lt (.v 1) (.k 4)
private noncomputable def fr335:FQ.R:=.lt (.v 4) (.k 23)
private noncomputable def fr336:FQ.R:=.le (.k 23) (.v 4)
private noncomputable def fr337:FQ.R:=.lt (.v 1) (.k 16)
private noncomputable def fr338:FQ.R:=.le (.k 16) (.v 1)
private noncomputable def fr339:FQ.R:=.le (.k 8) (.v 14)
private noncomputable def fr340:FQ.R:=.lt (.v 4) (.k 25)
private noncomputable def fr341:FQ.R:=.le (.k 25) (.v 0)
private noncomputable def frc0:List FQ.C:=[⟨[fr114,fr101],[1,1]⟩,⟨[fr114,fr101],[1,1]⟩,⟨[fr114,fr101],[1,1]⟩,⟨[fr114,fr86],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr3,fr4,fr5],[1,1,16]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr3,fr63,fr5],[1,1,16]⟩,⟨[fr99,fr100,fr101],[1,2,1]⟩,⟨[fr102,fr103,fr101],[1,4,1]⟩,⟨[fr105,fr106,fr100],[1,1,8]⟩,⟨[fr128,fr129],[1,1]⟩,⟨[fr105,fr106,fr100],[1,1,8]⟩,⟨[fr128,fr129],[1,1]⟩,⟨[fr99,fr173,fr117],[1,1,2]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr3,fr63,fr5],[1,1,16]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr3,fr63,fr5],[1,1,16]⟩,⟨[fr105,fr106,fr100],[1,1,8]⟩,⟨[fr128,fr114,fr239],[1,1,4]⟩,⟨[fr128,fr129],[1,1]⟩,⟨[fr105,fr263,fr117],[1,1,8]⟩,⟨[fr105,fr106,fr100],[1,1,8]⟩,⟨[fr99,fr101,fr100],[1,1,2]⟩,⟨[fr105,fr106,fr100],[1,1,8]⟩,⟨[fr102,fr101,fr103],[1,1,4]⟩,⟨[fr102,fr86,fr103],[1,1,4]⟩,⟨[fr105,fr106,fr100],[1,1,8]⟩,⟨[fr329,fr330,fr19],[1,1,4]⟩,⟨[fr105,fr341,fr334],[1,1,8]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr6,fr7,fr0,fr8],[1,1,1,2]⟩,⟨[fr99,fr115,fr116,fr117],[1,1,4,2]⟩,⟨[fr155,fr156,fr157,fr142],[1,1,2,4]⟩,⟨[fr99,fr115,fr117,fr116],[1,1,2,4]⟩,⟨[fr258,fr259,fr260,fr61],[1,1,8,16]⟩,⟨[fr155,fr156,fr212,fr167],[1,1,2,4]⟩,⟨[fr258,fr259,fr157,fr142],[1,1,8,16]⟩,⟨[fr99,fr115,fr116,fr117],[1,1,4,2]⟩,⟨[fr288,fr4,fr289,fr172],[1,1,2,1]⟩,⟨[fr99,fr115,fr116,fr117],[1,1,4,2]⟩,⟨[fr99,fr115,fr116,fr117],[1,1,4,2]⟩,⟨[fr6,fr7,fr173,fr315],[1,1,1,2]⟩,⟨[fr99,fr115,fr116,fr117],[1,1,4,2]⟩,⟨[fr99,fr115,fr116,fr117],[1,1,4,2]⟩,⟨[fr258,fr259,fr260,fr61],[1,1,8,16]⟩,⟨[fr99,fr332,fr333,fr334],[1,1,4,2]⟩,⟨[fr258,fr259,fr260,fr61],[1,1,8,16]⟩,⟨[fr258,fr259,fr157,fr142],[1,1,8,16]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr6,fr165,fr166,fr7,fr167],[1,1,1,1,2]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr21,fr22,fr23],[1,1,2]⟩,⟨[fr28,fr29,fr30],[1,1,2]⟩,⟨[fr21,fr22,fr23],[1,1,2]⟩,⟨[fr21,fr22,fr23],[1,1,2]⟩,⟨[fr28,fr29,fr30],[1,1,2]⟩,⟨[fr0,fr4,fr228,fr229,fr230,fr231],[1,4,1,2,3,1]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr28,fr54,fr29,fr24],[1,2,1,4]⟩,⟨[fr0,fr275,fr276,fr277,fr24,fr278,fr279],[1,2,1,1,5,1,3]⟩,⟨[fr0,fr275,fr276,fr277,fr24,fr278,fr279],[1,2,1,1,5,1,3]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr6,fr58,fr59,fr7,fr60,fr61],[1,1,1,1,2,2]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr291,fr292,fr281,fr280,fr282,fr279,fr293,fr294],[1,1,2,2,1,1,1,4,2]⟩,⟨[fr181,fr24,fr184,fr119,fr295,fr229,fr86,fr209,fr296],[1,1,1,4,1,3,2,3,1]⟩,⟨[fr181,fr24,fr184,fr119,fr297,fr295,fr86,fr298,fr296],[1,1,1,7,3,1,2,3,1]⟩,⟨[fr0,fr313,fr24,fr184,fr119,fr297,fr295,fr279,fr314],[2,2,1,4,7,3,1,2,3]⟩,⟨[fr288,fr320,fr321,fr322,fr323,fr289,fr324,fr325,fr326],[1,2,1,1,1,2,1,2,16]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr133,fr232,fr233,fr234,fr235,fr236,fr237,fr142,fr238],[1,2,1,2,1,1,1,4,16,2]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr4,fr205,fr119,fr280,fr281,fr282,fr37,fr283,fr284,fr248],[3,2,2,1,4,6,3,7,3,1,5]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr181,fr182,fr33,fr183,fr184,fr185,fr17,fr186,fr187,fr188,fr189,fr190],[1,2,1,1,1,1,4,1,4,3,2,3]⟩,⟨[fr0,fr4,fr205,fr119,fr206,fr183,fr207,fr17,fr208,fr209,fr210,fr188],[3,2,2,1,4,6,3,4,1,16,5,3]⟩,⟨[fr105,fr240,fr241,fr43,fr242,fr17,fr243,fr18,fr244,fr100,fr245,fr246],[4,6,12,6,1,4,1,2,24,32,6,6]⟩,⟨[fr105,fr240,fr241,fr43,fr242,fr17,fr243,fr247,fr18,fr248,fr244,fr100],[4,6,12,6,1,10,1,6,2,6,24,32]⟩,⟨[fr0,fr4,fr205,fr119,fr206,fr183,fr207,fr17,fr285,fr208,fr209,fr248],[3,2,2,1,4,6,3,7,3,1,16,5]⟩,⟨[fr0,fr4,fr205,fr119,fr286,fr183,fr207,fr17,fr285,fr208,fr287,fr248],[3,2,2,1,4,6,3,7,3,1,16,5]⟩,⟨[fr105,fr240,fr241,fr43,fr242,fr17,fr243,fr18,fr245,fr246,fr100,fr244],[4,6,12,6,1,4,1,2,6,6,32,24]⟩,⟨[fr0,fr4,fr205,fr119,fr206,fr183,fr207,fr17,fr285,fr208,fr248,fr209],[3,2,2,1,4,6,3,7,3,1,5,16]⟩,⟨[fr0,fr4,fr205,fr119,fr286,fr183,fr207,fr17,fr285,fr208,fr248,fr287],[3,2,2,1,4,6,3,7,3,1,5,16]⟩]
private theorem frk10:FQ.allOk 11 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20],[1,36,16,15,87,81,60,23,8,160,19,102]⟩,⟨[fr9,fr24,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr41],[1,51,36,16,15,36,81,9,23,8,160,32]⟩,⟨[fr9,fr24,fr10,fr11,fr12,fr42,fr43,fr15,fr44,fr16,fr35,fr17,fr18],[1,72,20,16,15,36,20,9,17,23,16,8,160]⟩,⟨[fr9,fr24,fr10,fr11,fr12,fr42,fr43,fr48,fr53,fr44,fr16,fr17,fr18],[1,168,36,16,15,68,68,9,50,81,23,8,160]⟩,⟨[fr64,fr24,fr10,fr51,fr11,fr67,fr76,fr33,fr13,fr69,fr35,fr17,fr18],[2,38,31,36,32,52,41,2,13,26,41,16,320]⟩,⟨[fr64,fr24,fr10,fr51,fr171,fr67,fr82,fr33,fr13,fr69,fr35,fr17,fr18],[2,79,31,36,32,11,41,2,13,26,41,16,320]⟩,⟨[fr64,fr24,fr10,fr51,fr171,fr67,fr82,fr33,fr69,fr35,fr18,fr176,fr177],[2,92,31,36,32,24,54,2,26,41,320,16,13]⟩,⟨[fr64,fr119,fr51,fr171,fr67,fr82,fr33,fr69,fr35,fr18,fr176,fr178,fr121],[1,5,18,16,12,27,83,13,41,160,8,14,41]⟩]
private theorem frk11:FQ.allOk 12 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr9,fr24,fr10,fr31,fr51,fr11,fr12,fr48,fr33,fr16,fr35,fr17,fr18,fr52],[3,125,40,68,28,48,45,13,29,1,68,24,480,136]⟩,⟨[fr9,fr24,fr10,fr31,fr51,fr11,fr12,fr48,fr33,fr16,fr35,fr17,fr18,fr52],[3,125,40,68,28,48,45,13,29,1,68,24,480,136]⟩,⟨[fr64,fr24,fr10,fr84,fr51,fr11,fr67,fr14,fr82,fr85,fr69,fr18,fr86,fr87],[1,87,36,4,18,16,8,81,31,4,13,160,41,23]⟩,⟨[fr64,fr24,fr10,fr84,fr51,fr34,fr67,fr82,fr33,fr85,fr69,fr35,fr18,fr104],[2,92,31,8,36,32,16,62,2,8,26,41,320,5]⟩,⟨[fr0,fr133,fr134,fr135,fr136,fr18,fr34,fr137,fr138,fr139,fr140,fr141,fr50,fr142],[2,4,2,2,4,1,4,2,1,4,8,5,3,32]⟩,⟨[fr64,fr10,fr84,fr51,fr11,fr67,fr82,fr33,fr85,fr69,fr35,fr18,fr140,fr150],[2,31,13,36,32,11,67,2,13,26,41,320,10,92]⟩,⟨[fr64,fr24,fr10,fr84,fr51,fr34,fr82,fr33,fr85,fr158,fr69,fr35,fr18,fr154],[2,81,31,2,36,32,34,2,2,11,26,41,320,12]⟩,⟨[fr64,fr24,fr10,fr84,fr51,fr171,fr67,fr82,fr33,fr85,fr69,fr35,fr18,fr172],[1,41,13,4,18,16,8,31,11,4,13,23,160,5]⟩,⟨[fr64,fr24,fr10,fr51,fr171,fr82,fr85,fr69,fr35,fr18,fr176,fr178,fr125,fr179],[4,186,63,72,64,156,48,52,81,640,32,21,2,48]⟩,⟨[fr64,fr24,fr10,fr84,fr51,fr171,fr67,fr14,fr82,fr85,fr69,fr18,fr191,fr192],[1,87,36,4,18,16,8,81,31,4,13,160,41,23]⟩,⟨[fr64,fr24,fr10,fr84,fr51,fr171,fr67,fr75,fr82,fr85,fr35,fr18,fr191,fr192],[4,186,63,16,72,64,32,52,124,16,81,640,2,11]⟩,⟨[fr64,fr24,fr10,fr84,fr171,fr67,fr82,fr33,fr85,fr158,fr69,fr35,fr18,fr37],[2,87,31,8,32,6,52,2,8,5,26,41,320,36]⟩,⟨[fr64,fr10,fr84,fr51,fr171,fr67,fr82,fr33,fr85,fr158,fr69,fr35,fr18,fr150],[2,31,8,36,32,6,52,2,8,5,26,41,320,87]⟩,⟨[fr64,fr24,fr10,fr200,fr201,fr67,fr33,fr197,fr202,fr199,fr69,fr35,fr17,fr18],[3,57,40,48,116,64,29,13,41,27,39,68,24,480]⟩,⟨[fr64,fr24,fr10,fr159,fr203,fr197,fr199,fr69,fr4,fr26,fr35,fr17,fr18,fr164],[4,121,63,24,64,27,36,52,45,29,81,32,640,192]⟩,⟨[fr64,fr24,fr10,fr159,fr11,fr33,fr69,fr35,fr17,fr18,fr37,fr212,fr164,fr87],[2,92,31,30,32,2,26,41,16,320,36,54,240,13]⟩,⟨[fr64,fr24,fr10,fr36,fr51,fr11,fr80,fr249,fr33,fr69,fr35,fr17,fr261,fr262],[6,209,93,28,108,96,28,67,274,78,123,48,960,34]⟩,⟨[fr64,fr24,fr10,fr36,fr108,fr51,fr11,fr80,fr249,fr33,fr69,fr35,fr17,fr273],[6,209,93,28,34,108,96,28,67,274,78,123,48,416]⟩,⟨[fr64,fr24,fr10,fr36,fr51,fr171,fr67,fr75,fr80,fr33,fr35,fr17,fr18,fr312],[2,92,31,54,36,32,78,26,54,2,41,16,320,67]⟩,⟨[fr64,fr24,fr10,fr36,fr51,fr171,fr80,fr249,fr33,fr69,fr35,fr17,fr261,fr335],[6,209,93,28,108,96,28,67,274,78,123,48,960,34]⟩,⟨[fr64,fr10,fr36,fr51,fr171,fr80,fr249,fr33,fr69,fr35,fr17,fr261,fr336,fr337],[2,31,79,36,32,79,92,370,26,41,16,320,128,209]⟩,⟨[fr64,fr24,fr10,fr36,fr51,fr171,fr80,fr33,fr69,fr35,fr17,fr265,fr261,fr338],[2,92,31,15,36,32,15,2,26,41,16,28,320,39]⟩,⟨[fr64,fr24,fr10,fr36,fr108,fr51,fr171,fr80,fr249,fr33,fr69,fr35,fr17,fr273],[6,209,93,28,34,108,96,28,67,274,78,123,48,416]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr9,fr24,fr10,fr25,fr11,fr12,fr14,fr15,fr16,fr26,fr17,fr18,fr27],[1,19,36,36,16,15,81,9,23,68,8,160,72]⟩,⟨[fr9,fr10,fr39,fr11,fr12,fr13,fr14,fr16,fr17,fr18,fr19,fr37,fr40],[1,36,60,16,15,87,81,23,8,160,19,18,120]⟩,⟨[fr9,fr24,fr10,fr39,fr11,fr12,fr13,fr14,fr48,fr16,fr17,fr18,fr40],[1,19,36,50,16,15,68,81,9,23,8,160,100]⟩,⟨[fr9,fr24,fr10,fr39,fr11,fr12,fr13,fr14,fr48,fr16,fr17,fr18,fr40],[1,19,36,50,16,15,68,81,9,23,8,160,100]⟩,⟨[fr9,fr24,fr10,fr39,fr11,fr12,fr42,fr43,fr48,fr44,fr16,fr17,fr18,fr40],[1,168,36,50,16,15,68,68,9,81,23,8,160,100]⟩,⟨[fr64,fr24,fr10,fr107,fr108,fr122,fr51,fr11,fr82,fr33,fr124,fr158,fr69,fr35,fr113],[2,87,31,26,20,8,36,32,52,2,8,5,26,41,208]⟩,⟨[fr64,fr24,fr10,fr107,fr108,fr122,fr51,fr11,fr82,fr33,fr124,fr158,fr69,fr35,fr113],[2,87,31,26,20,8,36,32,52,2,8,5,26,41,208]⟩,⟨[fr64,fr24,fr10,fr107,fr108,fr122,fr51,fr11,fr75,fr82,fr33,fr124,fr158,fr35,fr113],[2,87,31,26,20,8,36,32,26,52,2,8,5,41,208]⟩,⟨[fr64,fr24,fr10,fr107,fr108,fr122,fr51,fr171,fr82,fr33,fr124,fr158,fr69,fr35,fr113],[2,87,31,26,20,8,36,32,52,2,8,5,26,41,208]⟩,⟨[fr64,fr24,fr10,fr36,fr196,fr67,fr33,fr197,fr198,fr199,fr69,fr26,fr35,fr17,fr18],[1,27,11,8,16,10,19,10,8,9,13,1,25,8,160]⟩,⟨[fr64,fr24,fr10,fr107,fr108,fr196,fr197,fr204,fr199,fr69,fr4,fr26,fr35,fr17,fr113],[4,105,63,48,40,64,27,16,36,52,29,29,81,32,384]⟩,⟨[fr64,fr36,fr143,fr119,fr51,fr11,fr80,fr249,fr33,fr69,fr35,fr17,fr261,fr225,fr264],[8,138,156,27,144,128,138,39,768,104,315,64,1280,1248,302]⟩,⟨[fr64,fr24,fr10,fr36,fr143,fr51,fr11,fr80,fr69,fr35,fr17,fr265,fr261,fr225,fr266],[4,186,63,108,156,72,64,108,52,81,32,135,640,1248,2]⟩,⟨[fr64,fr36,fr95,fr119,fr51,fr171,fr67,fr75,fr80,fr33,fr35,fr17,fr18,fr225,fr83],[1,14,13,5,18,16,13,26,14,83,41,8,160,26,41]⟩]
private theorem frk13:FQ.allOk 14 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr9,fr24,fr10,fr31,fr32,fr12,fr33,fr34,fr16,fr35,fr17,fr18,fr36,fr37,fr38],[3,125,40,68,13,45,29,48,1,68,24,480,136,54,26]⟩,⟨[fr9,fr24,fr10,fr31,fr55,fr12,fr48,fr33,fr34,fr16,fr35,fr17,fr18,fr36,fr62],[3,125,40,68,14,45,27,29,48,1,68,24,480,136,28]⟩,⟨[fr64,fr24,fr10,fr36,fr65,fr66,fr51,fr11,fr67,fr68,fr33,fr69,fr35,fr17,fr18,fr70],[5,163,44,67,67,134,90,80,61,68,139,65,136,40,800,268]⟩,⟨[fr64,fr24,fr10,fr71,fr72,fr11,fr67,fr73,fr14,fr68,fr13,fr69,fr35,fr17,fr18,fr74],[1,27,20,9,18,16,1,9,17,8,28,13,16,8,160,36]⟩,⟨[fr64,fr24,fr10,fr71,fr72,fr51,fr11,fr67,fr73,fr75,fr68,fr13,fr35,fr17,fr18,fr74],[8,233,126,4,8,136,128,42,4,104,81,139,162,64,1280,16]⟩,⟨[fr64,fr24,fr71,fr72,fr11,fr67,fr73,fr82,fr33,fr69,fr35,fr17,fr18,fr74,fr83],[1,15,9,18,16,21,9,36,63,13,36,8,160,36,40]⟩,⟨[fr64,fr24,fr10,fr36,fr95,fr96,fr51,fr11,fr82,fr33,fr69,fr35,fr17,fr18,fr97,fr98],[3,125,40,13,23,13,54,48,45,29,62,68,24,480,46,26]⟩,⟨[fr64,fr24,fr10,fr84,fr109,fr51,fr11,fr67,fr111,fr14,fr82,fr85,fr69,fr18,fr104,fr127],[1,87,36,4,41,18,16,49,41,81,72,4,13,160,64,82]⟩,⟨[fr64,fr24,fr10,fr31,fr168,fr89,fr51,fr11,fr75,fr33,fr91,fr158,fr35,fr18,fr169,fr170],[2,87,31,52,46,8,36,32,78,2,8,5,41,320,104,368]⟩,⟨[fr64,fr24,fr10,fr36,fr122,fr96,fr51,fr171,fr67,fr82,fr124,fr69,fr35,fr18,fr173,fr174],[4,186,63,11,16,11,72,64,21,113,16,52,81,640,13,22]⟩,⟨[fr64,fr24,fr10,fr84,fr109,fr51,fr171,fr67,fr111,fr82,fr85,fr69,fr35,fr18,fr97,fr175],[4,186,63,29,2,72,64,21,2,139,29,52,81,640,4,26]⟩,⟨[fr64,fr24,fr10,fr36,fr122,fr96,fr51,fr171,fr153,fr69,fr35,fr18,fr180,fr178,fr125,fr97],[4,186,63,78,16,78,72,64,30,52,81,640,156,21,80,46]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr78,fr51,fr171,fr111,fr67,fr80,fr33,fr69,fr35,fr17,fr18],[5,163,44,68,67,67,90,80,134,61,68,139,65,136,40,800]⟩,⟨[fr64,fr24,fr10,fr31,fr168,fr89,fr51,fr171,fr215,fr33,fr69,fr35,fr18,fr172,fr169,fr170],[1,41,13,31,23,4,18,16,4,11,44,23,160,5,62,184]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr51,fr171,fr75,fr35,fr17,fr18,fr86,fr98,fr170,fr316],[4,186,63,108,60,108,72,64,52,81,32,640,110,216,480,81]⟩,⟨[fr64,fr24,fr10,fr71,fr72,fr171,fr73,fr249,fr33,fr250,fr69,fr35,fr17,fr339,fr340,fr261],[3,105,60,27,54,48,27,50,149,2,43,48,24,108,53,480]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr9,fr10,fr45,fr32,fr46,fr11,fr12,fr47,fr48,fr16,fr26,fr35,fr17,fr18,fr49,fr50],[4,63,76,148,296,64,60,157,36,168,186,81,32,640,592,152]⟩,⟨[fr9,fr24,fr10,fr31,fr55,fr56,fr12,fr48,fr33,fr34,fr16,fr35,fr17,fr18,fr36,fr57],[3,125,40,68,7,14,45,20,29,48,1,68,24,480,136,28]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr78,fr79,fr51,fr11,fr67,fr33,fr80,fr69,fr35,fr17,fr18,fr81],[5,163,44,68,67,67,134,90,80,61,139,68,65,136,40,800,268]⟩,⟨[fr64,fr24,fr10,fr36,fr88,fr89,fr90,fr51,fr11,fr82,fr91,fr35,fr18,fr92,fr86,fr93,fr94],[4,186,63,84,52,16,84,72,64,92,16,81,640,104,86,73,168]⟩,⟨[fr64,fr24,fr10,fr107,fr108,fr109,fr110,fr11,fr111,fr14,fr82,fr69,fr35,fr17,fr112,fr104,fr113],[1,55,20,31,10,9,18,16,9,17,36,13,16,8,36,20,248]⟩,⟨[fr64,fr84,fr109,fr110,fr118,fr119,fr11,fr67,fr111,fr82,fr33,fr85,fr69,fr35,fr18,fr120,fr121],[1,4,18,18,18,5,16,26,18,49,83,4,13,41,160,72,59]⟩,⟨[fr64,fr24,fr10,fr36,fr122,fr96,fr123,fr11,fr14,fr82,fr124,fr69,fr35,fr18,fr120,fr125,fr126],[1,57,21,8,4,8,18,16,21,23,4,13,15,160,36,19,34]⟩,⟨[fr64,fr24,fr10,fr36,fr122,fr96,fr79,fr51,fr11,fr82,fr33,fr124,fr69,fr35,fr18,fr130,fr131],[2,76,23,16,8,16,32,36,32,46,34,8,26,49,320,19,64]⟩,⟨[fr64,fr24,fr10,fr84,fr109,fr110,fr11,fr111,fr14,fr82,fr85,fr69,fr35,fr18,fr130,fr120,fr132],[1,55,20,21,9,18,16,9,17,57,21,13,16,160,1,36,34]⟩,⟨[fr64,fr24,fr10,fr84,fr109,fr110,fr118,fr11,fr111,fr14,fr82,fr85,fr69,fr35,fr18,fr140,fr151],[1,57,21,23,11,18,4,16,11,21,61,23,13,15,160,38,44]⟩,⟨[fr64,fr24,fr10,fr36,fr152,fr96,fr79,fr51,fr11,fr67,fr33,fr153,fr69,fr35,fr18,fr154,fr94],[5,163,44,67,68,67,134,90,80,61,139,68,65,136,800,176,268]⟩,⟨[fr64,fr24,fr10,fr36,fr122,fr96,fr79,fr51,fr171,fr82,fr124,fr69,fr35,fr18,fr191,fr193,fr94],[4,186,63,32,16,32,64,72,64,92,16,52,81,640,34,21,128]⟩,⟨[fr64,fr24,fr10,fr84,fr109,fr110,fr51,fr171,fr111,fr75,fr82,fr85,fr158,fr35,fr18,fr193,fr151],[4,169,63,16,2,4,68,64,2,52,92,16,17,81,640,4,8]⟩,⟨[fr64,fr10,fr36,fr77,fr78,fr51,fr11,fr211,fr67,fr80,fr33,fr69,fr35,fr17,fr18,fr81,fr150],[5,44,68,67,67,90,80,134,61,68,139,65,136,40,800,536,163]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr78,fr79,fr51,fr11,fr67,fr80,fr33,fr69,fr35,fr17,fr18,fr81],[5,163,44,68,67,67,134,90,80,61,68,139,65,136,40,800,268]⟩,⟨[fr64,fr24,fr10,fr159,fr109,fr110,fr11,fr111,fr14,fr69,fr17,fr18,fr20,fr212,fr164,fr87,fr213],[1,87,36,15,41,82,16,41,81,13,8,160,64,68,120,68,164]⟩,⟨[fr64,fr24,fr10,fr159,fr109,fr110,fr51,fr11,fr111,fr75,fr35,fr17,fr18,fr212,fr164,fr87,fr213],[4,186,63,60,2,4,68,64,2,52,81,32,640,110,480,29,8]⟩,⟨[fr64,fr10,fr36,fr168,fr96,fr79,fr51,fr34,fr44,fr69,fr17,fr18,fr150,fr86,fr131,fr170],[1,36,27,15,27,54,18,16,81,13,8,160,168,68,108,120]⟩,⟨[fr64,fr10,fr36,fr168,fr96,fr123,fr11,fr14,fr69,fr17,fr18,fr173,fr126,fr120,fr170,fr150],[1,36,27,15,27,18,16,81,13,8,160,68,72,36,120,87]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr123,fr11,fr14,fr69,fr17,fr18,fr126,fr120,fr170,fr125],[1,87,36,27,15,27,18,16,81,13,8,160,72,36,120,68]⟩,⟨[fr64,fr10,fr159,fr109,fr110,fr118,fr11,fr111,fr75,fr249,fr250,fr17,fr18,fr120,fr164,fr209,fr121],[2,72,146,120,36,204,32,120,84,29,29,16,320,480,1168,46,38]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr123,fr11,fr75,fr17,fr18,fr126,fr120,fr170,fr209,fr125],[1,87,36,27,15,27,18,16,13,8,160,72,36,120,81,68]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr51,fr11,fr162,fr252,fr249,fr250,fr69,fr35,fr18,fr257,fr164],[16,403,541,872,64,586,288,256,586,64,289,126,460,35,2560,1172,6976]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr78,fr79,fr51,fr11,fr80,fr69,fr35,fr17,fr267,fr268,fr261,fr266],[4,186,63,30,78,78,156,72,64,30,52,81,32,21,312,640,80]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr78,fr79,fr51,fr34,fr67,fr80,fr33,fr69,fr35,fr17,fr18,fr290],[5,163,44,68,67,67,134,90,80,61,68,139,65,136,40,800,268]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr123,fr34,fr33,fr69,fr35,fr17,fr18,fr112,fr93,fr174,fr170],[1,19,2,27,15,27,18,16,55,13,34,8,160,36,34,72,120]⟩,⟨[fr64,fr10,fr36,fr168,fr96,fr79,fr51,fr34,fr14,fr69,fr17,fr18,fr150,fr86,fr170,fr131],[1,36,27,15,27,54,18,16,81,13,8,160,87,68,120,108]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr79,fr51,fr34,fr14,fr69,fr17,fr18,fr173,fr170,fr131],[1,87,36,27,15,27,54,18,16,81,13,8,160,68,120,108]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr51,fr171,fr311,fr14,fr69,fr17,fr18,fr173,fr290,fr170],[1,87,36,27,15,27,18,16,54,81,13,8,160,68,216,120]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr96,fr123,fr171,fr14,fr69,fr17,fr18,fr125,fr170,fr126,fr120],[1,87,36,27,15,27,18,16,81,13,8,160,68,120,72,36]⟩,⟨[fr64,fr36,fr77,fr78,fr79,fr51,fr34,fr67,fr75,fr80,fr249,fr33,fr35,fr17,fr18,fr274,fr131],[1,55,31,31,62,18,16,95,13,55,15,123,36,8,160,89,124]⟩,⟨[fr64,fr24,fr36,fr168,fr89,fr90,fr51,fr171,fr75,fr215,fr33,fr35,fr18,fr231,fr319,fr170],[1,15,31,23,4,31,18,16,13,4,63,36,160,44,62,184]⟩,⟨[fr64,fr31,fr152,fr160,fr119,fr51,fr34,fr162,fr75,fr153,fr33,fr35,fr18,fr227,fr327,fr328,fr172],[2,52,15,13,10,36,32,13,78,15,166,82,320,104,26,46,95]⟩,⟨[fr64,fr24,fr10,fr159,fr109,fr110,fr118,fr171,fr111,fr75,fr249,fr250,fr14,fr17,fr18,fr164,fr120],[3,57,108,181,123,54,192,48,123,107,34,34,107,24,480,1448,492]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr51,fr171,fr162,fr252,fr249,fr250,fr69,fr35,fr18,fr164,fr257],[16,403,541,872,64,586,288,256,586,64,289,126,460,35,2560,6976,1172]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr78,fr79,fr51,fr171,fr80,fr33,fr69,fr35,fr17,fr267,fr268,fr261],[4,106,23,30,78,78,156,72,64,30,160,52,121,32,61,312,640]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr64,fr24,fr10,fr36,fr143,fr108,fr144,fr90,fr145,fr51,fr11,fr33,fr146,fr69,fr35,fr147,fr148,fr149],[5,163,44,67,111,50,68,67,134,90,80,139,68,65,136,268,176,888]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr51,fr11,fr161,fr162,fr14,fr124,fr158,fr69,fr35,fr18,fr163,fr164],[1,37,22,23,4,13,18,16,26,13,25,4,22,13,14,160,104,184]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr194,fr171,fr162,fr14,fr124,fr158,fr69,fr35,fr18,fr20,fr195,fr164],[1,37,22,23,4,13,26,16,13,25,4,22,13,14,160,8,52,184]⟩,⟨[fr64,fr24,fr36,fr168,fr89,fr90,fr51,fr11,fr214,fr215,fr33,fr69,fr35,fr18,fr216,fr170,fr93],[1,15,31,23,4,31,18,16,62,4,63,13,36,160,248,184,44]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr217,fr108,fr218,fr51,fr11,fr214,fr80,fr33,fr69,fr35,fr17,fr216,fr219],[5,163,44,68,67,111,50,67,90,80,134,68,139,65,136,40,536,888]⟩,⟨[fr64,fr36,fr77,fr220,fr218,fr145,fr119,fr51,fr34,fr67,fr80,fr33,fr16,fr35,fr17,fr18,fr221,fr222],[1,55,41,69,41,82,5,18,16,95,55,83,56,41,8,160,164,138]⟩,⟨[fr64,fr24,fr10,fr36,fr95,fr160,fr51,fr223,fr34,fr162,fr14,fr80,fr69,fr17,fr18,fr224,fr225,fr226],[2,174,72,15,121,82,36,164,32,82,162,15,147,16,320,656,242,151]⟩,⟨[fr64,fr24,fr10,fr31,fr168,fr160,fr51,fr223,fr34,fr162,fr75,fr35,fr17,fr18,fr224,fr227,fr170,fr226],[4,186,63,110,60,2,72,4,64,2,162,81,32,640,16,220,480,29]⟩,⟨[fr64,fr31,fr168,fr160,fr119,fr51,fr223,fr34,fr162,fr33,fr69,fr35,fr17,fr18,fr83,fr224,fr227,fr170],[1,41,15,14,5,18,28,16,14,83,54,41,8,160,55,112,82,120]⟩,⟨[fr64,fr24,fr10,fr36,fr168,fr89,fr90,fr145,fr51,fr34,fr215,fr14,fr69,fr18,fr173,fr221,fr170,fr231],[1,87,36,31,23,4,31,62,18,16,4,81,13,160,72,124,184,8]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr217,fr108,fr218,fr145,fr51,fr34,fr80,fr33,fr69,fr35,fr17,fr221,fr219],[5,163,44,68,67,111,50,67,134,90,80,68,139,65,136,40,268,888]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr217,fr108,fr218,fr145,fr51,fr11,fr80,fr33,fr69,fr35,fr17,fr221,fr219],[5,163,44,68,67,111,50,67,134,90,80,68,139,65,136,40,268,888]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr194,fr251,fr11,fr162,fr75,fr252,fr249,fr35,fr18,fr253,fr164,fr254],[1,37,22,23,4,13,18,8,16,13,13,4,22,14,160,52,184,63]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr217,fr108,fr218,fr255,fr11,fr80,fr33,fr69,fr35,fr17,fr256,fr253,fr219],[5,163,44,68,67,111,50,67,90,80,68,139,65,136,40,224,180,888]⟩,⟨[fr64,fr36,fr77,fr220,fr218,fr145,fr51,fr34,fr67,fr80,fr249,fr33,fr35,fr17,fr18,fr222,fr221,fr274],[1,55,31,13,31,62,18,16,95,55,15,123,36,8,160,26,124,76]⟩,⟨[fr64,fr36,fr77,fr220,fr218,fr119,fr51,fr214,fr171,fr67,fr80,fr33,fr16,fr35,fr17,fr18,fr216,fr98],[1,55,41,69,41,5,18,82,16,95,55,83,56,41,8,160,328,138]⟩,⟨[fr64,fr36,fr77,fr220,fr218,fr145,fr119,fr51,fr171,fr67,fr80,fr33,fr16,fr35,fr17,fr18,fr98,fr307],[1,55,41,69,41,82,5,18,16,95,55,83,56,41,8,160,138,164]⟩,⟨[fr64,fr36,fr77,fr78,fr123,fr119,fr171,fr308,fr67,fr80,fr33,fr69,fr35,fr17,fr18,fr112,fr309,fr307],[1,55,41,41,18,5,16,100,95,55,83,13,41,8,160,36,69,400]⟩,⟨[fr64,fr24,fr45,fr168,fr160,fr194,fr171,fr162,fr33,fr35,fr17,fr18,fr172,fr272,fr163,fr310,fr170],[1,15,13,15,9,18,16,9,63,36,8,160,40,26,36,49,120]⟩,⟨[fr64,fr10,fr159,fr122,fr160,fr194,fr251,fr171,fr162,fr252,fr249,fr33,fr69,fr18,fr150,fr177,fr164,fr253],[1,36,23,4,41,18,64,16,41,4,36,63,13,160,51,28,184,164]⟩,⟨[fr64,fr36,fr168,fr89,fr90,fr255,fr171,fr215,fr33,fr69,fr35,fr18,fr150,fr178,fr170,fr256,fr253],[1,31,23,4,31,18,16,4,63,13,36,160,15,44,184,80,36]⟩,⟨[fr64,fr24,fr10,fr31,fr168,fr160,fr194,fr51,fr34,fr162,fr75,fr35,fr17,fr18,fr227,fr226,fr163,fr170],[4,186,63,110,60,2,4,68,64,2,162,81,32,640,220,29,8,480]⟩,⟨[fr64,fr24,fr10,fr36,fr95,fr144,fr90,fr145,fr51,fr34,fr75,fr146,fr35,fr18,fr225,fr328,fr173,fr221],[4,186,63,57,21,30,57,114,72,64,73,30,81,640,42,92,59,228]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr194,fr251,fr171,fr162,fr75,fr252,fr249,fr250,fr331,fr18,fr164,fr253],[36,898,1296,2172,144,1476,648,2304,576,1476,1070,214,729,301,70,5760,17376,5904]⟩,⟨[fr64,fr24,fr10,fr36,fr77,fr217,fr218,fr51,fr214,fr171,fr80,fr33,fr69,fr35,fr17,fr307,fr219,fr261],[5,163,44,68,67,61,67,90,134,80,68,139,65,136,40,536,488,800]⟩,⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr194,fr251,fr171,fr162,fr252,fr249,fr250,fr69,fr35,fr18,fr195,fr164],[16,403,541,872,64,586,288,884,256,586,64,289,126,460,35,2560,2344,6976]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr64,fr24,fr10,fr159,fr122,fr160,fr194,fr11,fr269,fr162,fr252,fr249,fr250,fr69,fr35,fr270,fr271,fr272,fr261],[16,403,541,872,64,586,288,256,884,586,64,289,126,460,35,576,3536,6976,2560]⟩,⟨[fr64,fr24,fr10,fr36,fr95,fr299,fr300,fr301,fr51,fr302,fr171,fr303,fr33,fr69,fr35,fr18,fr304,fr305,fr306],[3,133,44,5,88,69,12,5,54,10,48,12,13,127,64,480,40,176,552]⟩,⟨[fr64,fr24,fr10,fr31,fr168,fr160,fr194,fr171,fr317,fr162,fr75,fr35,fr17,fr18,fr227,fr226,fr163,fr318,fr170],[4,186,63,110,60,2,72,64,68,2,162,81,32,640,220,29,144,272,480]⟩]
private theorem frk17:FQ.allOk 18 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3lo63 (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y) :
  0 ≤ 41*k+27*r-23*e-27*w-15*g+123*i-36*b-81*v+9*(2*D)+4*(a-a%2)+10*(g-g%16)+16*y+36*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ 2+y := by omega
  have h23 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h24 : 0 ≤ r+i-w := by omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h28 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h30 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((41)*k+(27)*r+(-23)*e+(-27)*w+(-15)*g+(123)*i+(-36)*b+(-81)*v+(9)*(2*D)+(4)*(2*(a/2))+(10)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 0 ⟨h10,h14.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 1 ⟨h13.2,h23.1,hh1,trivial⟩
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·exact FQ.f3 frk2 0 ⟨h11.2,h6,h7,hh2,trivial⟩
    ·rcases h28 with h28|h28
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge k (2) with hh5|hh5
       ·rcases lt_or_ge D (0) with hh6|hh6
        ·exact FQ.f12 frk11 0 ⟨bad,h1,h19,h23.2,h24,h26,h28,h6,hh0,hh1,hh5,hh6,trivial⟩
        ·rcases lt_or_ge (u-z/2) (1) with hh7|hh7
         ·rcases h30 with h30|h30|h30
          ·exact FQ.f5 frk4 0 ⟨h15.1,h30,hh7,trivial⟩
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·exact FQ.f14 frk13 0 ⟨bad,h0,h1,h15.1,h19,h23.2,h26,h28,h6,h8,hh0,hh1,hh9,trivial⟩
           ·exact FQ.f5 frk4 1 ⟨h15.2,h30,hh9,trivial⟩
          ·exact FQ.f15 frk14 0 ⟨bad,h0,h1,h11.1,h15.1,h23.2,h3,h30,h6,h9,hh0,hh1,hh2,hh6,hh7,trivial⟩
         ·exact FQ.f14 frk13 1 ⟨bad,h1,h15.2,h19,h23.2,h24,h26,h6,hh0,hh1,hh5,hh6,hh7,trivial⟩
       ·exact FQ.f12 frk11 1 ⟨bad,h0,h1,h19,h23.2,h24,h26,h28,h6,hh0,hh1,hh5,trivial⟩
      ·exact FQ.f12 frk11 2 ⟨bad,h0,h1,h19,h23.2,h26.1,h26.2,h28,h4,h6,h9,hh0,hh1,trivial⟩
     ·rcases h25 with h25|h25
      ·rcases lt_or_ge ((u-z/2)/2) (0) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·exact FQ.f16 frk15 0 ⟨bad,h1,h11.2,h15.1,h17.2,h19,h23.2,h25,h28,h6,h8,h9,hh0,hh1,hh5,hh6,trivial⟩
        ·exact FQ.f13 frk12 0 ⟨bad,h0,h1,h11.1,h18,h19,h23.2,h28,h3,h6,h9,hh0,hh1,hh6,trivial⟩
       ·rcases h30 with h30|h30|h30
        ·rcases h26 with h26|h26
         ·rcases lt_or_ge (u-z/2) (1) with hh8|hh8
          ·exact FQ.f5 frk4 2 ⟨h15.1,h30,hh8,trivial⟩
          ·exact FQ.f14 frk13 2 ⟨bad,h0,h1,h15.2,h19,h23.2,h24,h26,h28,h6,hh0,hh1,hh8,trivial⟩
         ·exact FQ.f12 frk11 3 ⟨bad,h0,h1,h19,h23.2,h26.1,h26.2,h28,h30,h4,h6,hh0,hh1,trivial⟩
        ·exact FQ.f6 frk5 0 ⟨h15.2,h17.1,h30,hh5,trivial⟩
        ·exact FQ.f16 frk15 1 ⟨bad,h0,h1,h11.1,h15.2,h16,h23.2,h28,h3,h30,h6,h9,hh0,hh1,hh2,hh5,trivial⟩
      ·rcases lt_or_ge (u-z/2) (0) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·exact FQ.f7 frk6 0 ⟨h11.2,h15.1,h25,h6,hh5,hh6,trivial⟩
        ·exact FQ.f13 frk12 1 ⟨bad,h0,h1,h11.1,h18,h19,h23.2,h28,h3,h6,h9,hh0,hh1,hh6,trivial⟩
       ·rcases h30 with h30|h30|h30
        ·rcases lt_or_ge (u-z/2) (1) with hh7|hh7
         ·exact FQ.f5 frk4 3 ⟨h15.1,h30,hh7,trivial⟩
         ·rcases h26 with h26|h26
          ·exact FQ.f14 frk13 3 ⟨bad,h0,h1,h15.2,h19,h23.2,h24,h26,h28,h6,hh0,hh1,hh7,trivial⟩
          ·exact FQ.f14 frk13 4 ⟨bad,h0,h1,h15.2,h19,h23.2,h26.1,h26.2,h28,h4,h6,hh0,hh1,hh7,trivial⟩
        ·exact FQ.f5 frk4 4 ⟨h15.2,h30,hh5,trivial⟩
        ·exact FQ.f15 frk14 1 ⟨bad,h0,h1,h11.1,h15.2,h23.2,h28,h3,h30,h6,h9,hh0,hh1,hh2,hh5,trivial⟩
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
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
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h28 : 0 ≤ r-g := by omega
  have h29 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h32 : 0 ≤ 2*r+i-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((41)*k+(27)*r+(13)*e+(-27)*w+(-15)*g+(123)*i+(-36)*b+(-81)*v+(9)*(2*D)+(4)*(2*(a/2))+(10)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 2 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 3 ⟨h14.2,h25,hh1,trivial⟩
   ·rcases h23 with h23|h23
    ·rcases h31 with h31|h31
     ·rcases h29 with h29|h29
      ·rcases lt_or_ge (u/2) (1) with hh5|hh5
       ·exact FQ.f15 frk14 2 ⟨bad,h0,h1,h11,h17.1,h19.2,h20,h21,h25,h29,h3,h5,h9,hh0,hh1,hh5,trivial⟩
       ·rcases h27 with h27|h27
        ·exact FQ.f15 frk14 3 ⟨bad,h0,h1,h17.2,h18,h21,h25,h26.2,h27,h29,h31,h5,h9,hh0,hh1,hh5,trivial⟩
        ·exact FQ.f15 frk14 4 ⟨bad,h0,h1,h17.2,h18,h20,h21,h25,h26.2,h27,h29,h31,h9,hh0,hh1,hh5,trivial⟩
      ·exact FQ.f12 frk11 4 ⟨bad,h0,h1,h20,h21,h25,h29,h3,h31,h5,h9,hh0,hh1,trivial⟩
     ·rcases lt_or_ge (u/2) (1) with hh4|hh4
      ·exact FQ.f16 frk15 2 ⟨bad,h0,h1,h10,h11,h17.1,h19.2,h20,h21,h25,h3,h31.1,h5,h9,hh0,hh1,hh4,trivial⟩
      ·rcases h27 with h27|h27
       ·rcases lt_or_ge k (5) with hh7|hh7
        ·exact FQ.f15 frk14 5 ⟨bad,h0,h17.2,h18,h21,h25,h26.2,h28,h3,h5,h9,hh0,hh1,hh4,hh7,trivial⟩
        ·rcases lt_or_ge w (10) with hh8|hh8
         ·exact FQ.f13 frk12 2 ⟨bad,h0,h1,h15.2,h20,h21,h25,h27,h28,h31.2,h5,hh1,hh7,hh8,trivial⟩
         ·rcases lt_or_ge u (4) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (5) with hh10|hh10
           ·exact FQ.f16 frk15 3 ⟨bad,h0,h1,h11,h12.2,h15.2,h17.1,h20,h21,h28,h31.2,h9,hh1,hh10,hh7,hh8,hh9,trivial⟩
           ·exact FQ.f15 frk14 6 ⟨bad,h0,h1,h11,h12.1,h17.1,h20,h21,h28,h3,h5,h9,hh0,hh1,hh10,hh9,trivial⟩
          ·rcases lt_or_ge (u/2) (2) with hh10|hh10
           ·exact FQ.f2 frk1 4 ⟨h19.2,hh10,hh9,trivial⟩
           ·rcases lt_or_ge (a/2) (4) with hh11|hh11
            ·rcases lt_or_ge (u/2) (4) with hh12|hh12
             ·rcases lt_or_ge w (15) with hh13|hh13
              ·rcases lt_or_ge (u/4) (1) with hh14|hh14
               ·exact FQ.f2 frk1 5 ⟨h22.2,hh14,hh9,trivial⟩
               ·rcases h24 with h24|h24|h24|h24|h24
                ·exact FQ.f13 frk12 3 ⟨bad,h0,h1,h15.2,h20,h24,h25,h28,h3,h31.2,h5,h9,hh1,hh13,trivial⟩
                ·rcases lt_or_ge (g/8) (2) with hh17|hh17
                 ·exact FQ.f2 frk1 6 ⟨h13.2,h24,hh17,trivial⟩
                 ·exact FQ.f16 frk15 4 ⟨bad,h0,h1,h13.1,h14.2,h17.2,h18,h21,h26.2,h27,h28,h5,h9,hh0,hh10,hh13,hh17,trivial⟩
                ·exact FQ.f1 frk0 0 ⟨h24,hh9,trivial⟩
                ·rcases lt_or_ge (u/2) (3) with hh17|hh17
                 ·exact FQ.f3 frk2 1 ⟨h19.2,h24,hh14,hh17,trivial⟩
                 ·rcases lt_or_ge k (7) with hh19|hh19
                  ·exact FQ.f16 frk15 5 ⟨bad,h15.2,h17.2,h18,h19.1,h2,h21,h25,h26.2,h28,h3,h31.2,h5,h9,hh1,hh17,hh19,trivial⟩
                  ·rcases lt_or_ge u (7) with hh20|hh20
                   ·exact FQ.f16 frk15 6 ⟨bad,h0,h1,h11,h15.2,h17.1,h18,h21,h27,h28,h31.2,h5,h9,hh1,hh17,hh19,hh20,trivial⟩
                   ·exact FQ.f15 frk14 7 ⟨bad,h0,h1,h15.2,h17.2,h20,h21,h25,h26.2,h27,h28,h31.2,h5,hh1,hh13,hh20,trivial⟩
                ·exact FQ.f2 frk1 7 ⟨h23,h24,trivial⟩
              ·rcases lt_or_ge (u/2) (3) with hh14|hh14
               ·exact FQ.f16 frk15 7 ⟨bad,h0,h1,h11,h15.2,h17.1,h19.2,h20,h21,h28,h3,h31.2,h5,h9,hh1,hh13,hh14,trivial⟩
               ·rcases lt_or_ge (a/2) (3) with hh17|hh17
                ·exact FQ.f16 frk15 8 ⟨bad,h0,h1,h15.2,h17.2,h18,h21,h26.2,h27,h28,h31.2,h5,h9,hh1,hh13,hh14,hh17,trivial⟩
                ·rcases lt_or_ge i (1) with hh19|hh19
                 ·rcases lt_or_ge (g/8) (2) with hh20|hh20
                  ·exact FQ.f13 frk12 4 ⟨h11,h13.2,h15.2,h17.1,h19.2,h2,h3,h31.2,h9,hh11,hh12,hh13,hh19,hh20,trivial⟩
                  ·exact FQ.f17 frk16 0 ⟨bad,h0,h1,h11,h13.1,h14.2,h15.1,h17.1,h19.2,h20,h21,h3,h31.1,h5,h9,hh12,hh17,hh20,trivial⟩
                 ·exact FQ.f13 frk12 5 ⟨bad,h1,h15.2,h20,h21,h25,h28,h3,h31.2,h5,h9,hh1,hh11,hh19,trivial⟩
             ·exact FQ.f16 frk15 9 ⟨bad,h0,h1,h15.2,h17.2,h18,h19.1,h21,h26.2,h27,h28,h31.2,h5,h9,hh1,hh11,hh12,trivial⟩
            ·rcases lt_or_ge (u/2) (4) with hh12|hh12
             ·exact FQ.f16 frk15 10 ⟨bad,h0,h1,h11,h15.1,h17.1,h19.2,h20,h21,h25,h3,h31.1,h5,h9,hh1,hh11,hh12,trivial⟩
             ·rcases lt_or_ge (u/4) (2) with hh13|hh13
              ·exact FQ.f3 frk2 2 ⟨h19.1,h22.2,hh12,hh13,trivial⟩
              ·rcases h24 with h24|h24|h24|h24|h24
               ·exact FQ.f13 frk12 6 ⟨bad,h0,h1,h15.2,h20,h24,h28,h3,h31.2,h32,h5,h9,hh1,hh11,trivial⟩
               ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                ·exact FQ.f2 frk1 8 ⟨h13.2,h24,hh16,trivial⟩
                ·exact FQ.f14 frk13 5 ⟨bad,h0,h1,h13.1,h14.2,h15.2,h20,h21,h28,h3,h31.2,h32,h5,h9,hh16,trivial⟩
               ·exact FQ.f1 frk0 1 ⟨h24,hh9,trivial⟩
               ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                ·exact FQ.f17 frk16 1 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h20,h21,h24,h26.2,h27,h31.2,h32,h5,h9,hh1,hh13,hh16,trivial⟩
                ·exact FQ.f14 frk13 6 ⟨bad,h0,h1,h13.1,h14.2,h15.2,h20,h21,h28,h3,h31.2,h32,h5,h9,hh16,trivial⟩
               ·exact FQ.f2 frk1 9 ⟨h23,h24,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (4) with hh7|hh7
        ·exact FQ.f4 frk3 0 ⟨h12.2,h25,h28,h6,hh7,trivial⟩
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·exact FQ.f15 frk14 8 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h21,h27,h3,h31.2,h32,h9,hh1,hh7,hh8,trivial⟩
         ·exact FQ.f14 frk13 7 ⟨bad,h0,h1,h13.1,h14.2,h15.2,h20,h21,h27,h28,h3,h31.2,h32,h9,hh8,trivial⟩
    ·rcases h31 with h31|h31
     ·exact FQ.f12 frk11 5 ⟨bad,h0,h1,h20,h23,h25,h28,h3,h31,h5,h9,hh0,hh1,trivial⟩
     ·rcases lt_or_ge k (6) with hh4|hh4
      ·exact FQ.f13 frk12 7 ⟨bad,h0,h1,h15.2,h20,h23,h25,h28,h3,h31.2,h5,h9,hh1,hh4,trivial⟩
      ·rcases lt_or_ge u (5) with hh5|hh5
       ·exact FQ.f15 frk14 9 ⟨bad,h0,h1,h11,h15.2,h17.1,h20,h23,h25,h28,h31.2,h5,h9,hh1,hh4,hh5,trivial⟩
       ·rcases lt_or_ge (a/2) (2) with hh6|hh6
        ·exact FQ.f15 frk14 10 ⟨bad,h0,h1,h15.2,h17.2,h20,h23,h25,h26.2,h28,h31.2,h5,h9,hh1,hh5,hh6,trivial⟩
        ·rcases lt_or_ge w (13) with hh7|hh7
         ·exact FQ.f12 frk11 6 ⟨bad,h0,h1,h20,h23,h25,h28,h3,h5,h9,hh1,hh6,hh7,trivial⟩
         ·rcases lt_or_ge k (7) with hh8|hh8
          ·exact FQ.f12 frk11 7 ⟨bad,h2,h20,h23,h25,h28,h3,h5,h9,hh1,hh6,hh7,hh8,trivial⟩
          ·rcases lt_or_ge a (5) with hh9|hh9
           ·exact FQ.f13 frk12 8 ⟨bad,h0,h1,h20,h23,h28,h31.2,h5,h9,hh1,hh6,hh7,hh8,hh9,trivial⟩
           ·rcases lt_or_ge u (6) with hh10|hh10
            ·exact FQ.f15 frk14 11 ⟨bad,h0,h1,h11,h15.2,h17.1,h20,h23,h31.1,h5,h9,hh1,hh10,hh7,hh8,hh9,trivial⟩
            ·rcases lt_or_ge (u/2) (3) with hh11|hh11
             ·exact FQ.f2 frk1 10 ⟨h19.2,hh10,hh11,trivial⟩
             ·rcases lt_or_ge i (1) with hh12|hh12
              ·rcases lt_or_ge D (0) with hh13|hh13
               ·rcases lt_or_ge k (8) with hh14|hh14
                ·exact FQ.f11 frk10 0 ⟨h17.2,h18,h2,h25,h26.2,h28,h3,h9,hh11,hh12,hh13,hh14,trivial⟩
                ·rcases lt_or_ge w (16) with hh15|hh15
                 ·rcases h27 with h27|h27
                  ·exact FQ.f13 frk12 9 ⟨bad,h0,h1,h15.2,h20,h23,h25,h27,h28,h31.2,h5,hh1,hh14,hh15,trivial⟩
                  ·exact FQ.f13 frk12 10 ⟨bad,h0,h1,h15.2,h20,h23,h25,h27,h28,h31.2,h9,hh1,hh14,hh15,trivial⟩
                 ·rcases lt_or_ge (u/2) (4) with hh16|hh16
                  ·exact FQ.f16 frk15 11 ⟨bad,h0,h1,h11,h15.2,h17.1,h19.2,h20,h23,h28,h31.2,h5,h9,hh1,hh14,hh15,hh16,trivial⟩
                  ·rcases lt_or_ge (g/8) (2) with hh17|hh17
                   ·rcases h27 with h27|h27
                    ·exact FQ.f17 frk16 2 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h23,h26.2,h27,h31.2,h32,h5,h9,hh1,hh13,hh16,hh17,trivial⟩
                    ·exact FQ.f16 frk15 12 ⟨bad,h0,h1,h15.2,h17.2,h18,h20,h23,h26.2,h27,h28,h31.2,h32,h9,hh1,hh15,hh16,trivial⟩
                   ·exact FQ.f14 frk13 8 ⟨bad,h0,h1,h13.1,h14.2,h15.2,h20,h23,h28,h3,h31.2,h32,h5,h9,hh17,trivial⟩
               ·exact FQ.f13 frk12 11 ⟨bad,h0,h1,h15.2,h23,h25,h28,h3,h31.2,h32,h5,h9,hh1,hh13,trivial⟩
              ·exact FQ.f13 frk12 12 ⟨bad,h1,h15.2,h20,h23,h25,h28,h3,h31.2,h32,h5,h9,hh1,hh12,trivial⟩
 ·have hn:=hnu un np
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((41)*k+(27)*r+(13)*e+(-27)*w+(-15)*g+(123)*i+(-36)*b+(-81)*v+(9)*(2*D)+(4)*(2*(a/2))+(10)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 11 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·exact FQ.f2 frk1 12 ⟨h14.2,h27,hh2,trivial⟩
   ·rcases h34 with h34|h34
    ·exact FQ.f14 frk13 9 ⟨bad,h0,h1,h10,h25,h27,h3,h30.2,h34,h35,h5,h8,h9,hh0,hh2,trivial⟩
    ·rcases h26 with h26|h26
     ·exact FQ.f13 frk12 13 ⟨bad,h0,h1,h25,h26,h27,h3,h30.2,h34,h35,h5,h9,hh0,hh2,trivial⟩
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·exact FQ.f13 frk12 14 ⟨bad,h0,h1,h13.2,h26,h30.2,h35,h5,h7,h8,h9,hh0,hh2,hh5,trivial⟩
      ·exact FQ.f14 frk13 10 ⟨bad,h0,h1,h13.1,h14.2,h25,h30.2,h34,h35,h5,h7,h8,h9,hh0,hh5,trivial⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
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
  have h27 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h28 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h29 : 0 ≤ 2*r+i-4*v-w := by omega
  have h30 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h31 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((41)*k+(27)*r+(13)*e+(-27)*w+(-15)*g+(123)*i+(-36)*b+(-81)*v+(9)*(2*D)+(4)*(2*(a/2))+(10)*(16*(g/16))+(16)*y) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 13 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 14 ⟨h14.2,h25,hh1,trivial⟩
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge u (7) with hh3|hh3
     ·rcases lt_or_ge (u/2) (3) with hh4|hh4
      ·rcases lt_or_ge (u/4) (1) with hh5|hh5
       ·rcases lt_or_ge r (8) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·exact FQ.f11 frk10 1 ⟨h10,h11,h17.1,h2,h22.2,h25,h28.1,h3,h9,hh5,hh6,hh7,trivial⟩
         ·exact FQ.f16 frk15 13 ⟨bad,h1,h10,h11,h17.1,h20,h21,h22.2,h25,h28.1,h3,h5,h9,hh0,hh1,hh5,hh7,trivial⟩
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·rcases lt_or_ge w (10) with hh8|hh8
          ·rcases lt_or_ge (u/2) (1) with hh9|hh9
           ·exact FQ.f16 frk15 14 ⟨bad,h0,h1,h10,h11,h17.1,h19.2,h20,h21,h25,h28.1,h3,h5,h9,hh0,hh1,hh9,trivial⟩
           ·rcases lt_or_ge D (0) with hh10|hh10
            ·rcases h27 with h27|h27
             ·exact FQ.f16 frk15 15 ⟨bad,h0,h1,h13.2,h17.2,h18,h21,h26.2,h27,h5,hh0,hh1,hh10,hh6,hh7,hh8,hh9,trivial⟩
             ·exact FQ.f16 frk15 16 ⟨bad,h0,h1,h13.2,h17.2,h18,h20,h21,h26.2,h27,h9,hh0,hh1,hh6,hh7,hh8,hh9,trivial⟩
            ·exact FQ.f13 frk12 15 ⟨bad,h0,h1,h13.2,h21,h3,h5,h9,hh0,hh1,hh10,hh6,hh7,hh8,trivial⟩
          ·exact FQ.f17 frk16 3 ⟨bad,h0,h11,h13.2,h15.2,h17.1,h20,h21,h22.2,h28.2,h3,h5,h9,hh1,hh5,hh7,hh8,trivial⟩
         ·exact FQ.f17 frk16 4 ⟨bad,h0,h1,h10,h11,h13.1,h14.2,h17.1,h20,h21,h22.2,h28.1,h3,h5,h9,hh0,hh5,hh7,trivial⟩
       ·rcases h24 with h24|h24|h24|h24|h24
        ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
         ·exact FQ.f17 frk16 5 ⟨bad,h10,h11,h12.2,h17.1,h19.2,h2,h20,h24,h25,h28.1,h3,h6,h9,hh0,hh1,hh4,hh7,trivial⟩
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases lt_or_ge w (11) with hh9|hh9
           ·rcases h27 with h27|h27
            ·exact FQ.f17 frk16 6 ⟨bad,h0,h1,h10,h12.1,h17.2,h20,h23,h24,h26.2,h27,h28.1,h5,hh0,hh1,hh5,hh7,hh9,trivial⟩
            ·exact FQ.f17 frk16 7 ⟨bad,h0,h1,h12.1,h13.2,h17.2,h20,h23,h24,h26.2,h27,h9,hh0,hh1,hh5,hh7,hh8,hh9,trivial⟩
           ·rcases lt_or_ge k (6) with hh10|hh10
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·exact FQ.f5 frk4 5 ⟨h2,h3,h9,hh10,hh11,hh9,trivial⟩
             ·rcases lt_or_ge k (5) with hh12|hh12
              ·exact FQ.f17 frk16 8 ⟨bad,h12.1,h13.2,h17.2,h2,h20,h23,h24,h26.2,h3,h5,h9,hh0,hh1,hh12,hh5,hh7,hh8,trivial⟩
              ·exact FQ.f16 frk15 17 ⟨bad,h1,h11,h13.2,h17.1,h19.2,h20,h24,h4,h5,hh0,hh1,hh11,hh12,hh4,hh8,trivial⟩
            ·rcases h31 with h31|h31
             ·exact FQ.f17 frk16 9 ⟨bad,h0,h1,h11,h13.2,h15.2,h17.1,h19.2,h20,h24,h28.2,h31,h5,hh1,hh10,hh4,hh8,hh9,trivial⟩
             ·exact FQ.f9 frk8 0 ⟨h11,h13.2,h17.1,h19.2,h28.2,h31.2,hh10,hh4,hh8,hh9,trivial⟩
          ·exact FQ.f17 frk16 10 ⟨bad,h0,h1,h10,h11,h13.1,h14.2,h17.1,h19.2,h20,h24,h28.1,h3,h5,h9,hh0,hh4,hh8,trivial⟩
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exact FQ.f2 frk1 15 ⟨h13.2,h24,hh7,trivial⟩
         ·exact FQ.f17 frk16 11 ⟨bad,h0,h1,h10,h11,h13.1,h14.2,h17.1,h19.2,h20,h21,h28.1,h3,h5,h9,hh0,hh4,hh7,trivial⟩
        ·exact FQ.f2 frk1 16 ⟨h23,h24,hh5,trivial⟩
        ·exact FQ.f3 frk2 3 ⟨h19.2,h24,hh4,hh5,trivial⟩
        ·exact FQ.f2 frk1 17 ⟨h23,h24,trivial⟩
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge k (7) with hh8|hh8
         ·rcases lt_or_ge i (1) with hh9|hh9
          ·exact FQ.f11 frk10 2 ⟨h13.2,h17.2,h19.1,h26.2,h29,h3,h30,h5,hh4,hh6,hh8,hh9,trivial⟩
          ·rcases lt_or_ge k (6) with hh10|hh10
           ·exact FQ.f11 frk10 3 ⟨h13.2,h17.2,h19.1,h26.2,h29,h3,h30,h4,h5,hh10,hh4,hh6,trivial⟩
           ·exact FQ.f16 frk15 18 ⟨bad,h1,h11,h13.2,h17.1,h18,h21,h27,h5,hh0,hh1,hh10,hh3,hh4,hh6,hh9,trivial⟩
         ·exact FQ.f16 frk15 19 ⟨bad,h0,h1,h11,h13.2,h17.1,h18,h21,h27,h5,hh0,hh1,hh3,hh4,hh6,hh8,trivial⟩
        ·rcases lt_or_ge v (1) with hh8|hh8
         ·rcases lt_or_ge k (7) with hh9|hh9
          ·exact FQ.f16 frk15 20 ⟨bad,h1,h13.2,h17.2,h18,h19.1,h21,h26.2,h27,h29,h30,hh0,hh1,hh4,hh6,hh8,hh9,trivial⟩
          ·exact FQ.f16 frk15 21 ⟨bad,h0,h1,h11,h13.2,h17.1,h18,h21,h27,hh0,hh1,hh3,hh4,hh6,hh8,hh9,trivial⟩
         ·exact FQ.f17 frk16 12 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h19.1,h21,h26.2,h27,h28.2,h29,h9,hh1,hh4,hh6,hh8,trivial⟩
       ·exact FQ.f17 frk16 13 ⟨bad,h0,h1,h10,h11,h13.1,h14.2,h17.1,h18,h21,h28.1,h3,h5,h9,hh0,hh3,hh4,hh6,trivial⟩
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·exact FQ.f16 frk15 22 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h20,h21,h26.2,h28.2,h29,h30,h5,h9,hh1,hh3,hh5,trivial⟩
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·exact FQ.f3 frk2 4 ⟨h13.1,h14.2,hh5,hh6,trivial⟩
       ·rcases lt_or_ge g (20) with hh7|hh7
        ·exact FQ.f13 frk12 16 ⟨bad,h0,h1,h10,h20,h21,h28.1,h29,h3,h5,h9,hh0,hh6,hh7,trivial⟩
        ·rcases lt_or_ge (g/8) (3) with hh8|hh8
         ·exact FQ.f2 frk1 18 ⟨h13.2,hh7,hh8,trivial⟩
         ·rcases lt_or_ge k (16) with hh9|hh9
          ·exact FQ.f14 frk13 11 ⟨bad,h10,h13.1,h2,h20,h21,h28.1,h29,h3,h5,h9,hh0,hh6,hh8,hh9,trivial⟩
          ·rcases lt_or_ge w (32) with hh10|hh10
           ·exact FQ.f14 frk13 12 ⟨bad,h0,h1,h10,h13.1,h20,h21,h28.1,h5,h9,hh0,hh10,hh6,hh8,hh9,trivial⟩
           ·rcases lt_or_ge (u/2) (8) with hh11|hh11
            ·exact FQ.f16 frk15 23 ⟨bad,h0,h1,h10,h11,h17.1,h19.2,h20,h21,h28.1,h5,h9,hh0,hh10,hh11,hh6,hh9,trivial⟩
            ·rcases lt_or_ge (u/4) (4) with hh12|hh12
             ·exact FQ.f3 frk2 5 ⟨h19.1,h22.2,hh11,hh12,trivial⟩
             ·rcases lt_or_ge (g/8) (4) with hh14|hh14
              ·exact FQ.f18 frk17 0 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h21,h23,h26.2,h28.2,h29,h30,h5,h9,hh11,hh12,hh14,hh6,trivial⟩
              ·rcases lt_or_ge (g/16) (2) with hh15|hh15
               ·exact FQ.f3 frk2 6 ⟨h13.1,h14.2,hh14,hh15,trivial⟩
               ·exact FQ.f13 frk12 17 ⟨bad,h0,h1,h10,h14.2,h20,h21,h28.1,h29,h3,h5,h9,hh0,hh15,trivial⟩
    ·rcases lt_or_ge (u/4) (2) with hh3|hh3
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge u (7) with hh5|hh5
       ·rcases h27 with h27|h27
        ·rcases lt_or_ge (u/2) (3) with hh8|hh8
         ·rcases lt_or_ge r (6) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (3) with hh10|hh10
           ·rcases h24 with h24|h24|h24|h24|h24
            ·exact FQ.f17 frk16 14 ⟨bad,h10,h11,h12.2,h17.1,h19.2,h20,h24,h25,h28.1,h29,h3,h9,hh0,hh1,hh10,hh8,hh9,trivial⟩
            ·exact FQ.f6 frk5 1 ⟨h10,h24,h28.1,h29,h3,h4,hh9,trivial⟩
            ·exact FQ.f10 frk9 0 ⟨h10,h11,h17.1,h2,h24,h25,h28.1,h3,h4,h9,hh9,trivial⟩
            ·rcases lt_or_ge (u/4) (1) with hh12|hh12
             ·exact FQ.f11 frk10 4 ⟨h10,h11,h17.1,h2,h22.2,h25,h28.1,h3,h4,h9,hh12,hh9,trivial⟩
             ·exact FQ.f3 frk2 7 ⟨h19.2,h24,hh12,hh8,trivial⟩
            ·exact FQ.f11 frk10 5 ⟨h10,h11,h17.1,h2,h24,h25,h28.1,h3,h4,h9,hh3,hh9,trivial⟩
           ·exact FQ.f3 frk2 8 ⟨h12.1,h5,hh10,hh9,trivial⟩
          ·rcases h24 with h24|h24|h24|h24|h24
           ·rcases lt_or_ge k (6) with hh12|hh12
            ·rcases lt_or_ge (u/2) (2) with hh13|hh13
             ·exact FQ.f16 frk15 24 ⟨bad,h0,h1,h10,h11,h17.1,h19.2,h20,h24,h25,h28.1,h3,h5,h9,hh0,hh1,hh13,trivial⟩
             ·rcases lt_or_ge w (10) with hh14|hh14
              ·exact FQ.f8 frk7 0 ⟨h10,h17.2,h19.1,h25,h26.2,h28.1,hh12,hh13,hh14,trivial⟩
              ·rcases lt_or_ge u (5) with hh16|hh16
               ·exact FQ.f16 frk15 25 ⟨bad,h0,h1,h11,h13.2,h17.1,h18,h24,h3,h5,h9,hh0,hh1,hh13,hh14,hh16,hh4,trivial⟩
               ·rcases lt_or_ge i (1) with hh18|hh18
                ·exact FQ.f8 frk7 1 ⟨h17.2,h2,h26.2,h3,h9,hh12,hh16,hh18,hh9,trivial⟩
                ·rcases lt_or_ge k (5) with hh19|hh19
                 ·exact FQ.f8 frk7 2 ⟨h17.2,h2,h26.2,h3,h4,h9,hh16,hh19,hh9,trivial⟩
                 ·exact FQ.f16 frk15 26 ⟨bad,h1,h11,h13.2,h17.1,h19.2,h20,h24,h27,h5,hh0,hh1,hh18,hh19,hh4,hh8,trivial⟩
            ·exact FQ.f16 frk15 27 ⟨bad,h0,h1,h11,h13.2,h17.1,h19.2,h20,h24,h27,h5,hh0,hh1,hh12,hh4,hh8,trivial⟩
           ·exact FQ.f2 frk1 19 ⟨h13.2,h24,hh4,trivial⟩
           ·exact FQ.f15 frk14 12 ⟨bad,h0,h1,h10,h11,h17.1,h20,h23,h24,h25,h28.1,h3,h5,h9,hh0,hh1,trivial⟩
           ·rcases lt_or_ge (u/4) (1) with hh12|hh12
            ·rcases lt_or_ge ((r-e)/2) (4) with hh13|hh13
             ·exact FQ.f17 frk16 15 ⟨bad,h10,h11,h12.2,h17.1,h2,h20,h22.2,h23,h25,h28.1,h3,h6,h9,hh0,hh1,hh12,hh13,trivial⟩
             ·exact FQ.f18 frk17 1 ⟨bad,h0,h1,h11,h12.1,h13.2,h15.2,h17.1,h20,h22.2,h23,h28.2,h3,h5,h9,hh1,hh12,hh13,hh4,trivial⟩
            ·exact FQ.f3 frk2 9 ⟨h19.2,h24,hh12,hh8,trivial⟩
           ·rcases lt_or_ge k (6) with hh12|hh12
            ·rcases lt_or_ge ((r-e)/2) (4) with hh13|hh13
             ·rcases lt_or_ge (u/2) (2) with hh14|hh14
              ·exact FQ.f17 frk16 16 ⟨bad,h10,h11,h12.2,h17.1,h19.2,h2,h20,h23,h25,h28.1,h3,h6,h9,hh0,hh1,hh13,hh14,trivial⟩
              ·rcases lt_or_ge r (7) with hh15|hh15
               ·exact FQ.f17 frk16 17 ⟨bad,h10,h11,h17.1,h18,h2,h23,h24,h25,h28.1,h3,h5,h9,hh0,hh1,hh14,hh15,hh3,trivial⟩
               ·exact FQ.f17 frk16 18 ⟨bad,h0,h12.2,h13.2,h17.2,h18,h23,h26.2,h3,h9,hh0,hh1,hh12,hh13,hh14,hh15,hh4,trivial⟩
             ·exact FQ.f15 frk14 13 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h23,h28.2,h3,h5,h9,hh1,hh12,hh13,hh4,trivial⟩
            ·exact FQ.f16 frk15 28 ⟨bad,h0,h1,h11,h13.2,h17.1,h20,h23,h24,h27,h5,hh0,hh1,hh12,hh3,hh4,trivial⟩
         ·rcases lt_or_ge k (7) with hh10|hh10
          ·rcases lt_or_ge i (1) with hh11|hh11
           ·exact FQ.f11 frk10 6 ⟨h13.2,h17.2,h19.1,h26.2,h29,h3,h30,h5,hh10,hh11,hh4,hh8,trivial⟩
           ·rcases lt_or_ge w (13) with hh12|hh12
            ·exact FQ.f17 frk16 19 ⟨bad,h1,h13.2,h15.2,h17.2,h18,h19.1,h23,h26.2,h28.2,h29,h3,h5,hh1,hh11,hh12,hh4,hh8,trivial⟩
            ·exact FQ.f17 frk16 20 ⟨bad,h11,h13.2,h15.2,h17.1,h18,h23,h28.2,h3,h5,h9,hh1,hh11,hh12,hh4,hh5,hh8,trivial⟩
          ·exact FQ.f16 frk15 29 ⟨bad,h0,h1,h11,h13.2,h17.1,h18,h23,h27,h5,hh0,hh1,hh10,hh4,hh5,hh8,trivial⟩
        ·rcases lt_or_ge w (9) with hh7|hh7
         ·exact FQ.f13 frk12 18 ⟨bad,h0,h1,h10,h20,h23,h25,h27,h28.1,h3,h9,hh0,hh1,hh7,trivial⟩
         ·rcases lt_or_ge (u/2) (3) with hh9|hh9
          ·rcases lt_or_ge r (6) with hh10|hh10
           ·rcases h24 with h24|h24|h24|h24|h24
            ·exact FQ.f16 frk15 30 ⟨bad,h10,h11,h17.1,h19.2,h20,h24,h25,h27,h28.1,h29,h3,h9,hh0,hh1,hh10,hh9,trivial⟩
            ·exact FQ.f6 frk5 2 ⟨h10,h24,h28.1,h29,h3,h4,hh10,trivial⟩
            ·exact FQ.f8 frk7 3 ⟨h11,h17.1,h2,h24,h3,h4,h9,hh10,hh7,trivial⟩
            ·rcases lt_or_ge (u/4) (1) with hh12|hh12
             ·exact FQ.f11 frk10 7 ⟨h10,h11,h17.1,h2,h22.2,h25,h28.1,h3,h4,h9,hh10,hh12,trivial⟩
             ·exact FQ.f3 frk2 10 ⟨h19.2,h24,hh12,hh9,trivial⟩
            ·exact FQ.f11 frk10 8 ⟨h10,h11,h17.1,h2,h24,h25,h28.1,h3,h4,h9,hh10,hh3,trivial⟩
           ·rcases lt_or_ge ((r-e)/2) (3) with hh11|hh11
            ·exact FQ.f3 frk2 11 ⟨h12.2,h6,hh10,hh11,trivial⟩
            ·rcases lt_or_ge k (5) with hh12|hh12
             ·exact FQ.f14 frk13 13 ⟨bad,h10,h12.1,h2,h20,h23,h25,h27,h28.1,h3,h9,hh0,hh1,hh11,hh12,trivial⟩
             ·rcases lt_or_ge u (4) with hh13|hh13
              ·exact FQ.f15 frk14 14 ⟨bad,h0,h1,h11,h13.2,h17.1,h20,h23,h27,h9,hh0,hh1,hh12,hh13,hh4,hh7,trivial⟩
              ·rcases lt_or_ge w (11) with hh14|hh14
               ·rcases lt_or_ge (u/2) (2) with hh15|hh15
                ·exact FQ.f2 frk1 20 ⟨h19.2,hh13,hh15,trivial⟩
                ·rcases h24 with h24|h24|h24|h24|h24
                 ·exact FQ.f17 frk16 21 ⟨bad,h0,h1,h12.1,h13.2,h17.2,h18,h20,h24,h26.2,h27,h9,hh0,hh1,hh11,hh14,hh15,hh4,trivial⟩
                 ·exact FQ.f2 frk1 21 ⟨h13.2,h24,hh4,trivial⟩
                 ·exact FQ.f1 frk0 2 ⟨h24,hh13,trivial⟩
                 ·rcases lt_or_ge (u/4) (1) with hh17|hh17
                  ·exact FQ.f2 frk1 22 ⟨h22.2,hh13,hh17,trivial⟩
                  ·exact FQ.f3 frk2 12 ⟨h19.2,h24,hh17,hh9,trivial⟩
                 ·exact FQ.f18 frk17 2 ⟨bad,h0,h1,h12.1,h13.2,h17.2,h18,h23,h24,h26.2,h27,h9,hh0,hh1,hh11,hh14,hh15,hh3,hh4,trivial⟩
               ·rcases lt_or_ge u (5) with hh15|hh15
                ·exact FQ.f16 frk15 31 ⟨bad,h0,h11,h13.2,h15.2,h17.1,h20,h23,h27,h28.2,h3,h9,hh1,hh14,hh15,hh4,trivial⟩
                ·rcases lt_or_ge (u/4) (1) with hh16|hh16
                 ·exact FQ.f2 frk1 23 ⟨h22.2,hh15,hh16,trivial⟩
                 ·rcases h24 with h24|h24|h24|h24|h24
                  ·rcases lt_or_ge (a/2) (1) with hh18|hh18
                   ·exact FQ.f8 frk7 4 ⟨h12.1,h13.2,h15.2,h27,h28.2,hh11,hh14,hh18,hh4,trivial⟩
                   ·rcases lt_or_ge k (6) with hh19|hh19
                    ·exact FQ.f16 frk15 32 ⟨bad,h12.1,h15.1,h17.2,h2,h20,h24,h26.2,h27,h28.1,h3,h9,hh1,hh11,hh15,hh18,hh19,trivial⟩
                    ·exact FQ.f17 frk16 22 ⟨bad,h0,h1,h11,h12.1,h15.1,h17.1,h19.2,h20,h24,h27,h28.1,h9,hh1,hh11,hh18,hh19,hh9,trivial⟩
                  ·exact FQ.f2 frk1 24 ⟨h13.2,h24,hh4,trivial⟩
                  ·exact FQ.f1 frk0 3 ⟨h24,hh15,trivial⟩
                  ·exact FQ.f3 frk2 13 ⟨h19.2,h24,hh16,hh9,trivial⟩
                  ·exact FQ.f2 frk1 25 ⟨h24,hh15,hh3,trivial⟩
          ·rcases h31 with h31|h31
           ·exact FQ.f16 frk15 33 ⟨bad,h0,h1,h13.2,h17.2,h18,h19.1,h23,h26.2,h27,h29,h30,h31,hh0,hh1,hh4,hh9,trivial⟩
           ·exact FQ.f17 frk16 23 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h19.1,h23,h26.2,h27,h28.2,h29,h30,h31.2,hh1,hh4,hh9,trivial⟩
       ·exact FQ.f16 frk15 34 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h20,h23,h26.2,h28.2,h29,h30,h5,h9,hh1,hh4,hh5,trivial⟩
      ·rcases lt_or_ge (g/16) (1) with hh5|hh5
       ·exact FQ.f3 frk2 14 ⟨h13.1,h14.2,hh4,hh5,trivial⟩
       ·exact FQ.f17 frk16 24 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h20,h22.2,h23,h28.1,h3,h5,h9,hh0,hh3,hh4,hh5,trivial⟩
     ·rcases lt_or_ge (u/2) (4) with hh4|hh4
      ·exact FQ.f3 frk2 15 ⟨h19.2,h22.1,hh3,hh4,trivial⟩
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·exact FQ.f17 frk16 25 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h19.1,h23,h26.2,h28.2,h29,h30,h5,h9,hh1,hh4,hh6,trivial⟩
       ·rcases lt_or_ge (g/16) (1) with hh7|hh7
        ·exact FQ.f3 frk2 16 ⟨h13.1,h14.2,hh6,hh7,trivial⟩
        ·rcases lt_or_ge g (23) with hh8|hh8
         ·exact FQ.f13 frk12 19 ⟨bad,h0,h1,h10,h20,h23,h28.1,h29,h3,h5,h9,hh0,hh7,hh8,trivial⟩
         ·rcases lt_or_ge r (16) with hh9|hh9
          ·exact FQ.f13 frk12 20 ⟨bad,h1,h10,h20,h23,h28.1,h29,h3,h5,h9,hh0,hh7,hh8,hh9,trivial⟩
          ·rcases lt_or_ge w (32) with hh10|hh10
           ·exact FQ.f13 frk12 21 ⟨bad,h0,h1,h10,h20,h23,h28.1,h3,h5,h9,hh0,hh10,hh7,hh9,trivial⟩
           ·rcases lt_or_ge (u/2) (8) with hh11|hh11
            ·exact FQ.f16 frk15 35 ⟨bad,h0,h1,h10,h11,h17.1,h19.2,h20,h23,h28.1,h3,h5,h9,hh0,hh10,hh11,hh7,trivial⟩
            ·rcases lt_or_ge g (25) with hh12|hh12
             ·exact FQ.f15 frk14 15 ⟨bad,h0,h1,h17.2,h18,h23,h26.2,h29,h3,h30,h5,h9,hh0,hh11,hh12,hh7,trivial⟩
             ·rcases lt_or_ge (g/8) (4) with hh14|hh14
              ·exact FQ.f2 frk1 26 ⟨h13.2,hh12,hh14,trivial⟩
              ·rcases lt_or_ge (g/16) (2) with hh16|hh16
               ·exact FQ.f3 frk2 17 ⟨h13.1,h14.2,hh14,hh16,trivial⟩
               ·exact FQ.f13 frk12 22 ⟨bad,h0,h1,h10,h14.2,h20,h23,h28.1,h29,h3,h5,h9,hh0,hh16,trivial⟩
end ProximityPrize.SubmissionBinaryLower.T60
