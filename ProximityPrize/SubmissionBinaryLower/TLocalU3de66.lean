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
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 0))) (.v 1))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr8:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19 (.v 0)) (.mul 19 (.v 1))) (.mul (-11) (.v 2))) (.mul (-11) (.v 3))) (.mul (-9) (.v 4))) (.mul 61 (.v 5))) (.mul (-12) (.v 6))) (.mul (-45) (.v 7))) (.mul 3 (.mul 2 (.v 8)))) (.mul 2 (.mul 2 (.v 9)))) (.mul 1 (.mul 16 (.v 10)))) (.mul 16 (.v 11))) (.mul 3 (.v 12))))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 13) (.v 14))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.k 2) (.v 11))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 13) (.v 14))) (.mul 4 (.v 15)))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.add (.v 0) (.v 5))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 3)) (.mul 4 (.v 7))) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr24:FQ.R:=.lt (.v 15) (.k 0)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.v 3) (.v 0))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13)))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 14) (.v 15))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 14) (.v 15)) (.mul 4 (.v 16))) (.k 1))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.v 3))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr36:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def fr38:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.add (.v 11) (.k 0))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 1))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr43:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 1)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr45:FQ.R:=.le (.k 1) (.v 13)
private noncomputable def fr46:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13))))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 14) (.v 15))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 14) (.v 15))) (.mul 4 (.v 16)))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr51:FQ.R:=.lt (.v 16) (.k 0)
private noncomputable def fr52:FQ.R:=.lt (.v 13) (.k 1)
private noncomputable def fr53:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr54:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 13) (.v 14))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 14)) (.mul 4 (.v 15))) (.k 1))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 3) (.v 4))) (.mul 4 (.v 7)))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.v 6) (.v 5))
private noncomputable def fr60:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.sub (.v 0) (.v 1))) (.mul 4 (.v 5)))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.v 4)) (.k 1))
private noncomputable def fr64:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def fr65:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def fr67:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 0) (.v 1))) (.mul 2 (.v 2)))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 4 (.v 3)))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.sub (.v 13) (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 8))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 8))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 3))
private noncomputable def fr74:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 19 (.v 0)) (.mul 19 (.v 1))) (.mul (-33) (.v 2))) (.mul (-11) (.v 3))) (.mul (-9) (.v 4))) (.mul 61 (.v 5))) (.mul (-12) (.v 6))) (.mul (-45) (.v 7))) (.mul 3 (.mul 2 (.v 8)))) (.mul 2 (.mul 2 (.v 9)))) (.mul 1 (.mul 16 (.v 10)))) (.mul 16 (.v 11))) (.mul 3 (.v 12))))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def fr77:FQ.R:=.le (.k 4) (.v 13)
private noncomputable def fr78:FQ.R:=.lt (.v 0) (.k 7)
private noncomputable def fr79:FQ.R:=.le (.k 7) (.v 0)
private noncomputable def fr80:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 14))))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 15))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 15)) (.v 1))
private noncomputable def fr83:FQ.R:=.lt (.v 14) (.k 2)
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 13)))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 10))) (.v 4))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 14))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 14)) (.v 1))
private noncomputable def fr88:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 13))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.k 2)) (.v 14))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 8))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 14)) (.v 13)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.mul 2 (.v 8)))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 14))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 14)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr97:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def fr98:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 3))
private noncomputable def fr99:FQ.R:=.lt (.v 8) (.k 4)
private noncomputable def fr100:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def fr101:FQ.R:=.lt (.v 4) (.k 9)
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 8 (.v 1))))
private noncomputable def fr105:FQ.R:=.le (.k 9) (.v 0)
private noncomputable def fr106:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 14)))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.k 2)) (.v 15))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 15)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr110:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.k 0) (.add (.sub (.v 2) (.v 3)) (.v 4))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.mul 4 (.v 1))) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr113:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def fr114:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def fr115:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def fr116:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr117:FQ.R:=.le (.k 4) (.v 8)
private noncomputable def fr118:FQ.R:=.lt (.v 8) (.k 8)
private noncomputable def fr119:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.k 2)) (.v 13))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 13)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr121:FQ.R:=.le (.k 8) (.v 8)
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.v 3))
private noncomputable def fr123:FQ.R:=.lt (.v 4) (.k 11)
private noncomputable def fr124:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def fr125:FQ.R:=.le (.k 11) (.v 0)
private noncomputable def fr126:FQ.R:=.lt (.v 8) (.k 7)
private noncomputable def fr127:FQ.R:=.le (.k 7) (.v 8)
private noncomputable def fr128:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def fr129:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr130:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr131:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr132:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 1)) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 5)) (.mul 4 (.v 9)))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 8))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 7) (.mul 2 (.v 10))) (.v 0)) (.v 2))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 6)) (.v 7)) (.mul 4 (.v 11))) (.mul 3 (.v 12))) (.v 8))
private noncomputable def fr140:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def fr141:FQ.R:=.lt (.v 4) (.k 4)
private noncomputable def fr142:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def fr143:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 14)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 15)) (.mul 4 (.v 16)))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 13)) (.v 1))
private noncomputable def fr147:FQ.R:=.lt (.v 16) (.k 1)
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 15)))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 16)) (.v 14)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 16)) (.mul 4 (.v 17)))
private noncomputable def fr151:FQ.R:=.lt (.v 17) (.k 1)
private noncomputable def fr152:FQ.R:=.le (.k 4) (.v 15)
private noncomputable def fr153:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 5)) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr155:FQ.R:=.lt (.v 16) (.k 3)
private noncomputable def fr156:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def fr157:FQ.R:=.le (.k 6) (.v 0)
private noncomputable def fr158:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def fr159:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 15)))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 16)) (.mul 2 (.v 17)))
private noncomputable def fr162:FQ.R:=.lt (.v 17) (.k 3)
private noncomputable def fr163:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 1))) (.k 1))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 2))) (.k 2))
private noncomputable def fr169:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def fr170:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 1)) (.v 0))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 15)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.sub (.v 14) (.mul 2 (.v 16)))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr176:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr177:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 13))))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 16)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 15)) (.mul 2 (.v 17)))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.sub (.v 15) (.mul 2 (.v 17)))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1)))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 5))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr184:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fr185:FQ.R:=.le (.k 6) (.v 1)
private noncomputable def fr186:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 7)))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 0))) (.v 8)) (.v 5)))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr190:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr191:FQ.R:=.le (.k 6) (.v 5)
private noncomputable def fr192:FQ.R:=.lt (.v 4) (.k 7)
private noncomputable def fr193:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 16)) (.v 17)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 16)) (.mul 2 (.v 18)))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 15)) (.v 1)))
private noncomputable def fr197:FQ.R:=.le (.k 3) (.v 18)
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.v 16) (.mul 2 (.v 18)))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr200:FQ.R:=.lt (.v 0) (.k 8)
private noncomputable def fr201:FQ.R:=.le (.k 8) (.v 0)
private noncomputable def fr202:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 8 (.v 1)))
private noncomputable def fr203:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr204:FQ.R:=.lt (.v 0) (.k 10)
private noncomputable def fr205:FQ.R:=.le (.k 10) (.v 0)
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 2))) (.v 0))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 8 (.v 2)))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 0)) (.v 4))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.mul 4 (.v 6))) (.v 3))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 6))
private noncomputable def fr211:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def fr212:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 15))))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 16)))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 17)) (.v 14)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 17)) (.mul 2 (.v 18)))
private noncomputable def fr216:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr217:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def fr218:FQ.R:=.lt (.v 15) (.k 6)
private noncomputable def fr219:FQ.R:=.lt (.v 18) (.k 5)
private noncomputable def fr220:FQ.R:=.le (.k 0) (.sub (.v 5) (.mul 8 (.v 6)))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 7)) (.v 1)) (.v 8)) (.v 2)) (.v 9))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 9) (.mul 2 (.v 5))) (.v 0)) (.v 2))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 8)) (.v 9)) (.mul 4 (.v 11))) (.mul 3 (.v 12))) (.v 10))
private noncomputable def fr224:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fr225:FQ.R:=.lt (.v 4) (.k 6)
private noncomputable def fr226:FQ.R:=.lt (.v 7) (.k 11)
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr228:FQ.R:=.le (.k 11) (.v 1)
private noncomputable def fr229:FQ.R:=.le (.k 5) (.v 16)
private noncomputable def fr230:FQ.R:=.lt (.v 15) (.k 11)
private noncomputable def fr231:FQ.R:=.le (.k 0) (.neg (.sub (.v 3) (.mul 8 (.v 4))))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 6)) (.v 7)) (.v 0)) (.v 8)))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 3)) (.mul 4 (.v 0))) (.mul 2 (.v 1))) (.mul 5 (.v 9))) (.k 2)) (.mul 5 (.v 8)))
private noncomputable def fr235:FQ.R:=.lt (.v 2) (.k 6)
private noncomputable def fr236:FQ.R:=.lt (.v 7) (.k 12)
private noncomputable def fr237:FQ.R:=.le (.k 11) (.v 5)
private noncomputable def fr238:FQ.R:=.lt (.v 4) (.k 3)
private noncomputable def fr239:FQ.R:=.lt (.v 13) (.k 3)
private noncomputable def fr240:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 7)) (.mul 2 (.v 10)))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 13)) (.v 12))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 8)) (.v 9)) (.mul 4 (.v 12))) (.mul 3 (.v 13))) (.v 11))
private noncomputable def fr243:FQ.R:=.lt (.v 10) (.k 6)
private noncomputable def fr244:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr245:FQ.R:=.lt (.v 17) (.k 6)
private noncomputable def fr246:FQ.R:=.le (.k 12) (.v 0)
private noncomputable def fr247:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 5)))
private noncomputable def fr249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 6)) (.v 0)) (.v 7)) (.v 1)) (.v 8))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 6)) (.mul 2 (.v 9)))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 8) (.mul 2 (.v 4))) (.v 10)) (.v 1))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 1))
private noncomputable def fr253:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr254:FQ.R:=.lt (.v 3) (.k 6)
private noncomputable def fr255:FQ.R:=.lt (.v 9) (.k 6)
private noncomputable def fr256:FQ.R:=.le (.k 12) (.v 7)
private noncomputable def fr257:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 14))))
private noncomputable def fr258:FQ.R:=.lt (.v 14) (.k 6)
private noncomputable def fr259:FQ.R:=.le (.k 6) (.v 17)
private noncomputable def fr260:FQ.R:=.le (.k 6) (.v 13)
private noncomputable def fr261:FQ.R:=.lt (.v 14) (.k 3)
private noncomputable def fr262:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr263:FQ.R:=.lt (.v 14) (.k 8)
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 14)))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 15))))
private noncomputable def fr266:FQ.R:=.le (.k 8) (.v 14)
private noncomputable def fr267:FQ.R:=.lt (.v 15) (.k 4)
private noncomputable def fr268:FQ.R:=.le (.k 4) (.v 14)
private noncomputable def fr269:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 1)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 9))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 7))) (.v 0)) (.v 4))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 8))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.mul 4 (.v 8))) (.mul 3 (.v 9))) (.v 6))
private noncomputable def fr274:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 8))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 2)) (.mul 4 (.v 7)))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 8))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 8))) (.v 0)) (.v 4))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 9))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.mul 4 (.v 9))) (.mul 3 (.v 10))) (.v 6))
private noncomputable def fr281:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def fr282:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 4 (.v 1))) (.k 2))
private noncomputable def fr283:FQ.R:=.lt (.v 0) (.k 6)
private noncomputable def fr284:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 7)) (.v 2))
private noncomputable def fr285:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def fr286:FQ.R:=.le (.k 0) (.add (.v 11) (.k 1))
private noncomputable def fr287:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr288:FQ.R:=.lt (.v 0) (.k 5)
private noncomputable def fr289:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def fr290:FQ.R:=.lt (.v 16) (.k 2)
private noncomputable def fr291:FQ.R:=.lt (.v 16) (.k 6)
private noncomputable def fr292:FQ.R:=.lt (.v 15) (.k 2)
private noncomputable def fr293:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 5))))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 6)) (.v 7)) (.v 8)) (.v 1)) (.v 9)))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.sub (.v 6) (.mul 2 (.v 10)))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 9) (.mul 2 (.v 4))) (.v 0)) (.v 1)))
private noncomputable def fr298:FQ.R:=.lt (.v 8) (.k 6)
private noncomputable def fr299:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def fr300:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr301:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def fr302:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 8))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 9))) (.v 1)) (.v 5))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 0))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr307:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr309:FQ.R:=.le (.k 2) (.v 17)
private noncomputable def fr310:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 16))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 17)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 16)) (.v 1)))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 16)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr314:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 17)) (.v 1))
private noncomputable def fr315:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 1))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def fr317:FQ.R:=.le (.k 0) (.add (.sub (.k 3) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 17)) (.v 15))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private noncomputable def fr322:FQ.R:=.lt (.v 17) (.k 2)
private noncomputable def fr323:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 4 (.v 1)))
private noncomputable def fr324:FQ.R:=.le (.k 6) (.v 14)
private noncomputable def fr325:FQ.R:=.le (.k 6) (.v 16)
private noncomputable def fr326:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 4 (.v 2)))
private noncomputable def fr327:FQ.R:=.lt (.v 1) (.k 4)
private noncomputable def fr328:FQ.R:=.le (.k 4) (.v 16)
private noncomputable def fr329:FQ.R:=.lt (.v 3) (.k 15)
private noncomputable def fr330:FQ.R:=.le (.k 4) (.v 17)
private noncomputable def fr331:FQ.R:=.le (.k 15) (.v 3)
private noncomputable def fr332:FQ.R:=.lt (.v 0) (.k 11)
private noncomputable def fr333:FQ.R:=.lt (.v 16) (.k 11)
private noncomputable def fr334:FQ.R:=.le (.k 11) (.v 14)
private noncomputable def frc0:List FQ.C:=[⟨[fr166,fr116],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr6,fr7,fr8],[1,1,16]⟩,⟨[fr35,fr36,fr37],[1,2,1]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr6,fr71,fr8],[1,1,16]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr6,fr71,fr8],[1,1,16]⟩,⟨[fr104,fr105,fr106],[1,1,8]⟩,⟨[fr104,fr105,fr106],[1,1,8]⟩,⟨[fr104,fr125,fr106],[1,1,8]⟩,⟨[fr6,fr71,fr8],[1,1,16]⟩,⟨[fr0,fr1,fr2],[1,1,2]⟩,⟨[fr104,fr164,fr106],[1,1,8]⟩,⟨[fr165,fr166,fr115],[1,1,4]⟩,⟨[fr165,fr171],[1,1]⟩,⟨[fr202,fr203,fr204],[1,8,1]⟩,⟨[fr104,fr106,fr205],[1,8,1]⟩,⟨[fr282,fr283,fr115],[1,1,4]⟩,⟨[fr104,fr164,fr106],[1,1,8]⟩,⟨[fr316,fr166,fr203],[1,1,2]⟩,⟨[fr282,fr115,fr283],[1,4,1]⟩,⟨[fr323,fr283,fr203],[1,1,4]⟩,⟨[fr167,fr157,fr169],[1,1,2]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr3,fr4,fr0,fr5],[1,1,1,2]⟩,⟨[fr3,fr42,fr4,fr43],[1,1,1,2]⟩,⟨[fr3,fr4,fr0,fr5],[1,1,1,2]⟩,⟨[fr102,fr103,fr36,fr53],[1,1,1,2]⟩,⟨[fr102,fr103,fr36,fr53],[1,1,1,2]⟩,⟨[fr3,fr42,fr4,fr43],[1,1,1,2]⟩,⟨[fr3,fr4,fr157,fr158],[1,1,1,2]⟩,⟨[fr167,fr168,fr169,fr170],[1,1,2,4]⟩,⟨[fr3,fr4,fr157,fr158],[1,1,1,2]⟩,⟨[fr202,fr206,fr203,fr43],[1,1,8,16]⟩,⟨[fr3,fr4,fr157,fr158],[1,1,1,2]⟩,⟨[fr316,fr317,fr43,fr203],[1,1,4,2]⟩,⟨[fr3,fr4,fr158,fr157],[1,1,2,1]⟩,⟨[fr167,fr326,fr211,fr327],[1,1,4,2]⟩,⟨[fr202,fr206,fr203,fr43],[1,1,8,16]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr68,fr69,fr16,fr5],[1,1,4,2]⟩,⟨[fr3,fr72,fr73,fr4,fr74],[1,1,1,1,2]⟩]
private theorem frk3:FQ.allOk 4 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr61,fr62,fr63,fr64,fr65],[1,2,1,8,1]⟩,⟨[fr0,fr7,fr111,fr112,fr113,fr43,fr114],[1,4,1,1,1,3,3]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr207,fr208,fr209,fr129,fr210,fr211,fr123],[1,2,1,1,5,1,16,3]⟩,⟨[fr0,fr207,fr208,fr209,fr129,fr210,fr211,fr123],[1,2,1,1,5,1,16,3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr57,fr58,fr59,fr4,fr60,fr43],[1,1,2,1,1,8,2]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr104,fr186,fr187,fr33,fr188,fr189,fr190,fr191,fr192,fr106],[2,1,2,1,1,1,4,2,1,16]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr3,fr231,fr232,fr233,fr234,fr125,fr235,fr236,fr237,fr238,fr140],[2,4,5,5,1,3,4,5,10,32,5]⟩,⟨[fr0,fr7,fr269,fr129,fr270,fr271,fr134,fr272,fr273,fr235,fr225],[3,2,2,1,6,3,7,3,1,4,5]⟩,⟨[fr0,fr7,fr269,fr129,fr274,fr275,fr271,fr134,fr272,fr273,fr225],[3,2,2,1,4,6,3,7,3,1,5]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr247,fr248,fr249,fr250,fr251,fr252,fr19,fr253,fr254,fr255,fr256],[1,2,2,1,2,1,1,2,16,4,4,1]⟩,⟨[fr0,fr7,fr269,fr129,fr276,fr277,fr278,fr22,fr279,fr280,fr225,fr281],[3,2,2,1,4,6,3,7,3,1,5,16]⟩,⟨[fr0,fr7,fr269,fr129,fr284,fr277,fr278,fr22,fr279,fr280,fr285,fr225],[3,2,2,1,4,6,3,7,3,1,16,5]⟩,⟨[fr166,fr293,fr294,fr295,fr296,fr26,fr297,fr170,fr298,fr299,fr300,fr301],[1,2,2,1,2,1,1,2,1,4,4,16]⟩,⟨[fr302,fr7,fr186,fr187,fr134,fr303,fr33,fr304,fr305,fr306,fr225,fr307],[14,1,1,2,2,2,1,1,6,2,5,4]⟩]
private theorem frk9:FQ.allOk 11 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr9,fr10,fr11,fr13,fr15,fr37,fr33,fr17,fr40,fr18,fr41,fr19,fr22,fr23],[1,94,12,16,9,38,30,3,16,3,45,11,4,16]⟩,⟨[fr9,fr10,fr11,fr15,fr37,fr33,fr17,fr46,fr18,fr41,fr19,fr21,fr22,fr23],[1,46,4,9,22,6,3,16,3,13,11,8,4,16]⟩,⟨[fr9,fr10,fr11,fr39,fr15,fr16,fr37,fr50,fr18,fr41,fr19,fr21,fr22,fr23],[1,28,1,16,9,3,16,3,3,1,11,11,4,16]⟩,⟨[fr9,fr10,fr11,fr66,fr13,fr15,fr50,fr18,fr41,fr19,fr21,fr22,fr23,fr67],[1,34,2,4,16,9,1,3,5,11,10,4,16,18]⟩,⟨[fr75,fr10,fr11,fr66,fr13,fr76,fr30,fr18,fr41,fr19,fr21,fr22,fr23,fr79],[1,78,11,6,16,9,10,3,41,33,1,4,16,17]⟩,⟨[fr75,fr10,fr11,fr98,fr92,fr26,fr18,fr19,fr22,fr115,fr116,fr101,fr23,fr117],[1,49,12,16,11,45,3,33,4,8,30,9,16,6]⟩,⟨[fr0,fr7,fr132,fr133,fr134,fr135,fr136,fr137,fr46,fr138,fr139,fr140,fr141,fr142],[3,2,5,2,1,4,6,3,4,5,1,16,10,3]⟩,⟨[fr0,fr7,fr132,fr220,fr221,fr23,fr222,fr46,fr138,fr223,fr224,fr225,fr226,fr142],[3,2,5,6,2,1,3,4,5,1,48,10,4,3]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr9,fr10,fr11,fr27,fr39,fr15,fr30,fr26,fr17,fr18,fr7,fr21,fr22,fr31,fr23],[1,27,4,11,16,9,6,13,3,3,5,8,4,22,16]⟩,⟨[fr9,fr10,fr11,fr27,fr13,fr15,fr37,fr17,fr44,fr18,fr41,fr21,fr22,fr23,fr45],[1,34,2,11,16,9,7,3,4,3,5,10,4,16,22]⟩,⟨[fr9,fr10,fr11,fr27,fr39,fr15,fr16,fr26,fr50,fr18,fr7,fr21,fr22,fr31,fr23],[1,27,1,11,16,9,3,1,3,3,5,11,4,22,16]⟩,⟨[fr9,fr10,fr11,fr27,fr13,fr15,fr25,fr26,fr50,fr18,fr53,fr21,fr22,fr23,fr45],[1,29,2,16,16,9,2,5,3,3,5,10,4,16,32]⟩,⟨[fr9,fr10,fr11,fr27,fr39,fr15,fr25,fr26,fr50,fr18,fr7,fr21,fr22,fr31,fr23],[1,29,2,11,16,9,2,5,3,3,5,10,4,22,16]⟩,⟨[fr75,fr10,fr11,fr27,fr66,fr13,fr76,fr18,fr41,fr19,fr21,fr22,fr23,fr77,fr78],[1,28,1,10,6,16,9,3,1,23,11,4,16,20,3]⟩,⟨[fr75,fr11,fr47,fr98,fr91,fr92,fr94,fr18,fr41,fr19,fr21,fr22,fr23,fr99,fr52],[1,2,16,16,25,1,34,3,5,49,10,4,16,62,32]⟩,⟨[fr75,fr10,fr11,fr27,fr98,fr92,fr94,fr18,fr41,fr19,fr21,fr22,fr23,fr99,fr45],[1,25,2,9,16,1,9,3,5,24,10,4,16,12,18]⟩,⟨[fr75,fr10,fr11,fr27,fr98,fr26,fr92,fr94,fr18,fr21,fr22,fr100,fr101,fr23,fr31],[1,26,2,33,16,5,1,3,3,10,4,18,6,16,66]⟩,⟨[fr75,fr10,fr11,fr85,fr119,fr92,fr26,fr120,fr18,fr19,fr22,fr115,fr116,fr121],[1,45,12,1,16,11,45,4,3,33,4,4,30,6]⟩,⟨[fr75,fr10,fr11,fr27,fr98,fr122,fr18,fr19,fr21,fr22,fr45,fr123,fr23,fr117,fr124],[4,106,3,77,64,1,12,55,45,16,154,36,64,24,15]⟩,⟨[fr0,fr7,fr132,fr220,fr221,fr240,fr46,fr222,fr18,fr241,fr138,fr242,fr225,fr243,fr244],[3,2,5,6,2,4,1,3,7,3,5,1,10,8,48]⟩]
private theorem frk11:FQ.allOk 14 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr75,fr10,fr11,fr84,fr85,fr86,fr66,fr13,fr76,fr87,fr18,fr41,fr19,fr21,fr22,fr88],[2,74,5,19,2,3,12,32,41,3,6,14,66,19,2,152]⟩,⟨[fr75,fr10,fr11,fr31,fr85,fr89,fr90,fr91,fr92,fr93,fr94,fr18,fr19,fr7,fr20,fr21],[4,77,3,40,4,8,64,44,31,32,12,12,132,1,17,45]⟩,⟨[fr75,fr11,fr47,fr90,fr95,fr91,fr92,fr96,fr94,fr18,fr41,fr19,fr21,fr22,fr23,fr97],[1,2,16,16,108,56,1,31,3,3,5,49,10,4,16,32]⟩,⟨[fr75,fr10,fr11,fr27,fr90,fr91,fr92,fr96,fr94,fr18,fr41,fr19,fr21,fr22,fr23,fr88],[1,27,2,11,16,2,1,4,3,3,5,22,10,4,16,22]⟩,⟨[fr75,fr10,fr11,fr84,fr85,fr90,fr92,fr26,fr96,fr94,fr18,fr19,fr22,fr116,fr88,fr118],[1,41,12,4,1,16,11,45,4,4,3,33,4,30,32,2]⟩,⟨[fr75,fr10,fr11,fr84,fr85,fr90,fr122,fr96,fr94,fr18,fr19,fr21,fr22,fr88,fr126,fr124],[4,29,3,61,4,64,1,16,61,12,132,45,16,488,98,15]⟩,⟨[fr75,fr10,fr11,fr27,fr85,fr90,fr122,fr96,fr18,fr19,fr21,fr22,fr45,fr127,fr124],[4,90,3,61,4,64,1,16,12,71,45,16,122,24,15]⟩,⟨[fr75,fr10,fr11,fr27,fr90,fr98,fr92,fr96,fr94,fr18,fr41,fr19,fr22,fr23,fr31,fr128],[1,88,12,2,12,4,11,3,3,3,45,31,4,16,4,30]⟩,⟨[fr75,fr27,fr129,fr90,fr98,fr130,fr122,fr96,fr94,fr18,fr41,fr21,fr22,fr23,fr31,fr8],[1,33,19,12,4,117,20,3,3,3,38,31,4,16,66,63]⟩,⟨[fr75,fr11,fr27,fr90,fr98,fr92,fr96,fr94,fr18,fr41,fr19,fr22,fr23,fr31,fr131,fr0],[1,12,2,12,4,11,3,3,3,45,31,4,16,4,88,30]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr66,fr46,fr154,fr18,fr41,fr19,fr21,fr23,fr22,fr159,fr83],[2,59,5,32,18,12,32,3,6,2,34,19,32,8,64,144]⟩,⟨[fr75,fr31,fr107,fr85,fr129,fr66,fr13,fr146,fr130,fr18,fr41,fr19,fr21,fr22,fr78,fr110],[1,19,30,1,18,6,16,19,104,3,29,33,30,4,41,240]⟩,⟨[fr75,fr31,fr107,fr85,fr129,fr66,fr13,fr146,fr130,fr18,fr41,fr19,fr21,fr22,fr200,fr110],[1,19,30,1,18,6,16,19,104,3,29,33,30,4,41,240]⟩,⟨[fr75,fr11,fr177,fr86,fr66,fr13,fr182,fr18,fr41,fr19,fr21,fr22,fr217,fr228,fr239,fr131],[2,5,24,3,12,32,3,6,14,66,19,2,32,41,192,74]⟩,⟨[fr75,fr10,fr11,fr31,fr107,fr85,fr66,fr13,fr146,fr154,fr183,fr18,fr19,fr21,fr22,fr268],[36,712,90,314,96,36,216,576,314,63,61,108,1066,342,144,768]⟩,⟨[fr75,fr31,fr264,fr129,fr66,fr286,fr91,fr146,fr130,fr18,fr19,fr21,fr23,fr22,fr287,fr288],[3,28,29,25,18,48,29,28,109,9,70,61,48,12,58,65]⟩,⟨[fr75,fr34,fr11,fr27,fr80,fr66,fr286,fr18,fr41,fr19,fr21,fr23,fr22,fr283,fr159,fr83],[1,28,1,19,9,6,16,3,1,14,11,16,4,3,38,72]⟩,⟨[fr75,fr31,fr107,fr129,fr66,fr286,fr146,fr130,fr18,fr19,fr21,fr22,fr110,fr228,fr217,fr332],[3,28,29,25,18,48,28,109,9,99,61,12,232,29,48,65]⟩,⟨[fr75,fr10,fr11,fr31,fr107,fr66,fr286,fr146,fr154,fr183,fr18,fr19,fr21,fr22,fr217,fr287],[36,712,90,314,60,216,576,314,63,61,108,1066,342,144,576,480]⟩]
private theorem frk12:FQ.allOk 15 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24],[4,44,3,88,64,176,36,77,12,12,44,62,45,16,64,704]⟩,⟨[fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr25,fr26,fr17,fr18,fr19,fr21,fr22,fr23,fr24],[1,29,2,22,16,44,9,18,5,3,3,11,10,4,16,176]⟩,⟨[fr9,fr10,fr11,fr54,fr13,fr55,fr15,fr37,fr33,fr50,fr18,fr41,fr19,fr22,fr23,fr56],[1,94,12,22,16,44,9,38,30,3,3,45,11,4,16,176]⟩,⟨[fr9,fr10,fr11,fr54,fr13,fr55,fr15,fr37,fr33,fr50,fr18,fr41,fr19,fr22,fr23,fr56],[1,94,12,22,16,44,9,38,30,3,3,45,11,4,16,176]⟩,⟨[fr9,fr10,fr11,fr54,fr70,fr39,fr15,fr37,fr50,fr18,fr41,fr19,fr21,fr22,fr23,fr56],[1,34,2,1,2,16,9,18,2,3,5,11,10,4,16,4]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr66,fr13,fr82,fr18,fr41,fr19,fr21,fr22,fr23,fr77,fr83],[2,74,5,41,24,3,12,32,3,6,14,25,19,2,32,82,192]⟩,⟨[fr75,fr10,fr11,fr27,fr107,fr85,fr108,fr26,fr92,fr109,fr94,fr18,fr21,fr22,fr100,fr110,fr31],[1,22,2,33,3,1,16,5,1,4,3,3,10,4,22,24,66]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr66,fr13,fr196,fr18,fr41,fr19,fr21,fr22,fr217,fr260,fr261],[2,74,5,41,24,3,12,32,3,6,14,25,19,2,32,82,192]⟩,⟨[fr75,fr11,fr31,fr257,fr160,fr66,fr13,fr146,fr154,fr130,fr18,fr19,fr21,fr22,fr217,fr262,fr263],[2,5,57,139,96,12,32,57,60,226,6,205,19,8,32,768,278]⟩,⟨[fr75,fr10,fr11,fr31,fr264,fr265,fr66,fr13,fr146,fr154,fr18,fr19,fr21,fr22,fr217,fr266,fr267],[4,113,10,1,61,34,24,64,1,7,12,71,38,16,64,122,272]⟩,⟨[fr75,fr31,fr143,fr144,fr129,fr66,fr46,fr91,fr146,fr130,fr18,fr19,fr21,fr23,fr22,fr218,fr156],[3,93,65,65,25,18,48,159,93,109,9,99,61,48,12,130,101]⟩,⟨[fr75,fr10,fr11,fr177,fr172,fr66,fr286,fr175,fr154,fr183,fr18,fr19,fr22,fr228,fr217,fr239,fr334],[4,76,48,96,76,24,64,76,45,15,12,102,16,2,64,768,152]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr9,fr10,fr11,fr27,fr28,fr13,fr29,fr15,fr30,fr26,fr17,fr18,fr22,fr31,fr23,fr32,fr33],[1,22,12,11,16,16,32,9,27,45,3,3,4,22,16,128,3]⟩,⟨[fr9,fr11,fr27,fr28,fr13,fr29,fr15,fr30,fr26,fr17,fr18,fr19,fr22,fr31,fr23,fr32,fr34],[1,12,8,16,16,32,9,30,45,3,3,3,4,16,16,128,19]⟩,⟨[fr9,fr10,fr11,fr27,fr28,fr13,fr29,fr15,fr30,fr26,fr17,fr18,fr19,fr31,fr23,fr32,fr38],[1,19,12,8,16,16,32,9,30,45,3,3,3,16,16,128,4]⟩,⟨[fr9,fr11,fr47,fr48,fr13,fr49,fr15,fr16,fr50,fr18,fr19,fr20,fr21,fr22,fr23,fr51,fr52],[4,3,44,108,64,216,36,121,12,12,88,106,45,16,64,864,88]⟩,⟨[fr9,fr10,fr11,fr27,fr48,fr13,fr49,fr15,fr16,fr50,fr18,fr53,fr21,fr22,fr23,fr51,fr45],[4,106,3,62,2,64,4,36,15,12,12,18,45,16,64,16,124]⟩,⟨[fr9,fr10,fr11,fr27,fr28,fr13,fr29,fr15,fr30,fr26,fr50,fr18,fr19,fr22,fr31,fr23,fr32],[1,19,12,8,22,16,44,9,30,45,3,3,3,4,16,16,176]⟩,⟨[fr9,fr10,fr11,fr27,fr48,fr13,fr49,fr15,fr16,fr50,fr18,fr53,fr21,fr22,fr23,fr51,fr45],[4,106,3,62,2,64,4,36,15,12,12,18,45,16,64,16,124]⟩,⟨[fr9,fr10,fr11,fr27,fr28,fr13,fr29,fr15,fr30,fr26,fr50,fr18,fr19,fr22,fr31,fr23,fr32],[1,19,12,8,22,16,44,9,30,45,3,3,3,4,16,16,176]⟩,⟨[fr75,fr31,fr143,fr144,fr129,fr66,fr13,fr145,fr91,fr146,fr130,fr18,fr19,fr21,fr23,fr22,fr147,fr131],[5,54,41,41,8,30,80,82,63,54,47,15,165,68,80,20,328,101]⟩,⟨[fr75,fr31,fr143,fr144,fr153,fr66,fr46,fr91,fr146,fr154,fr130,fr18,fr19,fr21,fr23,fr22,fr155,fr156],[1,31,5,5,10,6,16,53,31,25,103,3,33,12,16,4,20,67]⟩,⟨[fr75,fr11,fr31,fr172,fr173,fr174,fr13,fr91,fr175,fr146,fr154,fr130,fr18,fr19,fr23,fr22,fr176,fr156],[1,12,19,19,6,32,16,29,19,19,49,151,3,33,16,4,76,79]⟩,⟨[fr75,fr11,fr31,fr143,fr144,fr227,fr13,fr146,fr130,fr18,fr19,fr21,fr22,fr217,fr228,fr229,fr230,fr131],[2,1,9,8,8,12,32,9,2,6,66,23,8,32,21,24,28,52]⟩,⟨[fr75,fr10,fr11,fr31,fr143,fr144,fr153,fr66,fr286,fr91,fr146,fr18,fr19,fr21,fr23,fr22,fr289,fr290],[8,212,6,77,75,75,150,48,128,82,77,24,264,90,128,32,47,300]⟩,⟨[fr75,fr10,fr11,fr31,fr143,fr265,fr149,fr66,fr286,fr146,fr18,fr21,fr23,fr22,fr43,fr291,fr185,fr292],[4,106,3,15,14,6,14,24,64,15,12,45,64,16,132,28,47,48]⟩,⟨[fr75,fr10,fr31,fr143,fr160,fr85,fr149,fr129,fr66,fr286,fr146,fr130,fr18,fr19,fr21,fr22,fr291,fr163],[5,101,54,41,68,5,41,8,30,80,54,47,15,165,68,20,82,544]⟩,⟨[fr75,fr11,fr177,fr172,fr173,fr286,fr175,fr154,fr130,fr183,fr18,fr19,fr23,fr22,fr324,fr176,fr97,fr78],[6,72,218,228,36,96,228,89,86,41,18,116,96,24,420,72,1744,114]⟩,⟨[fr75,fr11,fr31,fr172,fr173,fr286,fr91,fr175,fr146,fr154,fr183,fr18,fr19,fr23,fr22,fr176,fr79,fr156],[20,240,700,60,120,320,616,60,700,225,151,60,358,320,80,240,320,1314]⟩,⟨[fr75,fr10,fr11,fr31,fr172,fr173,fr174,fr286,fr175,fr146,fr154,fr183,fr18,fr19,fr23,fr22,fr328,fr329],[12,343,144,98,228,72,384,192,228,98,135,22,36,352,192,48,912,213]⟩,⟨[fr75,fr10,fr11,fr31,fr143,fr160,fr149,fr66,fr286,fr146,fr18,fr19,fr21,fr22,fr163,fr217,fr125,fr333],[8,212,6,77,75,82,75,48,128,77,24,264,90,32,656,128,47,150]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr75,fr10,fr11,fr31,fr143,fr148,fr149,fr66,fr13,fr150,fr146,fr130,fr18,fr19,fr21,fr23,fr22,fr151,fr152],[2,52,1,9,8,21,8,12,32,16,9,2,6,45,23,32,8,64,42]⟩,⟨[fr75,fr10,fr31,fr143,fr160,fr85,fr149,fr161,fr129,fr66,fr46,fr146,fr130,fr18,fr19,fr21,fr22,fr162,fr163],[5,101,54,41,68,5,41,82,8,30,80,54,47,15,165,68,20,164,544]⟩,⟨[fr75,fr10,fr31,fr143,fr160,fr85,fr149,fr161,fr129,fr66,fr13,fr146,fr130,fr18,fr19,fr21,fr22,fr162,fr163],[5,101,54,41,68,5,41,82,8,30,80,54,47,15,165,68,20,164,544]⟩,⟨[fr75,fr11,fr177,fr86,fr178,fr179,fr180,fr13,fr181,fr182,fr183,fr26,fr18,fr19,fr23,fr184,fr185,fr78,fr97],[5,60,261,10,200,30,370,80,200,10,49,225,15,67,80,800,109,105,2088]⟩,⟨[fr75,fr10,fr11,fr31,fr143,fr212,fr149,fr161,fr66,fr13,fr146,fr26,fr18,fr19,fr22,fr217,fr218,fr245,fr246],[2,98,24,9,31,2,31,62,12,32,9,90,6,68,8,32,4,124,69]⟩,⟨[fr75,fr11,fr31,fr257,fr178,fr179,fr180,fr13,fr181,fr146,fr154,fr130,fr183,fr18,fr19,fr22,fr217,fr258,fr259],[4,48,76,142,76,24,128,64,76,76,51,24,29,12,216,16,64,284,304]⟩,⟨[fr75,fr308,fr10,fr27,fr80,fr178,fr179,fr129,fr286,fr181,fr130,fr19,fr21,fr23,fr22,fr283,fr159,fr309,fr83],[1,3,19,22,9,3,6,2,16,3,11,11,14,16,4,12,44,12,72]⟩,⟨[fr75,fr10,fr11,fr31,fr264,fr265,fr310,fr311,fr66,fr286,fr312,fr26,fr18,fr19,fr23,fr157,fr245,fr287,fr292],[1,49,12,9,12,13,2,9,6,16,2,45,3,21,16,28,18,24,104]⟩,⟨[fr75,fr10,fr11,fr31,fr264,fr265,fr313,fr66,fr46,fr314,fr315,fr18,fr19,fr21,fr23,fr22,fr291,fr287,fr292],[4,106,3,14,47,6,14,24,64,15,15,12,85,45,64,16,28,94,48]⟩,⟨[fr75,fr10,fr11,fr31,fr86,fr318,fr227,fr286,fr319,fr91,fr320,fr321,fr18,fr19,fr21,fr23,fr157,fr322,fr216],[8,212,6,75,16,75,48,128,198,82,77,93,24,264,90,128,47,792,96]⟩,⟨[fr75,fr10,fr11,fr177,fr86,fr178,fr179,fr286,fr181,fr182,fr183,fr26,fr18,fr19,fr23,fr184,fr97,fr79,fr185],[5,185,60,113,10,15,30,80,15,10,12,225,15,141,80,60,904,80,72]⟩,⟨[fr75,fr10,fr31,fr143,fr160,fr85,fr149,fr129,fr66,fr150,fr286,fr146,fr130,fr18,fr19,fr21,fr22,fr322,fr163],[5,101,54,41,68,5,41,8,30,82,80,54,47,15,165,68,20,328,544]⟩,⟨[fr75,fr10,fr11,fr177,fr86,fr178,fr179,fr286,fr181,fr182,fr154,fr183,fr18,fr19,fr21,fr23,fr97,fr330,fr331],[8,63,32,244,16,24,48,128,24,16,26,35,24,194,64,128,1952,96,169]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr193,fr194,fr13,fr195,fr196,fr183,fr26,fr18,fr19,fr23,fr197,fr79,fr159,fr83],[5,185,60,72,113,10,15,30,80,15,10,12,225,15,69,80,60,80,144,904]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr193,fr194,fr198,fr13,fr195,fr196,fr154,fr199,fr18,fr23,fr197,fr79,fr159,fr83],[8,302,96,264,362,16,147,48,246,128,147,145,90,129,24,128,588,5,528,2896]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr193,fr194,fr13,fr195,fr196,fr183,fr26,fr18,fr19,fr23,fr83,fr197,fr159,fr201],[5,185,60,72,113,10,15,30,80,15,10,12,225,15,69,80,904,60,144,80]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr193,fr194,fr198,fr13,fr195,fr196,fr154,fr199,fr18,fr23,fr83,fr197,fr159,fr201],[8,302,96,264,362,16,147,48,246,128,147,145,90,129,24,128,2896,588,528,5]⟩,⟨[fr75,fr31,fr143,fr212,fr213,fr214,fr215,fr129,fr66,fr13,fr146,fr130,fr18,fr19,fr21,fr22,fr216,fr217,fr218,fr219],[3,93,65,101,159,65,130,25,18,48,93,109,9,200,61,12,1272,48,202,260]⟩,⟨[fr75,fr10,fr11,fr27,fr80,fr81,fr193,fr194,fr286,fr195,fr196,fr154,fr199,fr18,fr23,fr159,fr325,fr197,fr83,fr79],[8,302,96,264,362,16,147,48,128,147,145,90,129,24,128,528,246,96,2896,5]⟩]
private theorem frk16:FQ.allOk 19 frc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 8500000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem fru3de66 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hp:HPass g u n y)
  {exb:ℤ} (ne:0≤exb) (credit:0<g → e=1 → 0<a → i=0 → v=0 → 1≤exb) :
  0 ≤ 19*k+19*r-11*e-11*w-9*g+61*i-12*b-45*v+3*(2*D)+2*(a-a%2)+1*(g-g%16)+16*y-22*(if 0<g then e else 0)+3*exb:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain ⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have hu0:=h0z g0
  rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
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
  have h20 : 0 ≤ (u-z/2)-4*((u-z/2)/4) ∧ 0 ≤ 3-(u-z/2)+4*((u-z/2)/4) := by omega
  have h21 : 0 ≤ (u-z/2)-4*((u-z/2)/4)-1 ∨ 0 ≤ y+0 := by omega
  have h22 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h23 : 0 ≤ r+i-w := by omega
  have hyp67:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by omega
  have h25 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h26 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ w ∨ 0 ≤ k+w-1 := by omega
  have h28 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h30 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ y := by omega
  have h31 : 0 ≤ exb := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((19)*k+(19)*r+(-11)*e+(-11)*w+(-9)*g+(61)*i+(-12)*b+(-45)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(16)*y+(3)*exb) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 0 ⟨h10,h14.2,hh0,trivial⟩
  ·rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
   ·exact FQ.f3 frk2 0 ⟨h11.2,h6,h7,hh1,trivial⟩
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·exact FQ.f2 frk1 1 ⟨h13.2,h22.1,hh2,trivial⟩
    ·rcases h28 with h28|h28
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases h25 with h25|h25
        ·exact FQ.f16 frk13 0 ⟨bad,h0,h1,h15.1,h19,h20.2,h22.2,h25,h28,h31,h6,h8,h9,hh0,hh2,hh5,trivial⟩
        ·exact FQ.f16 frk13 1 ⟨bad,h0,h1,h15.1,h19,h20.2,h22.2,h25,h26,h28,h31,h6,h9,hh0,hh2,hh5,trivial⟩
       ·rcases h21 with h21|h21
        ·rcases pol0 with pol0|pol0|pol0
         ·exact FQ.f17 frk14 0 ⟨bad,h0,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,h31,hh0,hh1,hh2,hh5,pol0,trivial⟩
         ·exact FQ.f17 frk14 1 ⟨bad,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,h31,h6,hh0,hh1,hh2,hh5,pol0,trivial⟩
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·exact FQ.f2 frk1 2 ⟨h14.2,hh8,pol0,trivial⟩
          ·exact FQ.f17 frk14 2 ⟨bad,h0,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,h31,h6,hh1,hh2,hh5,hh8,trivial⟩
        ·exact FQ.f14 frk11 0 ⟨bad,h0,h1,h11.1,h21,h22.2,h23,h26,h28,h31,h7,h9,hh0,hh1,hh2,trivial⟩
      ·rcases h30 with h30|h30|h30
       ·exact FQ.f13 frk10 0 ⟨bad,h0,h1,h19,h22.2,h26.1,h26.2,h28,h30,h31,h4,h6,hh0,hh2,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·exact FQ.f3 frk2 1 ⟨h11.2,h26.1,h6,hh6,trivial⟩
        ·exact FQ.f14 frk11 1 ⟨bad,h0,h1,h11.1,h19,h22.2,h26.1,h28,h30,h31,h4,h9,hh0,hh2,hh6,trivial⟩
       ·exact FQ.f13 frk10 1 ⟨bad,h0,h1,h22.2,h26.1,h26.2,h28,h30,h31,h4,h6,h9,hh0,hh2,trivial⟩
     ·rcases h25 with h25|h25
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
        ·exact FQ.f17 frk14 3 ⟨bad,h1,h11.2,h15.1,h19,h20.2,h22.2,h25,h28,h31,h6,h8,h9,hh0,hh2,hh5,hh6,trivial⟩
        ·exact FQ.f17 frk14 4 ⟨bad,h0,h1,h11.1,h15.1,h19,h20.2,h22.2,h25,h28,h31,h5,h9,hh0,hh2,hh5,hh6,trivial⟩
       ·rcases h21 with h21|h21
        ·rcases h26 with h26|h26
         ·exact FQ.f17 frk14 5 ⟨bad,h0,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,h31,h6,hh0,hh1,hh2,hh5,trivial⟩
         ·exact FQ.f16 frk13 2 ⟨bad,h0,h1,h15.2,h19,h21,h22.2,h26.1,h26.2,h28,h31,h4,h6,hh0,hh2,hh5,trivial⟩
        ·rcases h26 with h26|h26
         ·exact FQ.f14 frk11 2 ⟨bad,h0,h1,h11.1,h21,h22.2,h25,h26,h28,h31,h7,h9,hh0,hh1,hh2,trivial⟩
         ·exact FQ.f13 frk10 2 ⟨bad,h0,h1,h21,h22.2,h25,h26.1,h28,h31,h4,h6,h9,hh0,hh2,trivial⟩
      ·rcases lt_or_ge ((u-z/2)/4) (0) with hh5|hh5
       ·rcases lt_or_ge r (3) with hh6|hh6
        ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
         ·exact FQ.f8 frk6 0 ⟨h11.2,h15.1,h20.2,h25,h6,hh5,hh7,trivial⟩
         ·rcases h27 with h27|h27|h27
          ·exact FQ.f14 frk11 3 ⟨bad,h0,h1,h11.1,h19,h22.2,h25,h27,h28,h31,h5,h9,hh0,hh2,hh7,trivial⟩
          ·exact FQ.f17 frk14 6 ⟨bad,h0,h1,h11.1,h15.1,h19,h20.2,h22.2,h27,h28,h31,h5,h9,hh0,hh2,hh5,hh7,trivial⟩
          ·exact FQ.f6 frk4 0 ⟨h15.1,h20.2,h27,hh5,hh6,trivial⟩
        ·exact FQ.f13 frk10 3 ⟨bad,h0,h1,h18,h19,h22.2,h28,h31,h4,h6,h9,hh0,hh2,hh6,trivial⟩
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·exact FQ.f4 frk3 0 ⟨h17.2,h20.1,hh5,hh6,trivial⟩
        ·rcases h21 with h21|h21
         ·rcases h26 with h26|h26
          ·exact FQ.f17 frk14 7 ⟨bad,h0,h1,h11.1,h15.2,h19,h21,h22.2,h23,h26,h28,h31,h6,hh0,hh1,hh2,hh5,trivial⟩
          ·exact FQ.f16 frk13 3 ⟨bad,h0,h1,h15.2,h19,h21,h22.2,h26.1,h26.2,h28,h31,h4,h6,hh0,hh2,hh5,trivial⟩
         ·rcases h26 with h26|h26
          ·exact FQ.f14 frk11 4 ⟨bad,h0,h1,h11.1,h21,h22.2,h25,h26,h28,h31,h7,h9,hh0,hh1,hh2,trivial⟩
          ·exact FQ.f16 frk13 4 ⟨bad,h0,h1,h15.2,h16,h21,h22.2,h26.1,h28,h31,h4,h6,h9,hh0,hh2,hh6,trivial⟩
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have fromEx:=credit (by omega)
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ 2+y := by omega
  have h25 : 0 ≤ g-8 := by omega
  have h28 : 0 ≤ r-g := by omega
  have h31 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h33 : 0 ≤ exb := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((19)*k+(19)*r+(-33)*e+(-11)*w+(-9)*g+(61)*i+(-12)*b+(-45)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(16)*y+(3)*exb) := by clear * - bad64;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 3 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 4 ⟨h14.2,h25,hh1,trivial⟩
   ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
    ·exact FQ.f4 frk3 1 ⟨h12.2,h25,h28,h6,hh2,trivial⟩
    ·rcases h31 with h31|h31
     ·rcases lt_or_ge k (7) with hh5|hh5
      ·exact FQ.f14 frk11 5 ⟨bad,h0,h1,h12.1,h20,h21,h28,h33,h4,h6,h9,hh0,hh1,hh2,hh5,trivial⟩
      ·exact FQ.f13 frk10 4 ⟨bad,h0,h1,h20,h21,h28,h31,h33,h4,h6,h9,hh0,hh1,hh5,trivial⟩
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·exact FQ.f16 frk13 5 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h21,h31.2,h33,h4,h6,h9,hh0,hh1,hh2,hh5,trivial⟩
      ·exact FQ.f15 frk12 0 ⟨bad,h0,h1,h13.1,h14.2,h15.2,h20,h21,h28,h31.2,h33,h4,h6,h9,hh0,hh5,trivial⟩
 ·have fromEx:=credit (by omega)
  have hn:=hnu un np
  rw[if_pos (by omega : 0<g)]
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
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h25 : 0 ≤ y+2-n := by omega
  have h26 : 0 ≤ 3-n ∨ 0 ≤ y-3 := by omega
  have h27 : 0 ≤ g-8 := by omega
  have h29 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h30 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h33 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h34 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h35 : 0 ≤ r+i-g+2*D := by omega
  have h36 : 0 ≤ exb := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((19)*k+(19)*r+(-33)*e+(-11)*w+(-9)*g+(61)*i+(-12)*b+(-45)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(16)*y+(3)*exb) := by clear * - bad64;omega
  rcases h34 with h34|h34
  ·exact FQ.f15 frk12 1 ⟨bad,h0,h1,h10,h14.2,h15.2,h25,h27,h30.2,h34,h35,h36,h6,h7,h8,h9,trivial⟩
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·exact FQ.f2 frk1 5 ⟨h10,h15.2,hh1,trivial⟩
   ·rcases lt_or_ge (g/16) (0) with hh3|hh3
    ·exact FQ.f2 frk1 6 ⟨h14.2,h27,hh3,trivial⟩
    ·rcases lt_or_ge ((r-e)/2) (0) with hh4|hh4
     ·exact FQ.f3 frk2 2 ⟨h12.2,h6,h7,hh4,trivial⟩
     ·rcases h26 with h26|h26
      ·rcases lt_or_ge ((r-e)/2) (2) with hh6|hh6
       ·exact FQ.f15 frk12 2 ⟨bad,h1,h12.2,h25,h26,h27,h30.2,h34,h35,h36,h4,h6,h9,hh1,hh3,hh6,trivial⟩
       ·exact FQ.f15 frk12 3 ⟨bad,h0,h1,h12.1,h25,h27,h30.2,h34,h35,h36,h4,h6,h9,hh1,hh3,hh6,trivial⟩
      ·rcases lt_or_ge D (4) with hh7|hh7
       ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
        ·exact FQ.f14 frk11 6 ⟨bad,h1,h12.2,h26,h27,h30.2,h35,h36,h4,h6,h9,hh1,hh3,hh7,hh8,trivial⟩
        ·exact FQ.f14 frk11 7 ⟨bad,h0,h1,h12.1,h26,h30.2,h35,h36,h4,h6,h9,hh1,hh3,hh7,hh8,trivial⟩
       ·rcases lt_or_ge i (1) with hh8|hh8
        ·rcases lt_or_ge k (3) with hh9|hh9
         ·rcases lt_or_ge r (1) with hh10|hh10
          ·rcases lt_or_ge g (9) with hh11|hh11
           ·rcases h29 with h29|h29
            ·exact FQ.f14 frk11 8 ⟨bad,h0,h1,h12.1,h26,h29,h30.2,h35,h36,h9,hh1,hh10,hh11,hh3,hh4,trivial⟩
            ·exact FQ.f3 frk2 3 ⟨h12.1,h29,hh10,hh4,trivial⟩
           ·rcases lt_or_ge (g/8) (2) with hh12|hh12
            ·exact FQ.f2 frk1 7 ⟨h13.2,hh11,hh12,trivial⟩
            ·rcases h29 with h29|h29
             ·exact FQ.f16 frk13 6 ⟨bad,h0,h1,h12.1,h13.1,h14.2,h25,h29,h30.2,h34,h35,h36,h9,hh1,hh10,hh12,hh4,trivial⟩
             ·exact FQ.f3 frk2 4 ⟨h12.1,h29,hh10,hh4,trivial⟩
          ·rcases lt_or_ge k (1) with hh11|hh11
           ·exact FQ.f6 frk4 1 ⟨h2,h3,h30.1,h9,hh10,hh11,hh8,trivial⟩
           ·rcases h33 with h33|h33
            ·rcases lt_or_ge g (9) with hh13|hh13
             ·exact FQ.f13 frk10 5 ⟨bad,h0,h1,h26,h30.2,h33,h36,h6,hh1,hh10,hh11,hh13,hh3,hh7,trivial⟩
             ·rcases lt_or_ge (g/8) (2) with hh14|hh14
              ·exact FQ.f2 frk1 8 ⟨h13.2,hh13,hh14,trivial⟩
              ·rcases lt_or_ge D (8) with hh15|hh15
               ·exact FQ.f15 frk12 4 ⟨bad,h0,h1,h13.1,h14.2,h25,h30.2,h33,h34,h35,h36,h6,hh1,hh11,hh14,hh15,trivial⟩
               ·exact FQ.f14 frk11 9 ⟨bad,h0,h1,h14.2,h25,h30.2,h33,h34,h36,h6,hh1,hh10,hh11,hh15,trivial⟩
            ·rcases lt_or_ge ((r-e)/2) (1) with hh13|hh13
             ·exact FQ.f3 frk2 5 ⟨h12.2,h33,h6,hh13,trivial⟩
             ·rcases lt_or_ge g (11) with hh15|hh15
              ·exact FQ.f14 frk11 10 ⟨bad,h0,h1,h12.1,h26,h30.1,h36,h6,h9,hh1,hh13,hh15,hh3,hh7,hh9,trivial⟩
              ·rcases lt_or_ge (g/8) (2) with hh16|hh16
               ·exact FQ.f2 frk1 9 ⟨h13.2,hh15,hh16,trivial⟩
               ·rcases lt_or_ge D (7) with hh17|hh17
                ·exact FQ.f15 frk12 5 ⟨bad,h0,h1,h13.1,h14.2,h25,h30.1,h34,h35,h36,h6,h9,hh1,hh16,hh17,hh9,trivial⟩
                ·exact FQ.f15 frk12 6 ⟨bad,h0,h1,h12.1,h14.2,h25,h30.1,h34,h36,h6,h9,hh1,hh13,hh17,hh9,trivial⟩
         ·exact FQ.f15 frk12 7 ⟨bad,h0,h1,h12.1,h25,h26,h30.2,h34,h35,h36,h4,h6,hh1,hh3,hh4,hh9,trivial⟩
        ·rcases lt_or_ge k (0) with hh9|hh9
         ·exact FQ.f15 frk12 8 ⟨bad,h12.1,h2,h25,h26,h3,h30.1,h34,h35,h36,h4,h9,hh1,hh3,hh4,hh9,trivial⟩
         ·exact FQ.f15 frk12 9 ⟨bad,h1,h12.1,h25,h26,h30.2,h34,h35,h36,h4,h6,hh1,hh3,hh4,hh8,hh9,trivial⟩
 ·have fromEx:=credit (by omega)
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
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
  have h32 : 0 ≤ exb := by omega
  have credit67: e≠1 ∨ a≤0 ∨ i≠0 ∨ v≠0 ∨ 1≤exb:=by by_contra! h;exact (not_lt_of_ge (fromEx h.1 h.2.1 h.2.2.1 h.2.2.2.1)) h.2.2.2.2
  have fromE : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ exb-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((19)*k+(19)*r+(-33)*e+(-11)*w+(-9)*g+(61)*i+(-12)*b+(-45)*v+(3)*(2*D)+(2)*(2*(a/2))+(1)*(16*(g/16))+(16)*y+(3)*exb) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·exact FQ.f2 frk1 10 ⟨h14.2,h25,hh0,trivial⟩
  ·rcases lt_or_ge (a/2) (0) with hh1|hh1
   ·exact FQ.f2 frk1 11 ⟨h10,h15.2,hh1,trivial⟩
   ·rcases h23 with h23|h23
    ·rcases lt_or_ge (u/2) (3) with hh3|hh3
     ·rcases lt_or_ge (u/4) (1) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
       ·rcases lt_or_ge i (1) with hh7|hh7
        ·exact FQ.f13 frk10 6 ⟨h10,h11,h12.2,h17.1,h2,h22.2,h25,h28.1,h3,h6,h9,hh4,hh6,hh7,trivial⟩
        ·exact FQ.f17 frk14 8 ⟨bad,h10,h11,h17.1,h2,h20,h21,h22.2,h25,h28.1,h3,h32,h6,h9,hh0,hh1,hh4,hh7,trivial⟩
       ·exact FQ.f18 frk15 0 ⟨bad,h0,h1,h10,h11,h12.1,h17.1,h20,h21,h22.2,h28.1,h3,h32,h6,h9,hh0,hh1,hh4,hh6,trivial⟩
      ·rcases h24 with h24|h24|h24|h24|h24
       ·rcases lt_or_ge r (6) with hh7|hh7
        ·exact FQ.f17 frk14 9 ⟨bad,h10,h11,h17.1,h19.2,h20,h24,h25,h28.1,h29,h3,h32,h6,h9,hh0,hh1,hh3,hh7,trivial⟩
        ·rcases lt_or_ge ((r-e)/2) (3) with hh8|hh8
         ·exact FQ.f3 frk2 6 ⟨h12.2,h6,hh7,hh8,trivial⟩
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·exact FQ.f15 frk12 10 ⟨bad,h0,h1,h12.1,h13.2,h20,h24,h29,h32,h4,h6,h9,hh0,hh1,hh8,hh9,trivial⟩
          ·exact FQ.f18 frk15 1 ⟨bad,h0,h10,h11,h13.1,h14.2,h17.1,h19.2,h2,h20,h24,h28.1,h3,h32,h6,h9,hh1,hh3,hh9,trivial⟩
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·exact FQ.f2 frk1 12 ⟨h13.2,h24,hh6,trivial⟩
        ·exact FQ.f18 frk15 2 ⟨bad,h0,h10,h11,h13.1,h14.2,h17.1,h19.2,h2,h20,h21,h28.1,h3,h32,h6,h9,hh1,hh3,hh6,trivial⟩
       ·exact FQ.f2 frk1 13 ⟨h23,h24,hh4,trivial⟩
       ·exact FQ.f3 frk2 7 ⟨h19.2,h24,hh3,hh4,trivial⟩
       ·exact FQ.f2 frk1 14 ⟨h23,h24,trivial⟩
     ·rcases lt_or_ge r (6) with hh5|hh5
      ·exact FQ.f17 frk14 10 ⟨bad,h1,h10,h17.2,h18,h19.1,h21,h25,h26.2,h28.1,h29,h3,h32,h6,hh0,hh1,hh3,hh5,trivial⟩
      ·rcases lt_or_ge k (7) with hh6|hh6
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·rcases h31 with h31|h31
         ·exact FQ.f18 frk15 3 ⟨bad,h1,h13.2,h15.2,h17.2,h18,h19.1,h21,h26.2,h28.2,h30,h31,h32,h6,hh0,hh3,hh5,hh6,hh7,trivial⟩
         ·exact FQ.f9 frk7 0 ⟨h13.2,h17.2,h19.1,h26.2,h28.2,h31.2,hh3,hh5,hh6,hh7,trivial⟩
        ·exact FQ.f15 frk12 11 ⟨bad,h10,h13.1,h14.2,h2,h20,h21,h28.1,h3,h32,h4,h6,h9,hh1,hh6,hh7,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (3) with hh7|hh7
        ·exact FQ.f3 frk2 8 ⟨h12.2,h6,hh5,hh7,trivial⟩
        ·rcases lt_or_ge k (8) with hh8|hh8
         ·rcases lt_or_ge (g/8) (2) with hh9|hh9
          ·rcases h31 with h31|h31
           ·exact FQ.f19 frk16 0 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h21,h26.2,h28.2,h30,h31,h32,h6,hh0,hh3,hh6,hh7,hh9,trivial⟩
           ·exact FQ.f19 frk16 1 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h19.1,h21,h26.2,h28.2,h29,h31.2,h32,hh0,hh3,hh6,hh7,hh9,trivial⟩
          ·exact FQ.f15 frk12 12 ⟨bad,h10,h13.1,h14.2,h2,h20,h21,h28.1,h3,h32,h4,h6,h9,hh1,hh8,hh9,trivial⟩
         ·rcases lt_or_ge g (10) with hh9|hh9
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·rcases h31 with h31|h31
            ·exact FQ.f19 frk16 2 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h21,h26.2,h28.2,h30,h31,h32,h6,hh0,hh10,hh3,hh7,hh8,trivial⟩
            ·exact FQ.f19 frk16 3 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h19.1,h21,h26.2,h28.2,h29,h31.2,h32,hh0,hh10,hh3,hh7,hh8,trivial⟩
           ·exact FQ.f2 frk1 15 ⟨h13.1,hh10,hh9,trivial⟩
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact FQ.f2 frk1 16 ⟨h13.2,hh10,hh9,trivial⟩
           ·rcases lt_or_ge (g/16) (1) with hh13|hh13
            ·exact FQ.f3 frk2 9 ⟨h13.1,h14.2,hh10,hh13,trivial⟩
            ·rcases lt_or_ge r (11) with hh14|hh14
             ·exact FQ.f7 frk5 0 ⟨h10,h13.1,h28.1,h29,h3,h4,hh10,hh14,trivial⟩
             ·rcases lt_or_ge ((r-e)/2) (6) with hh15|hh15
              ·rcases lt_or_ge (u/2) (5) with hh16|hh16
               ·exact FQ.f19 frk16 4 ⟨bad,h10,h11,h12.2,h13.1,h17.1,h19.2,h2,h20,h21,h28.1,h3,h32,h6,h9,hh1,hh10,hh13,hh15,hh16,trivial⟩
               ·rcases lt_or_ge (u/2) (6) with hh17|hh17
                ·rcases lt_or_ge k (12) with hh18|hh18
                 ·rcases lt_or_ge u (11) with hh19|hh19
                  ·rcases lt_or_ge i (1) with hh20|hh20
                   ·exact FQ.f13 frk10 7 ⟨h10,h11,h12.2,h13.1,h17.1,h2,h28.1,h3,h6,h9,hh10,hh15,hh19,hh20,trivial⟩
                   ·exact FQ.f17 frk14 11 ⟨bad,h1,h10,h11,h17.1,h18,h21,h28.1,h3,h32,h6,h9,hh1,hh13,hh14,hh16,hh19,hh20,trivial⟩
                  ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                   ·rcases lt_or_ge i (1) with hh21|hh21
                    ·exact FQ.f10 frk8 0 ⟨h12.2,h13.2,h17.2,h26.2,h30,hh14,hh15,hh18,hh19,hh20,hh21,trivial⟩
                    ·exact FQ.f15 frk12 13 ⟨bad,h1,h13.2,h15.2,h20,h21,h28.2,h32,h4,h6,h9,hh1,hh13,hh14,hh20,hh21,trivial⟩
                   ·exact FQ.f14 frk11 11 ⟨h10,h11,h12.2,h13.1,h17.1,h19.2,h2,h28.1,h3,h4,h6,h9,hh15,hh17,hh20,trivial⟩
                 ·rcases h31 with h31|h31
                  ·exact FQ.f18 frk15 4 ⟨bad,h0,h1,h10,h11,h12.2,h17.1,h19.2,h20,h21,h28.1,h31,h32,h6,hh1,hh13,hh15,hh17,hh18,trivial⟩
                  ·exact FQ.f11 frk9 0 ⟨h11,h12.2,h13.1,h17.1,h19.2,h28.1,h31.1,h6,hh10,hh15,hh17,hh18,trivial⟩
                ·exact FQ.f18 frk15 5 ⟨bad,h1,h10,h12.2,h17.2,h18,h19.1,h21,h26.2,h28.1,h29,h3,h30,h32,h6,hh1,hh13,hh15,hh17,trivial⟩
              ·rcases lt_or_ge (g/8) (3) with hh17|hh17
               ·exact FQ.f16 frk13 7 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h21,h28.2,h32,h4,h6,h9,hh1,hh13,hh15,hh17,trivial⟩
               ·rcases lt_or_ge ((r-e)/2) (8) with hh18|hh18
                ·exact FQ.f16 frk13 8 ⟨bad,h1,h10,h12.2,h13.1,h20,h21,h28.1,h29,h3,h32,h6,h9,hh1,hh13,hh17,hh18,trivial⟩
                ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                 ·exact FQ.f16 frk13 9 ⟨bad,h0,h1,h10,h12.1,h13.2,h20,h21,h28.1,h29,h32,h6,h9,hh1,hh13,hh18,hh19,trivial⟩
                 ·exact FQ.f15 frk12 14 ⟨bad,h0,h1,h10,h13.1,h14.2,h20,h21,h28.1,h29,h30,h32,h6,h9,hh1,hh19,trivial⟩
    ·rcases lt_or_ge u (6) with hh3|hh3
     ·rcases lt_or_ge (u/4) (2) with hh4|hh4
      ·rcases lt_or_ge r (6) with hh5|hh5
       ·rcases h24 with h24|h24|h24|h24|h24
        ·exact FQ.f16 frk13 10 ⟨bad,h10,h11,h17.1,h2,h20,h24,h25,h28.1,h3,h32,h6,h9,hh0,hh1,hh3,hh5,trivial⟩
        ·exact FQ.f10 frk8 1 ⟨h10,h11,h17.1,h2,h24,h28.1,h3,h4,h9,hh3,hh5,trivial⟩
        ·exact FQ.f10 frk8 2 ⟨h10,h11,h17.1,h2,h24,h25,h28.1,h3,h4,h9,hh5,trivial⟩
        ·rcases lt_or_ge (u/4) (1) with hh7|hh7
         ·exact FQ.f11 frk9 1 ⟨h10,h11,h17.1,h2,h22.2,h25,h28.1,h3,h4,h9,hh5,hh7,trivial⟩
         ·exact FQ.f2 frk1 17 ⟨h24,hh3,hh7,trivial⟩
        ·exact FQ.f11 frk9 2 ⟨h10,h11,h17.1,h2,h24,h25,h28.1,h3,h4,h9,hh4,hh5,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·exact FQ.f3 frk2 10 ⟨h12.2,h6,hh5,hh6,trivial⟩
        ·rcases lt_or_ge k (5) with hh7|hh7
         ·exact FQ.f15 frk12 15 ⟨bad,h10,h12.1,h2,h20,h23,h25,h28.1,h3,h32,h6,h9,hh0,hh1,hh6,hh7,trivial⟩
         ·rcases lt_or_ge (u/2) (2) with hh8|hh8
          ·exact FQ.f17 frk14 12 ⟨bad,h0,h1,h10,h11,h17.1,h19.2,h20,h23,h25,h28.1,h32,h6,h9,hh0,hh1,hh7,hh8,trivial⟩
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·rcases lt_or_ge e (1) with hh10|hh10
            ·exact FQ.f17 frk14 13 ⟨bad,h0,h1,h10,h11,h13.2,h17.1,h20,h23,h28.1,h32,h9,hh0,hh1,hh10,hh3,hh5,hh9,trivial⟩
            ·rcases lt_or_ge k (6) with hh12|hh12
             ·rcases fromE with fromE|fromE|fromE|fromE|fromE
              ·exact FQ.f1 frk0 0 ⟨fromE,hh10,trivial⟩
              ·exact FQ.f11 frk9 3 ⟨fromE,h12.1,h13.2,h17.2,h19.1,h26.2,h28.2,hh10,hh12,hh6,hh8,hh9,trivial⟩
              ·exact FQ.f15 frk12 16 ⟨bad,fromE,h1,h12.1,h13.2,h20,h23,h32,h4,h6,h9,hh0,hh1,hh12,hh6,hh9,trivial⟩
              ·exact FQ.f11 frk9 4 ⟨fromE,h10,h17.2,h19.1,h2,h25,h26.2,h28.1,h4,h9,hh12,hh8,trivial⟩
              ·exact FQ.f18 frk15 6 ⟨bad,fromE,h0,h12.1,h13.2,h17.2,h18,h2,h23,h26.2,h3,h6,h9,hh0,hh1,hh12,hh6,hh8,hh9,trivial⟩
             ·rcases h31 with h31|h31
              ·exact FQ.f18 frk15 7 ⟨bad,h0,h1,h11,h12.1,h13.2,h15.2,h17.1,h20,h23,h28.2,h31,h32,h6,hh0,hh12,hh3,hh6,hh9,trivial⟩
              ·rcases h24 with h24|h24|h24|h24|h24
               ·exact FQ.f18 frk15 8 ⟨bad,h0,h1,h11,h12.1,h13.2,h17.1,h20,h24,h28.1,h31.1,h32,h6,h9,hh0,hh1,hh3,hh6,hh9,trivial⟩
               ·exact FQ.f2 frk1 18 ⟨h13.2,h24,hh9,trivial⟩
               ·exact FQ.f2 frk1 19 ⟨h19.1,h24,hh8,trivial⟩
               ·rcases lt_or_ge (u/4) (1) with hh15|hh15
                ·exact FQ.f3 frk2 11 ⟨h19.1,h22.2,hh15,hh8,trivial⟩
                ·exact FQ.f2 frk1 20 ⟨h24,hh15,hh3,trivial⟩
               ·exact FQ.f18 frk15 9 ⟨bad,h0,h1,h11,h15.2,h17.1,h18,h23,h24,h25,h28.1,h31.1,h32,h6,h9,hh0,hh12,hh4,hh8,trivial⟩
           ·exact FQ.f17 frk14 14 ⟨bad,h0,h10,h11,h13.1,h14.2,h17.1,h2,h20,h23,h28.1,h3,h32,h6,h9,hh1,hh3,hh9,trivial⟩
      ·exact FQ.f2 frk1 21 ⟨h22.1,hh3,hh4,trivial⟩
     ·rcases lt_or_ge (u/2) (3) with hh4|hh4
      ·exact FQ.f2 frk1 22 ⟨h19.2,hh3,hh4,trivial⟩
      ·rcases lt_or_ge (u/4) (2) with hh5|hh5
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·rcases lt_or_ge k (7) with hh7|hh7
         ·exact FQ.f17 frk14 15 ⟨bad,h1,h13.2,h17.2,h18,h23,h26.2,h29,h3,h30,h32,h6,hh0,hh1,hh3,hh4,hh6,hh7,trivial⟩
         ·rcases lt_or_ge r (6) with hh8|hh8
          ·exact FQ.f17 frk14 16 ⟨bad,h1,h10,h17.2,h18,h23,h25,h26.2,h28.1,h29,h30,h32,h6,hh0,hh1,hh4,hh7,hh8,trivial⟩
          ·rcases h31 with h31|h31
           ·exact FQ.f18 frk15 10 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h23,h26.2,h28.2,h30,h31,h32,h6,hh0,hh4,hh6,hh7,hh8,trivial⟩
           ·rcases lt_or_ge ((r-e)/2) (3) with hh10|hh10
            ·exact FQ.f3 frk2 12 ⟨h12.2,h6,hh10,hh8,trivial⟩
            ·exact FQ.f19 frk16 5 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h17.2,h18,h23,h26.2,h28.2,h29,h31.2,h32,hh0,hh10,hh3,hh4,hh6,hh7,trivial⟩
        ·exact FQ.f18 frk15 11 ⟨bad,h0,h10,h11,h13.1,h14.2,h17.1,h2,h20,h22.2,h23,h28.1,h3,h32,h6,h9,hh1,hh5,hh6,trivial⟩
       ·rcases lt_or_ge (u/2) (4) with hh6|hh6
        ·exact FQ.f3 frk2 13 ⟨h19.2,h22.1,hh5,hh6,trivial⟩
        ·rcases lt_or_ge w (15) with hh8|hh8
         ·exact FQ.f17 frk14 17 ⟨bad,h0,h1,h10,h17.2,h18,h19.1,h23,h26.2,h28.1,h29,h30,h32,h6,hh0,hh1,hh6,hh8,trivial⟩
         ·rcases lt_or_ge (g/8) (2) with hh11|hh11
          ·exact FQ.f18 frk15 12 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h23,h26.2,h28.2,h29,h30,h32,h6,h9,hh0,hh11,hh6,hh8,trivial⟩
          ·rcases lt_or_ge r (11) with hh12|hh12
           ·exact FQ.f7 frk5 1 ⟨h10,h13.1,h28.1,h29,h3,h4,hh11,hh12,trivial⟩
           ·rcases lt_or_ge (g/16) (1) with hh13|hh13
            ·exact FQ.f3 frk2 14 ⟨h13.1,h14.2,hh11,hh13,trivial⟩
            ·rcases lt_or_ge k (11) with hh14|hh14
             ·exact FQ.f15 frk12 17 ⟨bad,h10,h13.1,h2,h20,h23,h28.1,h3,h32,h6,h9,hh1,hh11,hh12,hh13,hh14,trivial⟩
             ·rcases lt_or_ge (g/8) (3) with hh15|hh15
              ·rcases lt_or_ge u (11) with hh16|hh16
               ·exact FQ.f17 frk14 18 ⟨bad,h0,h1,h10,h11,h13.1,h17.1,h20,h23,h28.1,h32,h6,h9,hh1,hh11,hh13,hh14,hh16,trivial⟩
               ·exact FQ.f16 frk13 11 ⟨bad,h0,h1,h13.2,h17.2,h20,h23,h26.2,h29,h30,h32,h6,hh1,hh12,hh13,hh15,hh16,trivial⟩
              ·exact FQ.f15 frk12 18 ⟨bad,h0,h1,h10,h13.1,h20,h23,h28.1,h29,h30,h32,h6,h9,hh1,hh13,hh15,trivial⟩
end ProximityPrize.SubmissionBinaryLower.T60
