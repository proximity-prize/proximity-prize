import ProximityPrize.SubmissionBinaryLower.TThird60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 0))) (.v 1))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr6:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 5 (.v 0)) (.mul 3 (.v 1))) (.mul (-3) (.v 2))) (.mul (-2) (.v 3))) (.mul (-3) (.v 4))) (.mul 14 (.v 5))) (.mul (-4) (.v 6))) (.mul (-9) (.v 7))) (.mul 2 (.mul 2 (.v 8)))) (.mul 2 (.mul 16 (.v 9)))))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 10)))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.v 3))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 3)) (.mul 4 (.v 7))) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr21:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 10))))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 11) (.v 12))) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 8)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.v 0) (.v 5))
private noncomputable def fr27:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def fr28:FQ.R:=.lt (.sub (.v 11) (.v 12)) (.k 0)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 11) (.v 12))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 12))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def fr32:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 3) (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.v 6) (.v 5))
private noncomputable def fr36:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def fr37:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.sub (.v 11) (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.v 3) (.v 0))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def fr43:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def fr44:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 8))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 5 (.v 0)) (.mul 3 (.v 1))) (.mul 1 (.v 2))) (.mul (-2) (.v 3))) (.mul (-3) (.v 4))) (.mul 14 (.v 5))) (.mul (-4) (.v 6))) (.mul (-9) (.v 7))) (.mul 2 (.mul 2 (.v 8)))) (.mul 2 (.mul 16 (.v 9)))))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 8))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.v 1)) (.mul 2 (.v 4)))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 9))) (.v 4))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.mul 2 (.v 4)))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 8 (.v 1))))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def fr55:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 8 (.v 1)))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 2))) (.v 0))
private noncomputable def fr58:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.v 3))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 5)) (.v 4)) (.mul 2 (.v 8)))
private noncomputable def fr61:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 11))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 11)) (.v 10)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 8)) (.k 12))
private noncomputable def fr66:FQ.R:=.lt (.v 4) (.k 9)
private noncomputable def fr67:FQ.R:=.le (.k 9) (.v 0)
private noncomputable def fr68:FQ.R:=.lt (.v 8) (.k 2)
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 10))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 10)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr71:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def fr72:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 11)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr73:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr75:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr76:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr78:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def fr79:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def fr80:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr82:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 12))))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 11)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 10)) (.v 1))
private noncomputable def fr86:FQ.R:=.lt (.v 14) (.k 3)
private noncomputable def fr87:FQ.R:=.lt (.v 12) (.k 3)
private noncomputable def fr88:FQ.R:=.lt (.v 3) (.k 9)
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.mul 4 (.v 1))) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr90:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def fr91:FQ.R:=.le (.k 9) (.v 3)
private noncomputable def fr92:FQ.R:=.lt (.v 2) (.k 5)
private noncomputable def fr93:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 11))))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 12)) (.v 10)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def fr96:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def fr97:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def fr98:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 12)) (.v 11)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def fr101:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def fr102:FQ.R:=.lt (.v 12) (.k 5)
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.v 5)) (.v 0)) (.v 6)))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 4 (.v 8))) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr107:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def fr108:FQ.R:=.lt (.v 5) (.k 6)
private noncomputable def fr109:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def fr110:FQ.R:=.le (.k 5) (.v 3)
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 11)))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 12))))
private noncomputable def fr113:FQ.R:=.le (.k 3) (.v 11)
private noncomputable def fr114:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def fr115:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr116:FQ.R:=.le (.k 6) (.v 0)
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 12)))
private noncomputable def fr118:FQ.R:=.lt (.v 0) (.k 7)
private noncomputable def fr119:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def fr120:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 10))))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 11)) (.v 12)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul 2 (.v 13)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 1)) (.v 5)) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 5))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr127:FQ.R:=.le (.k 3) (.v 13)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 11)))
private noncomputable def fr129:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def fr130:FQ.R:=.le (.k 7) (.v 0)
private noncomputable def fr131:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def fr132:FQ.R:=.le (.k 6) (.v 1)
private noncomputable def fr133:FQ.R:=.lt (.v 12) (.k 7)
private noncomputable def fr134:FQ.R:=.lt (.v 13) (.k 7)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 10)) (.v 11)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr137:FQ.R:=.le (.k 7) (.v 10)
private noncomputable def fr138:FQ.R:=.lt (.v 4) (.k 10)
private noncomputable def fr139:FQ.R:=.le (.k 10) (.v 0)
private noncomputable def fr140:FQ.R:=.lt (.v 1) (.k 14)
private noncomputable def fr141:FQ.R:=.le (.k 14) (.v 1)
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 0))
private noncomputable def fr143:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 87 (.v 0)) (.mul 22 (.v 1))) (.mul (-45) (.v 2))) (.mul (-37) (.v 3))) (.mul (-24) (.v 4))) (.mul 218 (.v 5))) (.mul (-76) (.v 6))) (.mul (-124) (.v 7))) (.mul 16 (.mul 2 (.v 8)))) (.mul 10 (.mul 2 (.v 9)))) (.mul 12 (.mul 16 (.v 10)))))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.v 11) (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr146:FQ.R:=.lt (.v 13) (.k 0)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 12) (.v 13))) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr149:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def fr150:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr151:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr153:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 1))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 1)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.add (.v 5) (.v 7))
private noncomputable def fr159:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def fr160:FQ.R:=.lt (.sub (.v 3) (.v 4)) (.k 0)
private noncomputable def fr161:FQ.R:=.lt (.sub (.v 11) (.v 12)) (.neg (.k 1))
private noncomputable def fr162:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def fr163:FQ.R:=.le (.neg (.k 1)) (.sub (.v 12) (.v 13))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 13))
private noncomputable def fr165:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.sub (.v 0) (.v 1))) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.v 4) (.v 2))
private noncomputable def fr169:FQ.R:=.lt (.sub (.v 0) (.v 1)) (.neg (.k 1))
private noncomputable def fr170:FQ.R:=.lt (.v 3) (.k 4)
private noncomputable def fr171:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def fr172:FQ.R:=.lt (.v 1) (.k 4)
private noncomputable def fr173:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def fr174:FQ.R:=.le (.k 4) (.v 1)
private noncomputable def fr175:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.mul 2 (.sub (.v 3) (.v 4))) (.v 5)) (.v 0)) (.v 6)))
private noncomputable def fr176:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def fr177:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def fr178:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 4))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 87 (.v 0)) (.mul 22 (.v 1))) (.mul (-45) (.v 2))) (.mul (-37) (.v 3))) (.mul (-24) (.v 4))) (.mul 218 (.v 5))) (.mul (-76) (.v 6))) (.mul (-124) (.v 7))) (.mul 16 (.mul 2 (.v 8)))) (.mul 10 (.mul 2 (.v 9)))) (.mul 12 (.mul 16 (.v 10)))) (.mul 18 (.v 11))))
private noncomputable def fr180:FQ.R:=.lt (.v 3) (.k 6)
private noncomputable def fr181:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr183:FQ.R:=.le (.k 6) (.v 3)
private noncomputable def fr184:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 8))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 3))
private noncomputable def fr187:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def fr188:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 12)))
private noncomputable def fr189:FQ.R:=.le (.k 4) (.v 12)
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr191:FQ.R:=.lt (.v 13) (.k 1)
private noncomputable def fr192:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.v 14)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr194:FQ.R:=.le (.k 1) (.v 13)
private noncomputable def fr195:FQ.R:=.lt (.v 0) (.k 4)
private noncomputable def fr196:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr197:FQ.R:=.lt (.v 3) (.k 8)
private noncomputable def fr198:FQ.R:=.le (.k 4) (.v 0)
private noncomputable def fr199:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def fr200:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 13))))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr202:FQ.R:=.le (.k 8) (.v 3)
private noncomputable def fr203:FQ.R:=.lt (.v 14) (.k 2)
private noncomputable def fr204:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 13)))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.add (.k 15) (.mul 16 (.v 10))) (.v 4))
private noncomputable def fr206:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def fr207:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 15)) (.v 0)) (.v 1)) (.v 3)))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr210:FQ.R:=.le (.k 1) (.v 16)
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 17)) (.v 1))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr213:FQ.R:=.le (.k 2) (.v 14)
private noncomputable def fr214:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13))))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr217:FQ.R:=.lt (.v 13) (.k 5)
private noncomputable def fr218:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 13)))
private noncomputable def fr219:FQ.R:=.le (.k 5) (.v 13)
private noncomputable def fr220:FQ.R:=.lt (.v 13) (.k 4)
private noncomputable def fr221:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def fr222:FQ.R:=.le (.k 4) (.v 13)
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 2))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.add (.sub (.v 4) (.v 5)) (.v 6))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 2)) (.v 0)) (.mul 2 (.v 3))) (.v 6)) (.v 5))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 7))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 6)) (.mul 4 (.v 7))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr228:FQ.R:=.lt (.v 8) (.k 4)
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 14))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 14)) (.v 12)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 8)) (.k 4))
private noncomputable def fr232:FQ.R:=.lt (.v 13) (.k 3)
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 13))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 2 (.v 13)) (.v 12)) (.mul 2 (.v 4))) (.v 3)) (.v 1))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 0)) (.k 12))
private noncomputable def fr236:FQ.R:=.lt (.v 8) (.k 11)
private noncomputable def fr237:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def fr238:FQ.R:=.le (.k 4) (.v 3)
private noncomputable def fr239:FQ.R:=.le (.k 11) (.v 8)
private noncomputable def fr240:FQ.R:=.lt (.v 12) (.k 4)
private noncomputable def fr241:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def fr242:FQ.R:=.lt (.v 12) (.k 6)
private noncomputable def fr243:FQ.R:=.lt (.v 8) (.k 23)
private noncomputable def fr244:FQ.R:=.le (.k 6) (.v 12)
private noncomputable def fr245:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr246:FQ.R:=.le (.k 23) (.v 8)
private noncomputable def fr247:FQ.R:=.le (.k 4) (.v 8)
private noncomputable def fr248:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def fr249:FQ.R:=.le (.k 0) (.add (.sub (.v 3) (.v 4)) (.v 5))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 4) (.v 7)) (.v 0)) (.mul 2 (.v 8)))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 7))) (.v 2))
private noncomputable def fr252:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def fr253:FQ.R:=.lt (.v 13) (.k 6)
private noncomputable def fr254:FQ.R:=.lt (.v 4) (.k 31)
private noncomputable def fr255:FQ.R:=.le (.k 31) (.v 0)
private noncomputable def fr256:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 12)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr257:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 0))
private noncomputable def fr258:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 13)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 9))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 12))
private noncomputable def fr261:FQ.R:=.le (.k 9) (.v 4)
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 16))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 16)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr267:FQ.R:=.lt (.v 1) (.k 5)
private noncomputable def fr268:FQ.R:=.le (.k 5) (.v 1)
private noncomputable def fr269:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 8 (.v 4)))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 5))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul 4 (.v 5)) (.mul 2 (.v 3))) (.v 0)) (.v 7))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 6))
private noncomputable def fr273:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def fr274:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr275:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 12)) (.v 1))
private noncomputable def fr277:FQ.R:=.lt (.v 14) (.k 6)
private noncomputable def fr278:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 14)))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 13)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr280:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr281:FQ.R:=.lt (.v 15) (.k 5)
private noncomputable def fr282:FQ.R:=.lt (.v 1) (.k 7)
private noncomputable def fr283:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 4))) (.v 0)) (.v 1))
private noncomputable def fr285:FQ.R:=.lt (.v 5) (.k 9)
private noncomputable def fr286:FQ.R:=.lt (.v 1) (.k 9)
private noncomputable def fr287:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 8 (.v 14))))
private noncomputable def fr288:FQ.R:=.le (.k 9) (.v 1)
private noncomputable def fr289:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 14))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 15)) (.v 12)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 14)) (.v 1)))
private noncomputable def fr294:FQ.R:=.lt (.v 15) (.k 2)
private noncomputable def fr295:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.sub (.mul 2 (.v 0)) (.v 1)) (.v 2)) (.v 3)) (.v 4)))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.neg (.sub (.v 1) (.mul 8 (.v 2))))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 0)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 1))) (.v 9)) (.v 5)))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 6)) (.mul 4 (.v 10))) (.mul 3 (.v 11))) (.v 8))
private noncomputable def fr305:FQ.R:=.le (.k 9) (.v 6)
private noncomputable def fr306:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def fr307:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 0)) (.v 5)) (.v 1)) (.v 6))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 4)) (.mul 2 (.v 7)))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 4 (.v 9))) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr312:FQ.R:=.le (.k 7) (.v 1)
private noncomputable def fr313:FQ.R:=.lt (.v 3) (.k 10)
private noncomputable def fr314:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr315:FQ.R:=.le (.k 10) (.v 3)
private noncomputable def fr316:FQ.R:=.lt (.v 16) (.k 2)
private noncomputable def fr317:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.v 13) (.mul 2 (.v 15)))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 16)) (.v 1)))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr321:FQ.R:=.lt (.v 3) (.k 11)
private noncomputable def fr322:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr323:FQ.R:=.lt (.v 14) (.k 5)
private noncomputable def fr324:FQ.R:=.le (.k 5) (.v 14)
private noncomputable def fr325:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 13))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 13)) (.v 1))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private noncomputable def fr328:FQ.R:=.le (.k 11) (.v 3)
private noncomputable def fr329:FQ.R:=.lt (.v 2) (.k 6)
private noncomputable def fr330:FQ.R:=.lt (.v 0) (.k 6)
private noncomputable def fr331:FQ.R:=.lt (.v 15) (.k 6)
private noncomputable def fr332:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 1))) (.v 7)) (.v 5)))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr334:FQ.R:=.le (.k 11) (.v 6)
private noncomputable def fr335:FQ.R:=.le (.k 6) (.v 4)
private noncomputable def fr336:FQ.R:=.lt (.v 0) (.k 9)
private noncomputable def fr337:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 8 (.v 14)))
private noncomputable def fr338:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def fr339:FQ.R:=.le (.k 6) (.v 13)
private noncomputable def fr340:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr341:FQ.R:=.lt (.v 3) (.k 12)
private noncomputable def fr342:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.v 13)) (.v 1)))
private noncomputable def fr343:FQ.R:=.le (.k 6) (.v 14)
private noncomputable def fr344:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr345:FQ.R:=.le (.k 12) (.v 3)
private noncomputable def frc0:List FQ.C:=[⟨[fr196,fr165],[1,1]⟩,⟨[fr235,fr195],[1,2]⟩,⟨[fr257,fr198],[1,1]⟩,⟨[fr235,fr195],[1,2]⟩,⟨[fr257,fr198],[1,1]⟩,⟨[fr257,fr198],[1,1]⟩,⟨[fr308,fr153],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr4,fr5,fr6],[1,1,16]⟩,⟨[fr4,fr44,fr6],[1,1,16]⟩,⟨[fr4,fr44,fr6],[1,1,16]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr67,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr67,fr55],[1,1,8]⟩,⟨[fr4,fr44,fr6],[1,1,16]⟩,⟨[fr53,fr139,fr55],[1,1,8]⟩,⟨[fr2,fr142,fr143],[1,1,2]⟩,⟨[fr4,fr5,fr6],[1,1,16]⟩,⟨[fr152,fr153,fr19],[1,2,1]⟩,⟨[fr152,fr153,fr19],[1,2,1]⟩,⟨[fr2,fr142,fr143],[1,1,2]⟩,⟨[fr4,fr44,fr6],[1,1,16]⟩,⟨[fr184,fr2,fr143],[1,1,2]⟩,⟨[fr184,fr80,fr206],[1,1,2]⟩,⟨[fr2,fr142,fr143],[1,1,2]⟩,⟨[fr184,fr2,fr143],[1,1,2]⟩,⟨[fr4,fr44,fr6],[1,1,16]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr67,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr139,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr255,fr172],[1,1,8]⟩,⟨[fr53,fr139,fr55],[1,1,8]⟩,⟨[fr53,fr255,fr172],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr67,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr139,fr55],[1,1,8]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr53,fr54,fr55],[1,1,8]⟩,⟨[fr53,fr255,fr172],[1,1,8]⟩,⟨[fr53,fr139,fr55],[1,1,8]⟩,⟨[fr53,fr255,fr172],[1,1,8]⟩,⟨[fr2,fr142,fr143],[1,1,2]⟩,⟨[fr4,fr44,fr6],[1,1,16]⟩,⟨[fr184,fr116,fr338],[1,1,2]⟩]
private theorem frk2:FQ.allOk 2 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr2,fr3],[1,1,1,2]⟩,⟨[fr0,fr40,fr1,fr36],[1,1,1,2]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr0,fr1,fr2,fr3],[1,1,1,2]⟩,⟨[fr0,fr1,fr2,fr3],[1,1,1,2]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr0,fr40,fr1,fr36],[1,1,1,2]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr36,fr58],[1,1,16,8]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩]
private theorem frk3:FQ.allOk 3 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr0,fr40,fr1,fr36],[1,1,1,2]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr56,fr57,fr174,fr221],[1,1,8,16]⟩,⟨[fr0,fr1,fr116,fr273],[1,1,1,2]⟩,⟨[fr0,fr1,fr116,fr273],[1,1,1,2]⟩,⟨[fr56,fr57,fr58,fr36],[1,1,8,16]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr185,fr186,fr1,fr187],[1,1,1,1,2]⟩]
private theorem frk5:FQ.allOk 4 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr5,fr89,fr90,fr91,fr92],[1,4,1,3,1,2]⟩,⟨[fr155,fr157,fr166],[1,1,2]⟩,⟨[fr167,fr168,fr169,fr170],[1,1,2,1]⟩,⟨[fr155,fr157,fr166],[1,1,2]⟩,⟨[fr295,fr296,fr66,fr91,fr92,fr80],[1,1,1,1,1,2]⟩,⟨[fr2,fr5,fr89,fr328,fr329,fr90],[1,4,1,1,2,3]⟩]
private theorem frk6:FQ.allOk 5 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr155,fr156,fr157,fr8],[1,2,1,4]⟩,⟨[fr2,fr283,fr46,fr284,fr15,fr285,fr170],[1,1,2,1,1,1,2]⟩]
private theorem frk7:FQ.allOk 6 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr33,fr35,fr1,fr160,fr36],[1,1,1,1,2,2]⟩,⟨[fr0,fr33,fr35,fr1,fr36,fr160],[1,1,1,1,2,2]⟩]
private theorem frk8:FQ.allOk 7 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr33,fr34,fr35,fr1,fr36,fr37],[1,1,2,1,1,2,4]⟩,⟨[fr0,fr33,fr77,fr1,fr158,fr159,fr160,fr36],[1,1,1,1,1,1,2,2]⟩,⟨[fr0,fr269,fr270,fr77,fr271,fr272,fr1,fr273,fr274],[1,2,4,1,1,1,1,2,16]⟩,⟨[fr2,fr299,fr300,fr332,fr333,fr180,fr334,fr335,fr221],[1,2,1,1,1,2,2,1,16]⟩]
private theorem frk9:FQ.allOk 8 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr2,fr5,fr223,fr185,fr224,fr49,fr225,fr226,fr227,fr90],[1,2,2,2,1,14,1,6,2,5]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr236,fr252],[1,1,1,4,1,1,4,3,2,8]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr132,fr243],[1,1,1,4,1,1,4,3,8,2]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr236,fr252],[1,1,1,4,1,1,4,3,2,8]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr132,fr243],[1,1,1,4,1,1,4,3,8,2]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr236,fr252],[1,1,1,4,1,1,4,3,2,8]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr132,fr243],[1,1,1,4,1,1,4,3,8,2]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr236,fr252],[1,1,1,4,1,1,4,3,2,8]⟩,⟨[fr56,fr50,fr249,fr77,fr250,fr251,fr159,fr241,fr132,fr243],[1,1,1,4,1,1,4,3,8,2]⟩]
private theorem frk10:FQ.allOk 9 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr7,fr8,fr9,fr11,fr19,fr20,fr14,fr15,fr16,fr18,fr21],[4,22,7,12,20,7,8,12,9,128,6]⟩,⟨[fr45,fr8,fr9,fr31,fr46,fr47,fr48,fr49,fr50,fr16,fr18],[2,10,3,8,1,5,1,2,2,5,64]⟩,⟨[fr45,fr8,fr9,fr51,fr31,fr46,fr52,fr42,fr50,fr26,fr16],[1,3,2,2,4,5,3,1,1,1,2]⟩,⟨[fr45,fr8,fr9,fr51,fr59,fr60,fr50,fr5,fr26,fr16,fr61],[4,13,7,4,1,8,4,5,1,9,64]⟩,⟨[fr45,fr8,fr9,fr65,fr59,fr50,fr5,fr26,fr16,fr18,fr66],[4,21,7,8,1,4,13,1,9,128,12]⟩,⟨[fr45,fr8,fr9,fr51,fr59,fr60,fr50,fr5,fr26,fr16,fr61],[4,13,7,4,1,8,4,5,1,9,64]⟩,⟨[fr45,fr8,fr9,fr51,fr59,fr60,fr50,fr5,fr26,fr16,fr61],[4,13,7,4,1,8,4,5,1,9,64]⟩,⟨[fr45,fr8,fr9,fr46,fr59,fr49,fr60,fr50,fr16,fr18,fr68],[3,6,5,1,1,1,10,3,7,96,8]⟩,⟨[fr45,fr8,fr9,fr65,fr59,fr50,fr5,fr26,fr16,fr18,fr66],[4,21,7,8,1,4,13,1,9,128,12]⟩,⟨[fr45,fr8,fr9,fr51,fr59,fr60,fr50,fr5,fr26,fr16,fr61],[4,13,7,4,1,8,4,5,1,9,64]⟩,⟨[fr103,fr104,fr49,fr11,fr105,fr5,fr106,fr107,fr108,fr109,fr110],[1,1,1,1,4,1,1,2,3,3,2]⟩,⟨[fr103,fr175,fr49,fr105,fr106,fr50,fr176,fr177,fr109,fr178],[1,1,1,4,1,2,3,1,3,2]⟩]
private theorem frk11:FQ.allOk 10 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18],[2,9,5,5,6,5,6,4,1,3,10,64]⟩,⟨[fr7,fr8,fr9,fr10,fr31,fr11,fr24,fr26,fr16,fr18,fr32],[4,20,7,12,16,12,1,2,9,128,24]⟩,⟨[fr7,fr8,fr9,fr10,fr31,fr11,fr41,fr26,fr16,fr18,fr32],[4,21,7,12,16,12,1,1,9,128,24]⟩,⟨[fr7,fr8,fr9,fr10,fr31,fr11,fr12,fr42,fr15,fr17,fr18,fr43],[1,17,4,1,4,3,2,9,2,2,32,5]⟩,⟨[fr45,fr8,fr9,fr69,fr46,fr13,fr59,fr70,fr60,fr50,fr18,fr71],[1,2,4,24,11,9,5,6,2,1,32,7]⟩,⟨[fr45,fr77,fr69,fr63,fr49,fr70,fr50,fr16,fr18,fr75,fr78,fr79],[6,1,36,9,46,9,6,25,192,24,22,11]⟩,⟨[fr45,fr8,fr9,fr69,fr63,fr70,fr50,fr16,fr18,fr75,fr78,fr80],[4,16,7,24,6,6,4,9,128,16,7,8]⟩,⟨[fr45,fr8,fr9,fr17,fr31,fr46,fr85,fr49,fr50,fr16,fr18,fr88],[2,10,3,6,8,6,6,2,2,5,64,5]⟩,⟨[fr45,fr9,fr17,fr31,fr46,fr85,fr125,fr49,fr50,fr18,fr130,fr131],[1,4,8,4,13,8,10,31,1,32,5,25]⟩,⟨[fr45,fr8,fr9,fr120,fr31,fr74,fr125,fr42,fr16,fr18,fr130,fr73],[2,17,7,6,8,2,3,2,1,64,8,48]⟩,⟨[fr45,fr8,fr9,fr17,fr31,fr85,fr126,fr49,fr50,fr16,fr140,fr61],[6,20,9,13,24,13,2,6,10,15,3,192]⟩,⟨[fr45,fr8,fr9,fr17,fr51,fr31,fr85,fr49,fr50,fr16,fr141],[2,10,3,1,4,8,1,2,2,5,5]⟩,⟨[fr144,fr8,fr9,fr11,fr12,fr14,fr5,fr26,fr16,fr18,fr17,fr36],[1,49,45,24,22,16,16,9,31,20,192,45]⟩,⟨[fr144,fr8,fr9,fr11,fr12,fr14,fr5,fr26,fr16,fr18,fr17,fr36],[1,49,45,24,22,16,16,9,31,20,192,45]⟩,⟨[fr144,fr8,fr9,fr31,fr11,fr49,fr15,fr26,fr16,fr18,fr17,fr174],[1,55,39,32,24,24,45,13,37,20,192,22]⟩,⟨[fr144,fr8,fr9,fr11,fr41,fr25,fr5,fr26,fr16,fr18,fr17,fr36],[1,49,45,24,10,16,6,31,31,20,192,45]⟩,⟨[fr2,fr283,fr309,fr310,fr105,fr18,fr15,fr311,fr305,fr27,fr170,fr307],[2,2,2,4,1,4,2,1,3,3,4,8]⟩]
private theorem frk12:FQ.allOk 11 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr45,fr8,fr9,fr17,fr62,fr46,fr63,fr49,fr64,fr60,fr50,fr16,fr18],[5,14,7,4,8,3,1,7,4,10,5,13,160]⟩,⟨[fr45,fr9,fr22,fr62,fr46,fr59,fr72,fr60,fr42,fr15,fr18,fr71,fr73],[1,4,11,68,33,5,17,2,9,10,32,7,22]⟩,⟨[fr45,fr8,fr9,fr10,fr62,fr74,fr59,fr72,fr16,fr18,fr75,fr71,fr76],[4,16,7,8,24,12,2,6,9,128,16,1,16]⟩,⟨[fr45,fr17,fr128,fr51,fr77,fr31,fr85,fr49,fr42,fr50,fr16,fr118,fr129],[1,3,5,2,1,4,3,12,1,1,5,5,40]⟩,⟨[fr45,fr8,fr9,fr135,fr31,fr136,fr125,fr126,fr50,fr16,fr18,fr137,fr138],[16,51,61,74,64,74,33,14,44,3,512,148,104]⟩,⟨[fr144,fr9,fr111,fr11,fr12,fr14,fr49,fr15,fr16,fr18,fr17,fr81,fr151],[2,81,41,48,35,32,36,49,71,40,384,82,107]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr12,fr14,fr154,fr15,fr16,fr17,fr81,fr61],[1,49,45,16,24,31,16,9,29,31,192,32,20]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr14,fr105,fr49,fr15,fr16,fr17,fr81,fr61],[3,178,104,79,72,13,70,124,56,124,576,158,60]⟩,⟨[fr144,fr9,fr111,fr11,fr24,fr25,fr15,fr26,fr16,fr18,fr17,fr81,fr115],[1,45,6,24,10,16,39,41,31,20,192,12,39]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr24,fr25,fr15,fr16,fr18,fr17,fr81,fr165],[1,80,45,6,24,10,16,39,31,20,192,12,41]⟩,⟨[fr144,fr9,fr111,fr11,fr12,fr14,fr49,fr15,fr16,fr18,fr17,fr81,fr151],[2,81,41,48,35,32,36,49,71,40,384,82,107]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr12,fr14,fr154,fr15,fr16,fr17,fr81,fr61],[1,49,45,16,24,31,16,9,29,31,192,32,20]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr14,fr105,fr49,fr15,fr16,fr17,fr81,fr61],[3,178,104,79,72,13,70,124,56,124,576,158,60]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr12,fr25,fr154,fr15,fr16,fr18,fr17,fr81],[1,49,45,16,24,31,16,41,29,31,20,192,32]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr105,fr49,fr15,fr26,fr16,fr18,fr17,fr162],[1,55,39,22,24,32,24,23,13,37,20,192,44]⟩,⟨[fr144,fr9,fr111,fr11,fr41,fr105,fr49,fr15,fr16,fr18,fr17,fr81,fr115],[3,104,66,72,13,96,124,69,124,60,576,132,178]⟩,⟨[fr144,fr8,fr9,fr111,fr11,fr25,fr105,fr15,fr16,fr18,fr17,fr81,fr165],[1,80,45,16,24,6,20,29,31,20,192,32,31]⟩,⟨[fr179,fr8,fr9,fr31,fr46,fr48,fr81,fr49,fr15,fr16,fr18,fr17,fr180],[2,110,65,64,40,44,36,100,90,87,40,384,31]⟩,⟨[fr179,fr9,fr31,fr47,fr48,fr81,fr49,fr151,fr15,fr16,fr18,fr17,fr198],[1,37,32,20,2,18,32,64,45,39,20,192,9]⟩,⟨[fr179,fr8,fr9,fr31,fr46,fr52,fr81,fr49,fr15,fr26,fr16,fr18,fr17],[1,33,39,32,20,22,18,24,45,13,37,20,192]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr2,fr76],[1,45,8,6,16,18,45,31,20,64,31,64]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr2,fr76],[1,45,8,6,16,18,45,31,20,64,31,64]⟩,⟨[fr179,fr8,fr9,fr59,fr13,fr60,fr81,fr15,fr18,fr32,fr236,fr170,fr80],[1,118,76,2,124,24,18,45,20,192,16,39,85]⟩,⟨[fr179,fr8,fr9,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr238],[2,66,67,4,92,48,36,90,85,40,384,32,7]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr13,fr60,fr81,fr15,fr18,fr76,fr241,fr165],[1,126,76,8,6,124,16,18,45,20,64,31,93]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr245,fr246,fr165],[1,68,45,12,10,12,18,45,31,20,4,8,35]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr80],[1,64,45,8,6,16,18,45,31,20,64,31]⟩,⟨[fr179,fr8,fr9,fr65,fr63,fr13,fr81,fr15,fr16,fr18,fr138,fr17,fr165],[1,112,61,16,22,64,18,45,15,20,24,192,79]⟩,⟨[fr179,fr8,fr9,fr59,fr13,fr60,fr81,fr15,fr18,fr32,fr236,fr170,fr80],[1,118,76,2,124,24,18,45,20,192,16,39,85]⟩,⟨[fr179,fr8,fr9,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr238],[2,66,67,4,92,48,36,90,85,40,384,32,7]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr13,fr60,fr81,fr15,fr18,fr76,fr241,fr165],[1,126,76,8,6,124,16,18,45,20,64,31,93]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr245,fr246,fr165],[1,68,45,12,10,12,18,45,31,20,4,8,35]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr80],[1,64,45,8,6,16,18,45,31,20,64,31]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr80,fr76],[1,64,45,8,6,16,18,45,31,20,31,64]⟩,⟨[fr179,fr9,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr115,fr254,fr165],[1,45,6,16,18,45,31,20,192,64,8,31]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr76,fr165],[1,45,8,6,16,18,45,31,20,64,64,31]⟩]
private theorem frk13:FQ.allOk 12 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr80,fr76],[1,64,45,8,6,16,18,45,31,20,31,64]⟩,⟨[fr179,fr9,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr115,fr254,fr165],[1,45,6,16,18,45,31,20,192,64,8,31]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr76,fr165],[1,45,8,6,16,18,45,31,20,64,64,31]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr2,fr76],[1,45,8,6,16,18,45,31,20,64,31,64]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr2,fr76],[1,45,8,6,16,18,45,31,20,64,31,64]⟩,⟨[fr179,fr8,fr9,fr231,fr59,fr81,fr15,fr18,fr268,fr170,fr159,fr66,fr17],[1,142,76,16,87,18,45,20,109,124,124,24,192]⟩,⟨[fr179,fr8,fr9,fr59,fr13,fr60,fr81,fr15,fr18,fr32,fr236,fr170,fr80],[1,118,76,2,124,24,18,45,20,192,16,39,85]⟩,⟨[fr179,fr8,fr9,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr238],[2,66,67,4,92,48,36,90,85,40,384,32,7]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr13,fr60,fr81,fr15,fr18,fr76,fr241,fr165],[1,126,76,8,6,124,16,18,45,20,64,31,93]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr245,fr246,fr165],[1,68,45,12,10,12,18,45,31,20,4,8,35]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr80],[1,64,45,8,6,16,18,45,31,20,64,31]⟩,⟨[fr179,fr8,fr9,fr65,fr63,fr13,fr81,fr15,fr16,fr18,fr138,fr17,fr165],[1,112,61,16,22,64,18,45,15,20,24,192,79]⟩,⟨[fr179,fr8,fr9,fr59,fr13,fr60,fr81,fr15,fr18,fr32,fr236,fr170,fr80],[1,118,76,2,124,24,18,45,20,192,16,39,85]⟩,⟨[fr179,fr8,fr9,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr238],[2,66,67,4,92,48,36,90,85,40,384,32,7]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr13,fr60,fr81,fr15,fr18,fr76,fr241,fr165],[1,126,76,8,6,124,16,18,45,20,64,31,93]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr245,fr246,fr165],[1,68,45,12,10,12,18,45,31,20,4,8,35]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr80],[1,64,45,8,6,16,18,45,31,20,64,31]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr80,fr76],[1,64,45,8,6,16,18,45,31,20,31,64]⟩,⟨[fr179,fr9,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr115,fr254,fr165],[1,45,6,16,18,45,31,20,192,64,8,31]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr76,fr165],[1,45,8,6,16,18,45,31,20,64,64,31]⟩,⟨[fr179,fr8,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr80,fr76],[1,64,45,8,6,16,18,45,31,20,31,64]⟩,⟨[fr179,fr9,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr115,fr254,fr165],[1,45,6,16,18,45,31,20,192,64,8,31]⟩,⟨[fr179,fr9,fr205,fr63,fr60,fr81,fr15,fr16,fr18,fr115,fr76,fr165],[1,45,8,6,16,18,45,31,20,64,64,31]⟩,⟨[fr2,fr299,fr300,fr301,fr105,fr302,fr303,fr17,fr304,fr305,fr306,fr221,fr307],[2,4,2,4,1,2,2,4,1,5,3,32,8]⟩]
private theorem frk14:FQ.allOk 12 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr7,fr9,fr22,fr23,fr11,fr24,fr25,fr15,fr26,fr16,fr18,fr27,fr28],[4,7,8,12,12,21,8,20,22,9,128,16,24]⟩,⟨[fr7,fr8,fr9,fr10,fr29,fr11,fr24,fr25,fr26,fr16,fr17,fr18,fr30],[4,20,7,12,8,12,1,8,2,9,24,128,16]⟩,⟨[fr45,fr9,fr17,fr111,fr112,fr31,fr85,fr49,fr50,fr16,fr18,fr113,fr114,fr115],[2,3,1,5,4,8,1,2,7,5,64,10,32,10]⟩,⟨[fr45,fr8,fr9,fr17,fr111,fr112,fr31,fr74,fr85,fr16,fr18,fr113,fr114,fr116],[4,22,7,1,11,10,16,15,1,9,128,22,80,2]⟩,⟨[fr45,fr8,fr9,fr17,fr93,fr94,fr31,fr13,fr50,fr18,fr130,fr132,fr133,fr97],[1,10,4,2,3,2,4,9,1,32,7,1,4,24]⟩,⟨[fr144,fr8,fr9,fr23,fr31,fr11,fr24,fr15,fr26,fr16,fr18,fr17,fr161],[1,33,45,22,32,24,16,45,47,31,20,192,44]⟩,⟨[fr144,fr8,fr9,fr23,fr11,fr41,fr14,fr15,fr26,fr16,fr18,fr17,fr28],[1,49,45,38,24,16,16,45,31,31,20,192,76]⟩,⟨[fr144,fr9,fr23,fr11,fr25,fr49,fr15,fr16,fr18,fr17,fr28,fr172,fr173],[1,5,39,24,16,160,45,71,20,192,78,33,89]⟩,⟨[fr179,fr8,fr9,fr188,fr31,fr47,fr48,fr81,fr49,fr16,fr18,fr17,fr189,fr36],[2,110,65,9,64,22,13,36,100,87,40,384,18,81]⟩,⟨[fr179,fr8,fr9,fr188,fr31,fr48,fr81,fr15,fr18,fr17,fr197,fr159,fr189,fr198],[1,142,76,10,32,12,18,35,20,192,49,124,20,87]⟩,⟨[fr179,fr8,fr9,fr188,fr31,fr48,fr81,fr15,fr16,fr18,fr17,fr197,fr199,fr189],[2,110,65,20,64,24,36,70,87,40,384,11,100,40]⟩,⟨[fr179,fr8,fr9,fr117,fr205,fr31,fr47,fr48,fr81,fr49,fr15,fr16,fr18,fr119],[2,110,65,33,24,64,31,13,36,100,90,87,40,264]⟩,⟨[fr179,fr8,fr9,fr188,fr31,fr47,fr48,fr81,fr214,fr15,fr16,fr18,fr17,fr189],[2,110,65,9,64,22,13,36,100,81,87,40,384,18]⟩,⟨[fr179,fr8,fr9,fr117,fr205,fr31,fr47,fr48,fr49,fr216,fr15,fr16,fr18,fr119],[2,110,65,33,24,64,31,13,100,36,90,87,40,264]⟩,⟨[fr179,fr188,fr205,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr76,fr181,fr153],[1,45,8,39,180,16,18,76,20,26,64,90,104]⟩,⟨[fr179,fr8,fr9,fr188,fr65,fr59,fr49,fr81,fr16,fr18,fr17,fr181,fr153,fr66],[1,22,16,45,16,23,116,18,60,20,192,90,56,24]⟩,⟨[fr179,fr188,fr205,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr76,fr181,fr153],[1,45,8,39,180,16,18,76,20,26,64,90,104]⟩,⟨[fr179,fr8,fr9,fr117,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr228,fr119,fr32],[3,99,104,7,13,124,79,54,135,124,60,62,56,576]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr87,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr79,fr237],[3,71,40,46,256,112,54,135,157,60,576,128,99,320]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr13,fr81,fr15,fr16,fr18,fr32,fr239,fr240,fr165],[1,112,61,24,22,64,18,45,15,20,192,32,192,79]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr242,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr205,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr79,fr243,fr244],[3,71,76,36,46,256,112,54,135,157,60,99,128,608]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr87,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr79,fr237],[3,71,40,46,256,112,54,135,157,60,576,128,99,320]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr13,fr81,fr15,fr16,fr18,fr32,fr239,fr240,fr165],[1,112,61,24,22,64,18,45,15,20,192,32,192,79]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr242,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr205,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr79,fr243,fr244],[3,71,76,36,46,256,112,54,135,157,60,99,128,608]⟩,⟨[fr179,fr8,fr9,fr188,fr205,fr49,fr60,fr81,fr15,fr16,fr18,fr246,fr165,fr248],[1,56,39,10,12,24,12,18,35,37,20,8,13,20]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr80,fr240],[1,64,45,8,6,16,18,45,31,20,192,31,64]⟩,⟨[fr179,fr8,fr9,fr188,fr65,fr63,fr81,fr15,fr16,fr18,fr138,fr17,fr165,fr248],[1,80,45,16,16,6,18,29,31,20,24,192,31,32]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr87,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr242,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr8,fr9,fr188,fr205,fr49,fr60,fr81,fr15,fr16,fr18,fr246,fr165,fr248],[1,56,39,10,12,24,12,18,35,37,20,8,13,20]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr80,fr240],[1,64,45,8,6,16,18,45,31,20,192,31,64]⟩,⟨[fr179,fr46,fr59,fr49,fr256,fr60,fr81,fr42,fr15,fr16,fr18,fr17,fr153,fr240],[1,82,39,251,45,16,18,71,45,76,20,192,104,180]⟩]
private theorem frk15:FQ.allOk 13 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr179,fr188,fr205,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr76,fr181,fr153],[1,45,8,39,180,16,18,76,20,26,64,90,104]⟩,⟨[fr179,fr8,fr9,fr188,fr65,fr59,fr49,fr81,fr16,fr18,fr17,fr181,fr153,fr66],[1,22,16,45,16,23,116,18,60,20,192,90,56,24]⟩,⟨[fr179,fr188,fr205,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr76,fr181,fr153],[1,45,8,39,180,16,18,76,20,26,64,90,104]⟩,⟨[fr179,fr8,fr9,fr117,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr228,fr119,fr32],[3,99,104,7,13,124,79,54,135,124,60,62,56,576]⟩,⟨[fr179,fr8,fr9,fr259,fr260,fr59,fr256,fr60,fr81,fr42,fr15,fr18,fr17,fr71],[1,157,76,178,372,87,93,16,18,124,45,20,192,124]⟩,⟨[fr179,fr8,fr9,fr188,fr231,fr74,fr59,fr81,fr16,fr18,fr66,fr17,fr119,fr71],[1,80,45,47,16,2,25,18,31,20,24,192,94,31]⟩,⟨[fr179,fr8,fr9,fr231,fr260,fr59,fr256,fr81,fr42,fr15,fr18,fr261,fr17,fr71],[1,157,76,16,436,87,109,18,124,45,20,194,192,124]⟩,⟨[fr179,fr8,fr9,fr231,fr260,fr59,fr256,fr81,fr15,fr18,fr170,fr159,fr261,fr17],[1,33,76,16,436,87,109,18,45,20,124,124,194,192]⟩,⟨[fr179,fr8,fr9,fr231,fr260,fr63,fr256,fr81,fr15,fr16,fr18,fr199,fr17,fr78],[2,66,55,32,96,20,24,36,90,97,40,140,384,43]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr87,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr79,fr237],[3,71,40,46,256,112,54,135,157,60,576,128,99,320]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr13,fr81,fr15,fr16,fr18,fr32,fr239,fr240,fr165],[1,112,61,24,22,64,18,45,15,20,192,32,192,79]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr242,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr205,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr79,fr243,fr244],[3,71,76,36,46,256,112,54,135,157,60,99,128,608]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr87,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr236,fr79,fr237],[3,71,40,46,256,112,54,135,157,60,576,128,99,320]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr13,fr81,fr15,fr16,fr18,fr32,fr239,fr240,fr165],[1,112,61,24,22,64,18,45,15,20,192,32,192,79]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr242,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr9,fr117,fr205,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr79,fr243,fr244],[3,71,76,36,46,256,112,54,135,157,60,99,128,608]⟩,⟨[fr179,fr8,fr9,fr188,fr205,fr49,fr60,fr81,fr15,fr16,fr18,fr246,fr165,fr248],[1,56,39,10,12,24,12,18,35,37,20,8,13,20]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr80,fr240],[1,64,45,8,6,16,18,45,31,20,192,31,64]⟩,⟨[fr179,fr8,fr9,fr188,fr65,fr63,fr81,fr15,fr16,fr18,fr138,fr17,fr165,fr248],[1,80,45,16,16,6,18,29,31,20,24,192,31,32]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr87,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr76,fr242,fr165],[1,64,45,8,6,16,18,45,31,20,192,64,31]⟩,⟨[fr179,fr8,fr9,fr188,fr205,fr49,fr60,fr81,fr15,fr16,fr18,fr246,fr165,fr248],[1,56,39,10,12,24,12,18,35,37,20,8,13,20]⟩,⟨[fr179,fr8,fr9,fr112,fr63,fr60,fr81,fr15,fr16,fr18,fr32,fr80,fr240],[1,64,45,8,6,16,18,45,31,20,192,31,64]⟩,⟨[fr179,fr8,fr9,fr181,fr31,fr276,fr13,fr81,fr15,fr18,fr17,fr288,fr197,fr198],[1,142,76,12,32,12,124,18,45,20,192,10,49,87]⟩,⟨[fr179,fr8,fr9,fr289,fr31,fr46,fr276,fr290,fr81,fr15,fr16,fr17,fr197,fr198],[1,80,45,10,32,20,22,32,18,45,31,192,28,25]⟩,⟨[fr179,fr8,fr9,fr112,fr31,fr81,fr15,fr16,fr18,fr17,fr88,fr288,fr98,fr114],[1,80,45,24,32,18,45,31,20,192,6,22,25,192]⟩,⟨[fr179,fr181,fr31,fr276,fr81,fr49,fr42,fr15,fr16,fr18,fr17,fr91,fr195,fr312],[1,12,32,12,18,190,10,45,76,20,192,27,65,10]⟩,⟨[fr179,fr9,fr181,fr31,fr276,fr81,fr42,fr15,fr18,fr17,fr313,fr115,fr198,fr312],[1,76,12,32,12,18,124,45,20,192,49,266,87,10]⟩,⟨[fr179,fr8,fr9,fr181,fr205,fr31,fr276,fr126,fr81,fr49,fr15,fr16,fr18,fr32],[18,835,585,272,12,576,272,31,324,900,748,783,360,3264]⟩]
private theorem frk16:FQ.allOk 13 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr7,fr8,fr9,fr10,fr29,fr38,fr11,fr12,fr13,fr15,fr16,fr17,fr18,fr39],[2,9,5,5,4,8,6,5,6,1,3,10,64,16]⟩,⟨[fr45,fr8,fr9,fr17,fr93,fr94,fr95,fr31,fr50,fr16,fr18,fr96,fr97,fr91,fr98],[4,22,7,12,12,12,24,16,4,9,128,48,96,13,14]⟩,⟨[fr45,fr8,fr9,fr17,fr81,fr99,fr100,fr46,fr85,fr50,fr16,fr18,fr101,fr102,fr98],[8,44,14,13,11,11,32,2,13,8,18,256,64,54,15]⟩,⟨[fr45,fr9,fr120,fr121,fr122,fr123,fr124,fr125,fr126,fr49,fr50,fr18,fr118,fr127,fr73],[2,8,18,16,8,24,16,5,3,2,8,64,6,64,144]⟩,⟨[fr45,fr8,fr9,fr17,fr81,fr117,fr51,fr83,fr31,fr85,fr49,fr50,fr16,fr134,fr119],[1,4,1,2,1,3,2,1,4,2,3,1,3,2,24]⟩,⟨[fr144,fr8,fr9,fr23,fr145,fr11,fr24,fr14,fr15,fr26,fr16,fr18,fr17,fr146],[1,33,45,38,76,24,16,16,45,47,31,20,192,152]⟩,⟨[fr144,fr8,fr9,fr111,fr147,fr31,fr11,fr49,fr16,fr18,fr17,fr153,fr162,fr163],[1,22,16,45,23,32,24,116,60,20,192,56,90,46]⟩,⟨[fr144,fr8,fr9,fr111,fr147,fr11,fr25,fr49,fr16,fr18,fr17,fr81,fr153,fr164],[1,22,16,45,39,24,16,116,60,20,192,90,56,78]⟩,⟨[fr144,fr8,fr9,fr111,fr147,fr11,fr14,fr16,fr18,fr17,fr81,fr149,fr164,fr20],[1,80,45,47,9,24,16,31,20,192,94,2,18,31]⟩,⟨[fr144,fr8,fr9,fr111,fr147,fr31,fr11,fr26,fr16,fr18,fr17,fr163,fr162,fr171],[1,78,45,45,23,32,24,2,31,20,192,46,90,29]⟩,⟨[fr179,fr8,fr9,fr181,fr182,fr31,fr48,fr81,fr49,fr15,fr16,fr18,fr17,fr183,fr146],[2,90,55,20,20,64,24,36,140,90,97,40,384,19,40]⟩,⟨[fr179,fr188,fr200,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr220,fr181,fr153,fr32],[1,45,8,39,180,16,18,76,20,26,64,90,104,192]⟩,⟨[fr179,fr9,fr188,fr200,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr115,fr220,fr181,fr32],[3,104,31,24,13,124,48,54,104,124,60,130,192,62,576]⟩,⟨[fr179,fr188,fr204,fr205,fr59,fr49,fr60,fr81,fr42,fr16,fr18,fr222,fr6,fr181],[1,45,4,12,39,206,16,18,26,76,20,32,104,90]⟩,⟨[fr179,fr188,fr200,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr220,fr181,fr153,fr32],[1,45,8,39,180,16,18,76,20,26,64,90,104,192]⟩,⟨[fr179,fr9,fr188,fr200,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr115,fr220,fr181,fr32],[3,104,31,24,13,124,48,54,104,124,60,130,192,62,576]⟩,⟨[fr179,fr188,fr204,fr205,fr59,fr49,fr60,fr81,fr42,fr16,fr18,fr222,fr6,fr181],[1,45,4,12,39,206,16,18,26,76,20,32,104,90]⟩,⟨[fr179,fr8,fr9,fr181,fr231,fr233,fr63,fr49,fr234,fr81,fr15,fr16,fr18,fr43,fr17],[1,64,37,12,16,24,10,32,12,18,45,39,20,19,192]⟩,⟨[fr179,fr8,fr9,fr181,fr233,fr46,fr63,fr49,fr234,fr81,fr15,fr16,fr18,fr17,fr247],[5,244,147,79,158,38,31,312,79,90,225,233,100,960,160]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr232,fr165,fr248],[1,52,39,6,8,24,16,18,39,37,20,192,64,13,12]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr81,fr15,fr16,fr18,fr32,fr220,fr239,fr165,fr248],[1,68,39,22,24,24,18,23,37,20,192,192,32,13,44]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr60,fr81,fr15,fr16,fr18,fr76,fr253,fr165,fr248],[1,52,39,6,8,24,16,18,39,37,20,192,64,13,12]⟩,⟨[fr179,fr8,fr9,fr181,fr233,fr46,fr63,fr49,fr234,fr81,fr15,fr16,fr18,fr17,fr247],[5,244,147,79,158,38,31,312,79,90,225,233,100,960,160]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr81,fr15,fr16,fr18,fr32,fr220,fr239,fr165,fr248],[1,68,39,22,24,24,18,23,37,20,192,192,32,13,44]⟩,⟨[fr179,fr188,fr200,fr59,fr49,fr60,fr81,fr16,fr18,fr176,fr220,fr181,fr153,fr32],[1,45,8,39,180,16,18,76,20,26,64,90,104,192]⟩,⟨[fr179,fr9,fr188,fr200,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr115,fr220,fr181,fr32],[3,104,31,24,13,124,48,54,104,124,60,130,192,62,576]⟩,⟨[fr179,fr188,fr204,fr205,fr59,fr49,fr60,fr81,fr42,fr16,fr18,fr222,fr6,fr181],[1,45,4,12,39,206,16,18,26,76,20,32,104,90]⟩,⟨[fr179,fr188,fr200,fr59,fr49,fr60,fr81,fr16,fr18,fr32,fr176,fr220,fr181,fr153],[1,45,8,39,180,16,18,76,20,192,26,64,90,104]⟩,⟨[fr179,fr9,fr188,fr200,fr59,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr115,fr220,fr181],[3,104,31,24,13,124,48,54,104,124,60,576,130,192,62]⟩,⟨[fr179,fr188,fr204,fr205,fr59,fr49,fr60,fr81,fr42,fr16,fr18,fr222,fr6,fr181],[1,45,4,12,39,206,16,18,26,76,20,32,104,90]⟩,⟨[fr179,fr9,fr82,fr233,fr46,fr63,fr258,fr60,fr81,fr42,fr15,fr18,fr17,fr165,fr114],[1,76,281,1000,492,37,250,16,18,124,326,20,192,124,562]⟩,⟨[fr179,fr8,fr9,fr188,fr233,fr13,fr59,fr258,fr60,fr81,fr50,fr18,fr17,fr119,fr71],[1,122,76,89,16,124,87,4,16,18,44,20,192,178,124]⟩,⟨[fr179,fr9,fr188,fr231,fr233,fr63,fr49,fr258,fr81,fr16,fr18,fr267,fr17,fr119,fr78],[1,11,45,16,48,43,136,12,18,65,20,78,192,90,71]⟩,⟨[fr179,fr9,fr82,fr200,fr231,fr63,fr49,fr81,fr15,fr16,fr18,fr238,fr87,fr96,fr17],[1,5,33,24,16,55,160,18,78,71,20,89,66,192,192]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr231,fr59,fr49,fr81,fr15,fr16,fr18,fr237,fr96,fr17],[3,178,104,79,72,48,13,124,54,56,124,60,158,576,576]⟩,⟨[fr179,fr8,fr9,fr117,fr205,fr231,fr233,fr59,fr49,fr258,fr81,fr15,fr16,fr18,fr119],[3,99,104,122,36,48,316,13,124,79,54,135,124,60,976]⟩]
private theorem frk17:FQ.allOk 14 frc17=true:=by decide +kernel
private noncomputable def frc18:List FQ.C:=[⟨[fr179,fr9,fr82,fr46,fr63,fr13,fr258,fr81,fr15,fr18,fr114,fr17,fr165,fr247,fr220],[1,76,157,260,37,124,142,18,202,20,314,192,124,32,568]⟩,⟨[fr179,fr8,fr9,fr188,fr59,fr49,fr258,fr81,fr15,fr16,fr18,fr119,fr17,fr247,fr220],[3,142,104,43,13,124,36,54,92,124,60,86,576,96,144]⟩,⟨[fr179,fr9,fr82,fr46,fr63,fr258,fr81,fr15,fr16,fr18,fr220,fr114,fr17,fr165,fr247],[1,45,64,136,6,80,18,109,31,20,320,128,192,31,32]⟩,⟨[fr179,fr8,fr9,fr188,fr59,fr49,fr258,fr81,fr15,fr16,fr18,fr220,fr119,fr17,fr247],[3,142,104,43,13,124,36,54,92,124,60,144,86,576,96]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr60,fr81,fr15,fr16,fr18,fr32,fr232,fr165,fr248],[1,52,39,6,8,24,16,18,39,37,20,192,64,13,12]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr81,fr15,fr16,fr18,fr32,fr220,fr239,fr165,fr248],[1,68,39,22,24,24,18,23,37,20,192,192,32,13,44]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr60,fr81,fr15,fr16,fr18,fr76,fr253,fr165,fr248],[1,52,39,6,8,24,16,18,39,37,20,192,64,13,12]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr49,fr81,fr15,fr16,fr18,fr32,fr220,fr239,fr165,fr248],[1,68,39,22,24,24,18,23,37,20,192,192,32,13,44]⟩,⟨[fr179,fr8,fr9,fr181,fr218,fr31,fr276,fr81,fr49,fr16,fr18,fr17,fr88,fr222,fr286],[2,110,65,24,90,64,24,36,100,87,40,384,11,180,70]⟩,⟨[fr179,fr9,fr181,fr215,fr31,fr46,fr276,fr81,fr49,fr15,fr16,fr18,fr17,fr195,fr217],[1,5,34,12,32,44,34,18,160,57,71,20,192,55,24]⟩,⟨[fr179,fr8,fr9,fr181,fr204,fr205,fr31,fr276,fr81,fr49,fr15,fr16,fr18,fr321,fr101],[2,110,65,44,64,24,64,44,36,100,90,87,40,31,512]⟩,⟨[fr179,fr9,fr181,fr204,fr205,fr31,fr276,fr81,fr49,fr15,fr16,fr18,fr330,fr115,fr101],[1,17,22,32,12,32,22,18,112,45,59,20,31,24,256]⟩,⟨[fr179,fr8,fr9,fr181,fr204,fr205,fr31,fr276,fr81,fr49,fr15,fr16,fr18,fr101,fr336],[1,24,17,22,32,12,32,22,18,112,45,59,20,256,31]⟩]
private theorem frk18:FQ.allOk 14 frc18=true:=by decide +kernel
private noncomputable def frc19:List FQ.C:=[⟨[fr45,fr17,fr81,fr82,fr83,fr84,fr77,fr31,fr46,fr85,fr49,fr15,fr16,fr18,fr86,fr87],[3,21,13,25,13,26,2,12,33,21,29,22,14,96,52,50]⟩,⟨[fr45,fr8,fr9,fr17,fr81,fr112,fr83,fr84,fr31,fr13,fr85,fr50,fr18,fr86,fr114,fr116],[2,20,8,1,5,4,5,10,8,18,1,2,64,20,32,15]⟩,⟨[fr45,fr17,fr81,fr117,fr51,fr83,fr84,fr77,fr31,fr85,fr49,fr50,fr16,fr118,fr86,fr119],[6,17,1,28,12,1,2,4,24,17,58,6,28,25,4,224]⟩,⟨[fr144,fr8,fr9,fr111,fr147,fr148,fr11,fr14,fr16,fr18,fr17,fr81,fr149,fr150,fr20],[1,80,45,47,9,18,24,16,31,20,192,94,2,36,31]⟩,⟨[fr179,fr8,fr9,fr181,fr182,fr190,fr46,fr48,fr81,fr49,fr15,fr16,fr18,fr17,fr150,fr191],[5,244,147,31,31,160,38,79,90,312,225,233,100,960,320,222]⟩,⟨[fr179,fr9,fr188,fr192,fr31,fr193,fr48,fr81,fr49,fr15,fr16,fr18,fr17,fr189,fr194,fr195],[1,5,32,22,32,22,12,18,160,13,71,20,192,64,44,77]⟩,⟨[fr179,fr8,fr9,fr181,fr200,fr201,fr31,fr81,fr15,fr16,fr18,fr17,fr202,fr203,fr96,fr198],[1,80,45,22,24,22,32,18,45,31,20,192,16,44,192,47]⟩,⟨[fr179,fr8,fr9,fr181,fr204,fr205,fr201,fr31,fr48,fr81,fr49,fr15,fr16,fr18,fr203,fr101],[5,244,147,31,98,60,31,160,79,90,312,225,233,100,62,784]⟩,⟨[fr179,fr8,fr9,fr181,fr215,fr201,fr31,fr48,fr216,fr15,fr16,fr18,fr17,fr203,fr217,fr198],[1,80,45,18,8,18,32,12,18,53,31,20,192,36,16,43]⟩,⟨[fr179,fr8,fr9,fr181,fr218,fr201,fr31,fr48,fr49,fr216,fr15,fr16,fr18,fr17,fr203,fr219],[3,154,92,11,19,11,96,36,172,54,116,136,60,576,22,38]⟩,⟨[fr179,fr8,fr9,fr181,fr204,fr205,fr229,fr59,fr49,fr230,fr60,fr81,fr15,fr16,fr18,fr101],[5,196,163,31,82,60,62,1,248,31,80,90,225,217,100,656]⟩,⟨[fr179,fr9,fr181,fr215,fr231,fr229,fr46,fr63,fr49,fr230,fr81,fr15,fr16,fr18,fr232,fr17],[1,5,89,122,16,178,154,55,160,89,18,167,71,20,244,192]⟩,⟨[fr179,fr9,fr181,fr218,fr231,fr229,fr59,fr49,fr230,fr81,fr15,fr16,fr18,fr127,fr21,fr17],[1,5,12,32,16,24,22,160,12,18,13,71,20,64,77,192]⟩,⟨[fr179,fr181,fr39,fr275,fr31,fr46,fr276,fr81,fr49,fr42,fr15,fr16,fr18,fr17,fr277,fr131],[1,104,65,65,32,184,104,18,190,10,45,76,20,192,130,147]⟩,⟨[fr179,fr8,fr9,fr181,fr218,fr287,fr31,fr276,fr81,fr49,fr15,fr16,fr18,fr17,fr219,fr203],[2,110,65,13,31,22,64,13,36,100,59,87,40,384,62,176]⟩,⟨[fr179,fr8,fr9,fr188,fr200,fr291,fr31,fr293,fr216,fr49,fr15,fr16,fr17,fr91,fr189,fr96],[2,110,65,64,88,20,64,20,36,100,26,87,384,33,128,704]⟩,⟨[fr179,fr9,fr188,fr200,fr291,fr31,fr293,fr81,fr49,fr15,fr16,fr17,fr328,fr237,fr115,fr96],[2,65,64,88,20,64,20,36,100,26,87,384,33,128,110,704]⟩]
private theorem frk19:FQ.allOk 15 frc19=true:=by decide +kernel
private noncomputable def frc20:List FQ.C:=[⟨[fr179,fr8,fr9,fr188,fr200,fr207,fr31,fr209,fr49,fr216,fr15,fr16,fr18,fr17,fr213,fr96,fr189],[3,178,104,79,72,13,96,13,124,54,56,124,60,576,26,576,158]⟩,⟨[fr179,fr9,fr181,fr39,fr278,fr279,fr31,fr46,fr276,fr81,fr49,fr16,fr18,fr17,fr280,fr281,fr282],[1,5,89,55,45,55,32,154,89,18,160,71,20,192,90,110,167]⟩,⟨[fr179,fr8,fr9,fr181,fr200,fr291,fr292,fr31,fr293,fr81,fr49,fr15,fr16,fr17,fr294,fr202,fr96],[2,46,33,64,88,20,64,64,20,36,228,90,119,384,128,129,704]⟩,⟨[fr179,fr8,fr9,fr181,fr200,fr201,fr297,fr31,fr81,fr298,fr49,fr16,fr18,fr17,fr91,fr96,fr294],[2,66,43,44,48,44,88,64,36,90,188,109,40,384,79,384,176]⟩,⟨[fr179,fr8,fr9,fr181,fr200,fr201,fr297,fr31,fr81,fr214,fr15,fr16,fr18,fr17,fr91,fr96,fr294],[2,66,43,44,48,44,88,64,36,188,90,109,40,384,79,384,176]⟩,⟨[fr179,fr8,fr9,fr112,fr192,fr262,fr193,fr81,fr298,fr49,fr16,fr18,fr17,fr217,fr312,fr114,fr317],[3,178,104,72,13,96,13,54,135,124,124,60,576,70,79,576,192]⟩,⟨[fr179,fr9,fr181,fr192,fr262,fr318,fr193,fr276,fr81,fr151,fr15,fr16,fr18,fr17,fr321,fr312,fr317],[1,45,12,25,32,18,25,12,18,80,45,31,20,192,43,35,100]⟩,⟨[fr179,fr8,fr9,fr181,fr39,fr275,fr322,fr46,fr276,fr81,fr214,fr15,fr16,fr18,fr17,fr323,fr317],[5,244,147,79,31,31,160,38,79,90,312,225,233,100,960,222,320]⟩,⟨[fr179,fr8,fr9,fr112,fr192,fr262,fr193,fr216,fr49,fr15,fr16,fr18,fr17,fr217,fr312,fr114,fr317],[3,178,104,72,13,96,13,54,124,135,124,60,576,70,79,576,192]⟩,⟨[fr179,fr8,fr9,fr181,fr218,fr207,fr31,fr209,fr276,fr13,fr81,fr18,fr17,fr132,fr321,fr127,fr324],[1,142,76,12,45,87,32,87,12,124,18,20,192,52,136,90,174]⟩,⟨[fr179,fr8,fr9,fr188,fr325,fr207,fr31,fr209,fr326,fr327,fr81,fr15,fr16,fr17,fr321,fr237,fr324],[1,80,45,35,10,25,32,25,12,22,18,10,31,192,43,70,50]⟩,⟨[fr179,fr8,fr9,fr181,fr200,fr291,fr292,fr31,fr293,fr13,fr81,fr15,fr17,fr331,fr328,fr116,fr96],[1,142,76,32,44,10,32,32,10,124,18,45,192,64,5,119,352]⟩,⟨[fr179,fr8,fr9,fr181,fr39,fr337,fr205,fr279,fr31,fr276,fr81,fr15,fr16,fr18,fr331,fr213,fr67],[1,80,45,8,14,4,12,14,32,8,18,45,31,20,28,32,39]⟩,⟨[fr179,fr8,fr9,fr181,fr192,fr262,fr193,fr276,fr125,fr126,fr81,fr15,fr18,fr17,fr339,fr340,fr341],[6,491,456,142,522,192,522,142,186,35,108,200,120,1152,852,384,525]⟩]
private theorem frk20:FQ.allOk 16 frc20=true:=by decide +kernel
private noncomputable def frc21:List FQ.C:=[⟨[fr179,fr8,fr9,fr188,fr200,fr207,fr208,fr209,fr12,fr81,fr49,fr15,fr16,fr18,fr17,fr210,fr96,fr189],[2,107,81,41,48,32,64,32,35,36,36,49,71,40,384,128,384,82]⟩,⟨[fr179,fr8,fr9,fr117,fr205,fr192,fr262,fr263,fr193,fr264,fr49,fr265,fr81,fr15,fr16,fr18,fr266,fr119],[3,99,104,122,36,13,96,316,13,70,124,79,54,135,124,60,192,976]⟩,⟨[fr179,fr8,fr9,fr181,fr200,fr291,fr292,fr314,fr31,fr293,fr81,fr49,fr15,fr16,fr17,fr315,fr96,fr316],[2,46,33,64,88,20,64,128,64,20,36,228,90,119,384,129,704,256]⟩,⟨[fr179,fr8,fr9,fr112,fr192,fr262,fr318,fr193,fr319,fr81,fr320,fr15,fr16,fr18,fr17,fr312,fr114,fr317],[1,80,45,86,25,32,18,25,31,18,31,45,31,20,192,78,688,100]⟩,⟨[fr179,fr8,fr9,fr112,fr325,fr207,fr208,fr209,fr342,fr126,fr81,fr15,fr16,fr17,fr343,fr344,fr345,fr114],[4,35,180,404,40,100,128,100,40,57,72,66,124,768,72,256,201,3232]⟩]
private theorem frk21:FQ.allOk 17 frc21=true:=by decide +kernel
private noncomputable def frc22:List FQ.C:=[⟨[fr179,fr8,fr9,fr188,fr200,fr207,fr208,fr209,fr211,fr81,fr212,fr16,fr18,fr17,fr213,fr210,fr96,fr189,fr149],[1,80,45,78,86,25,32,25,31,18,31,31,20,192,18,64,688,156,33]⟩]
private theorem frk22:FQ.allOk 18 frc22=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 28000000
set_option maxRecDepth 6800
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
theorem frz3low67 (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D)) :
  0 ≤ 5*k+3*r-3*e-2*w-3*g+14*i-4*b-9*v+2*(2*D)+2*(g-g%16)+4*(if 0<g then e else 0):=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·rw[if_neg (by omega : ¬0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h16 : 0 ≤ D+(u-z/2)-2*((u-z/2)/2) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have h21 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h22 : 0 ≤ -v ∨ 0 ≤ r-2 ∧ 0 ≤ -w := by omega
  have h24 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(-3)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge ((r-e)/2) (0) with hh1|hh1
  ·exact FQ.f3 frk3 0 ⟨h11.2,h6,h7,hh1,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh2|hh2
   ·exact FQ.f2 frk1 0 ⟨h13.2,h19.1,hh2,trivial⟩
   ·rcases lt_or_ge k (3) with hh4|hh4
    ·rcases h21 with h21|h21
     ·rcases h24 with h24|h24
      ·rcases h22 with h22|h22
       ·exact FQ.f11 frk12 0 ⟨bad,h0,h1,h11.1,h19.2,h20,h22,h24,h6,h9,hh1,hh2,trivial⟩
       ·exact FQ.f10 frk11 0 ⟨bad,h0,h1,h19.2,h22.1,h22.2,h24,h6,h9,hh2,hh4,trivial⟩
      ·rcases lt_or_ge ((r-e)/2) (1) with hh7|hh7
       ·rcases lt_or_ge (u-z/2) (0) with hh8|hh8
        ·exact FQ.f13 frk15 0 ⟨bad,h1,h11.2,h15.1,h19.2,h21,h24,h6,h8,h9,hh2,hh7,hh8,trivial⟩
        ·exact FQ.f13 frk15 1 ⟨bad,h0,h1,h11.1,h15.2,h19.2,h21,h24,h8,h9,hh1,hh2,hh8,trivial⟩
       ·exact FQ.f11 frk12 1 ⟨bad,h0,h1,h11.1,h18,h19.2,h21,h8,h9,hh2,hh7,trivial⟩
     ·rcases lt_or_ge ((r-e)/2) (1) with hh6|hh6
      ·rcases h22 with h22|h22
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh8|hh8
        ·exact FQ.f8 frk9 0 ⟨h11.2,h15.1,h17.2,h21,h6,hh6,hh8,trivial⟩
        ·exact FQ.f14 frk17 0 ⟨bad,h0,h1,h11.1,h15.2,h16,h19.2,h20,h22,h6,h9,hh1,hh2,hh8,trivial⟩
       ·exact FQ.f3 frk3 1 ⟨h11.2,h22.1,h6,hh6,trivial⟩
      ·exact FQ.f11 frk12 2 ⟨bad,h0,h1,h11.1,h18,h19.2,h21,h8,h9,hh2,hh6,trivial⟩
    ·exact FQ.f11 frk12 3 ⟨bad,h0,h1,h11.1,h18,h19.2,h20,h4,h6,hh1,hh2,hh4,trivial⟩
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(1)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases h25 with h25|h25
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 1 ⟨h14.2,h21,hh1,trivial⟩
   ·exact FQ.f10 frk11 1 ⟨bad,h0,h1,h20,h21,h24,h25,h3,h5,h9,hh1,trivial⟩
  ·exact FQ.f10 frk11 2 ⟨bad,h0,h1,h14.2,h20,h21,h25,h4,h5,h8,h9,trivial⟩
 ·have hn : g=8 → 4≤2*D ∧ (4≤n → 12≤2*D) := hf un np zz
  rw[if_pos (by omega : 0<g)]
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h22 : 0 ≤ g-9 ∨ 0 ≤ 3-n ∨ 0 ≤ 2*D-12 := by omega
  have h23 : 0 ≤ g-8 := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h26 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h30 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h31 : 0 ≤ r+i-g+2*D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(1)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh1|hh1
  ·exact FQ.f2 frk1 2 ⟨h14.2,h23,hh1,trivial⟩
  ·rcases h30 with h30|h30
   ·rcases h22 with h22|h22|h22
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·exact FQ.f2 frk1 3 ⟨h13.2,h22,hh4,trivial⟩
     ·rcases lt_or_ge (g/16) (1) with hh6|hh6
      ·exact FQ.f3 frk3 2 ⟨h13.1,h14.2,hh4,hh6,trivial⟩
      ·exact FQ.f10 frk11 3 ⟨bad,h0,h1,h14.2,h26.1,h31,h5,h7,h8,h9,hh6,trivial⟩
    ·exact FQ.f12 frk13 0 ⟨bad,h0,h1,h10,h22,h23,h26.2,h3,h30,h31,h5,h9,hh1,trivial⟩
    ·rcases lt_or_ge g (9) with hh4|hh4
     ·exact FQ.f10 frk11 4 ⟨bad,h0,h1,h22,h26.1,h5,h7,h8,h9,hh1,hh4,trivial⟩
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·exact FQ.f2 frk1 4 ⟨h13.2,hh4,hh5,trivial⟩
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·exact FQ.f3 frk3 3 ⟨h13.1,h14.2,hh5,hh6,trivial⟩
       ·exact FQ.f10 frk11 5 ⟨bad,h0,h1,h14.2,h26.1,h31,h5,h7,h8,h9,hh6,trivial⟩
   ·rcases h22 with h22|h22|h22
    ·rcases lt_or_ge (g/8) (2) with hh4|hh4
     ·exact FQ.f2 frk1 5 ⟨h13.2,h22,hh4,trivial⟩
     ·rcases lt_or_ge (g/16) (1) with hh6|hh6
      ·exact FQ.f3 frk3 4 ⟨h13.1,h14.2,hh4,hh6,trivial⟩
      ·exact FQ.f10 frk11 6 ⟨bad,h0,h1,h14.2,h26.1,h31,h5,h7,h8,h9,hh6,trivial⟩
    ·rcases lt_or_ge D (2) with hh4|hh4
     ·exact FQ.f10 frk11 7 ⟨bad,h0,h1,h23,h26.1,h3,h31,h5,h9,hh1,hh4,trivial⟩
     ·rcases lt_or_ge w (3) with hh5|hh5
      ·rcases h25 with h25|h25
       ·exact FQ.f11 frk12 4 ⟨bad,h0,h1,h22,h23,h25,h26.1,h30,h31,h5,hh1,hh5,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (2) with hh7|hh7
        ·exact FQ.f12 frk13 1 ⟨bad,h1,h12.2,h22,h23,h26.1,h30,h31,h4,h6,hh1,hh5,hh7,trivial⟩
        ·exact FQ.f12 frk13 2 ⟨bad,h0,h1,h12.1,h22,h25,h26.1,h30,h9,hh1,hh4,hh5,hh7,trivial⟩
      ·rcases lt_or_ge k (2) with hh6|hh6
       ·exact FQ.f11 frk12 5 ⟨bad,h2,h22,h26.2,h3,h30,h5,h9,hh1,hh4,hh5,hh6,trivial⟩
       ·exact FQ.f11 frk12 6 ⟨bad,h0,h1,h22,h26.2,h30,h5,h9,hh1,hh4,hh5,hh6,trivial⟩
    ·rcases lt_or_ge g (9) with hh4|hh4
     ·exact FQ.f10 frk11 8 ⟨bad,h0,h1,h22,h26.1,h5,h7,h8,h9,hh1,hh4,trivial⟩
     ·rcases lt_or_ge (g/8) (2) with hh5|hh5
      ·exact FQ.f2 frk1 6 ⟨h13.2,hh4,hh5,trivial⟩
      ·rcases lt_or_ge (g/16) (1) with hh6|hh6
       ·exact FQ.f3 frk3 5 ⟨h13.1,h14.2,hh5,hh6,trivial⟩
       ·exact FQ.f10 frk11 9 ⟨bad,h0,h1,h14.2,h26.1,h31,h5,h7,h8,h9,hh6,trivial⟩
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
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h20 : 0 ≤ D+1 := by omega
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h23 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((5)*k+(3)*r+(1)*e+(-2)*w+(-3)*g+(14)*i+(-4)*b+(-9)*v+(2)*(2*D)+(2)*(16*(g/16))) := by clear * - bad64;omega
  rcases lt_or_ge (g/16) (0) with hh0|hh0
  ·exact FQ.f2 frk1 7 ⟨h14.2,h21,hh0,trivial⟩
  ·rcases lt_or_ge k (7) with hh1|hh1
   ·rcases lt_or_ge (u/2) (3) with hh2|hh2
    ·rcases lt_or_ge ((r-e)/2) (3) with hh3|hh3
     ·exact FQ.f15 frk19 0 ⟨bad,h10,h11,h12.2,h17.1,h19.2,h2,h20,h21,h24.1,h3,h6,h9,hh0,hh2,hh3,trivial⟩
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases lt_or_ge k (6) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·rcases lt_or_ge w (9) with hh7|hh7
         ·exact FQ.f11 frk12 7 ⟨bad,h0,h1,h10,h20,h21,h24.1,h3,h5,h9,hh0,hh7,trivial⟩
         ·rcases lt_or_ge u (5) with hh8|hh8
          ·rcases lt_or_ge k (5) with hh9|hh9
           ·exact FQ.f5 frk6 0 ⟨h2,h3,h9,hh6,hh7,hh9,trivial⟩
           ·rcases lt_or_ge (u/2) (2) with hh10|hh10
            ·exact FQ.f14 frk17 1 ⟨bad,h0,h1,h11,h13.2,h17.1,h19.2,h20,h5,h9,hh0,hh10,hh4,hh7,hh9,trivial⟩
            ·exact FQ.f14 frk17 2 ⟨bad,h0,h1,h10,h11,h17.1,h18,h21,h24.1,h5,h9,hh0,hh10,hh8,hh9,trivial⟩
          ·exact FQ.f10 frk11 10 ⟨h12.1,h17.2,h2,h22.2,h3,h5,h9,hh3,hh5,hh6,hh8,trivial⟩
        ·exact FQ.f13 frk15 2 ⟨bad,h1,h10,h12.1,h13.2,h20,h24.1,h3,h5,h9,hh0,hh3,hh4,hh6,trivial⟩
       ·rcases h23 with h23|h23
        ·exact FQ.f15 frk19 1 ⟨bad,h0,h1,h10,h11,h13.2,h17.1,h19.2,h20,h23,h24.1,h5,hh0,hh2,hh4,hh5,trivial⟩
        ·exact FQ.f13 frk15 3 ⟨bad,h0,h1,h10,h12.1,h13.2,h20,h23,h24.1,h9,hh0,hh3,hh4,hh5,trivial⟩
      ·exact FQ.f15 frk19 2 ⟨bad,h10,h11,h13.1,h14.2,h17.1,h19.2,h2,h20,h24.1,h3,h5,h9,hh1,hh2,hh4,trivial⟩
    ·rcases lt_or_ge (g/8) (2) with hh3|hh3
     ·exact FQ.f14 frk17 3 ⟨bad,h1,h13.2,h17.2,h18,h19.1,h22.2,h25,h26,h3,h5,hh0,hh1,hh2,hh3,trivial⟩
     ·exact FQ.f12 frk13 3 ⟨bad,h10,h13.1,h14.2,h2,h20,h24.1,h3,h4,h5,h9,hh1,hh3,trivial⟩
   ·rcases lt_or_ge r (6) with hh2|hh2
    ·exact FQ.f11 frk12 8 ⟨bad,h1,h10,h20,h21,h24.1,h25,h3,h5,hh0,hh1,hh2,trivial⟩
    ·rcases lt_or_ge u (7) with hh3|hh3
     ·rcases lt_or_ge (g/8) (2) with hh4|hh4
      ·rcases h23 with h23|h23
       ·exact FQ.f13 frk15 4 ⟨bad,h0,h1,h11,h13.2,h17.1,h20,h23,h5,hh0,hh1,hh2,hh3,hh4,trivial⟩
       ·exact FQ.f11 frk12 9 ⟨bad,h0,h1,h13.2,h20,h23,h25,h4,h9,hh0,hh1,hh4,trivial⟩
      ·exact FQ.f14 frk17 4 ⟨bad,h0,h1,h10,h11,h13.1,h14.2,h17.1,h20,h24.1,h3,h5,h9,hh3,hh4,trivial⟩
     ·rcases lt_or_ge g (10) with hh4|hh4
      ·exact FQ.f12 frk13 4 ⟨bad,h0,h1,h17.2,h20,h22.2,h25,h26,h5,h9,hh0,hh3,hh4,trivial⟩
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exact FQ.f2 frk1 8 ⟨h13.2,hh4,hh5,trivial⟩
       ·rcases lt_or_ge r (14) with hh6|hh6
        ·rcases lt_or_ge (g/16) (1) with hh7|hh7
         ·exact FQ.f3 frk3 6 ⟨h13.1,h14.2,hh5,hh7,trivial⟩
         ·exact FQ.f11 frk12 10 ⟨bad,h0,h1,h10,h20,h24.1,h26,h3,h5,h9,hh6,hh7,trivial⟩
        ·exact FQ.f11 frk12 11 ⟨bad,h0,h1,h10,h14.2,h20,h24.1,h3,h5,h9,hh6,trivial⟩

theorem frz3high67 (pol : g = 0 → w ≤ 0 ∨ 1 ≤ i ∨ 2 ≤ a) (ft:Frame 3 1 i b v k r e w g a z u n D) (hf:HFlat g z u n (2*D))
  (yn:0≤y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 87*k+22*r-45*e-37*w-24*g+218*i-76*b-124*v+16*(2*D)+10*(a-a%2)+12*(g-g%16)+18*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h11 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h14 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h15 : 0 ≤ 2*(u-z/2)-k+r-w ∧ 0 ≤ -(2*(u-z/2)-k+r-w) := by omega
  have h17 : 0 ≤ (u-z/2)-2*((u-z/2)/2) ∧ 0 ≤ 1-(u-z/2)+2*((u-z/2)/2) := by omega
  have h18 : 0 ≤ D+1 := by omega
  have h19 : 0 ≤ g ∧ 0 ≤ -(g) := by omega
  have h20 : 0 ≤ r+i-w := by omega
  have hpol:=pol g0
  have pol0 : 0 ≤ -w ∨ 0 ≤ i-1 ∨ 0 ≤ a-2 := by omega
  have h22 : 0 ≤ w ∨ 0 ≤ w+k := by omega
  have h25 : 0 ≤ 2*D+k-r+w ∨ 0 ≤ 2*D-k+r-w := by omega
  have h26 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((87)*k+(22)*r+(-45)*e+(-37)*w+(-24)*g+(218)*i+(-76)*b+(-124)*v+(16)*(2*D)+(10)*(2*(a/2))+(12)*(16*(g/16))) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 9 ⟨h10,h14.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 10 ⟨h13.2,h19.1,hh1,trivial⟩
   ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
    ·exact FQ.f3 frk3 7 ⟨h11.2,h6,h7,hh2,trivial⟩
    ·rcases h22 with h22|h22
     ·rcases h25 with h25|h25
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·exact FQ.f11 frk12 12 ⟨bad,h0,h1,h19.2,h20,h25,h7,h8,h9,hh0,hh1,hh5,trivial⟩
       ·rcases lt_or_ge ((u-z/2)/2) (0) with hh6|hh6
        ·exact FQ.f14 frk17 5 ⟨bad,h0,h1,h15.1,h17.2,h19.2,h22,h25,h6,h8,h9,hh0,hh1,hh6,trivial⟩
        ·rcases pol0 with pol0|pol0|pol0
         ·exact FQ.f15 frk19 3 ⟨bad,h0,h1,h11.1,h15.2,h17.1,h19.2,h25,h9,hh0,hh1,hh2,hh5,hh6,pol0,trivial⟩
         ·exact FQ.f12 frk13 5 ⟨bad,h1,h11.1,h19.2,h20,h25,h3,h6,h9,hh0,hh1,hh2,pol0,trivial⟩
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·exact FQ.f2 frk1 11 ⟨h14.2,hh8,pol0,trivial⟩
          ·rcases h26 with h26|h26|h26
           ·exact FQ.f12 frk13 6 ⟨bad,h0,h1,h11.1,h19.2,h20,h25,h26,h6,h9,hh1,hh2,hh8,trivial⟩
           ·exact FQ.f6 frk7 0 ⟨h15.2,h17.1,h26,hh6,trivial⟩
           ·exact FQ.f12 frk13 7 ⟨bad,h0,h1,h11.1,h19.2,h25,h26,h3,h6,h9,hh1,hh2,hh8,trivial⟩
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge i (1) with hh6|hh6
        ·rcases lt_or_ge (u-z/2) (0) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·exact FQ.f8 frk9 1 ⟨h11.2,h15.1,h22,h6,h8,hh6,hh7,hh8,trivial⟩
          ·rcases lt_or_ge (u-z/2) (-1) with hh9|hh9
           ·exact FQ.f13 frk15 5 ⟨bad,h0,h1,h15.1,h18,h19.2,h22,h6,h8,h9,hh0,hh1,hh9,trivial⟩
           ·exact FQ.f14 frk17 6 ⟨bad,h0,h1,h11.1,h15.2,h18,h19.2,h3,h9,hh0,hh1,hh5,hh8,hh9,trivial⟩
         ·exact FQ.f14 frk17 7 ⟨bad,h0,h1,h11.1,h15.2,h19.2,h25,h3,h9,hh0,hh1,hh2,hh5,hh7,trivial⟩
        ·exact FQ.f12 frk13 8 ⟨bad,h1,h11.1,h19.2,h22,h25,h6,h8,h9,hh0,hh1,hh2,hh6,trivial⟩
       ·exact FQ.f12 frk13 9 ⟨bad,h0,h1,h11.1,h19.2,h22,h25,h6,h9,hh0,hh1,hh2,hh5,trivial⟩
     ·rcases h25 with h25|h25
      ·rcases lt_or_ge e (1) with hh5|hh5
       ·exact FQ.f11 frk12 13 ⟨bad,h0,h1,h19.2,h20,h25,h7,h8,h9,hh0,hh1,hh5,trivial⟩
       ·rcases lt_or_ge (u-z/2) (0) with hh6|hh6
        ·exact FQ.f13 frk15 6 ⟨bad,h0,h1,h15.1,h19.2,h22,h25,h6,h8,h9,hh0,hh1,hh6,trivial⟩
        ·rcases pol0 with pol0|pol0|pol0
         ·exact FQ.f14 frk17 8 ⟨bad,h0,h1,h11.1,h15.2,h19.2,h25,h9,hh0,hh1,hh2,hh5,hh6,pol0,trivial⟩
         ·exact FQ.f12 frk13 10 ⟨bad,h1,h11.1,h19.2,h20,h25,h3,h6,h9,hh0,hh1,hh2,pol0,trivial⟩
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·exact FQ.f2 frk1 12 ⟨h14.2,hh8,pol0,trivial⟩
          ·rcases h26 with h26|h26|h26
           ·exact FQ.f12 frk13 11 ⟨bad,h0,h1,h11.1,h19.2,h20,h25,h26,h6,h9,hh1,hh2,hh8,trivial⟩
           ·exact FQ.f5 frk6 1 ⟨h15.2,h26,hh6,trivial⟩
           ·exact FQ.f12 frk13 12 ⟨bad,h0,h1,h11.1,h19.2,h25,h26,h3,h6,h9,hh1,hh2,hh8,trivial⟩
      ·rcases h26 with h26|h26|h26
       ·exact FQ.f12 frk13 13 ⟨bad,h0,h1,h11.1,h19.2,h20,h25,h26,h6,h9,hh0,hh1,hh2,trivial⟩
       ·rcases lt_or_ge (u-z/2) (0) with hh6|hh6
        ·rcases lt_or_ge r (4) with hh7|hh7
         ·rcases lt_or_ge ((r-e)/2) (1) with hh8|hh8
          ·exact FQ.f7 frk8 0 ⟨h11.2,h15.1,h22,h6,hh6,hh8,trivial⟩
          ·rcases lt_or_ge w (1) with hh9|hh9
           ·rcases lt_or_ge (u-z/2) (-1) with hh10|hh10
            ·exact FQ.f5 frk6 2 ⟨h15.1,h22,hh10,hh7,trivial⟩
            ·exact FQ.f14 frk17 9 ⟨bad,h0,h1,h11.1,h15.2,h18,h19.2,h8,h9,hh0,hh1,hh10,hh8,hh9,trivial⟩
           ·exact FQ.f13 frk15 7 ⟨bad,h1,h15.1,h19.2,h25,h3,h6,h9,hh0,hh1,hh6,hh7,hh9,trivial⟩
         ·exact FQ.f11 frk12 14 ⟨bad,h0,h1,h18,h19.2,h3,h6,h8,h9,hh0,hh1,hh7,trivial⟩
        ·exact FQ.f5 frk6 3 ⟨h15.2,h26,hh6,trivial⟩
       ·rcases lt_or_ge k (1) with hh6|hh6
        ·rcases lt_or_ge e (1) with hh7|hh7
         ·exact FQ.f11 frk12 15 ⟨bad,h0,h1,h19.2,h22,h25,h7,h8,h9,hh0,hh1,hh7,trivial⟩
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge (u-z/2) (0) with hh9|hh9
           ·rcases lt_or_ge ((r-e)/2) (1) with hh10|hh10
            ·exact FQ.f7 frk8 1 ⟨h11.2,h15.1,h22,h6,hh10,hh9,trivial⟩
            ·exact FQ.f12 frk13 14 ⟨bad,h0,h1,h11.1,h19.2,h26,h3,h6,h8,h9,hh0,hh1,hh10,trivial⟩
           ·exact FQ.f10 frk11 11 ⟨h11.1,h15.2,h2,h3,h9,hh2,hh6,hh7,hh8,hh9,trivial⟩
          ·exact FQ.f12 frk13 15 ⟨bad,h1,h11.1,h19.2,h22,h26,h3,h6,h9,hh0,hh1,hh2,hh8,trivial⟩
        ·exact FQ.f12 frk13 16 ⟨bad,h0,h1,h11.1,h19.2,h25,h26,h6,h9,hh0,hh1,hh2,hh6,trivial⟩
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h8 : 0 ≤ k+i := by clear * - ki;omega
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
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ r-g := by omega
  have h25 : 0 ≤ w+r-2*g ∨ 0 ≤ r+i-2*g := by omega
  have h27 : 0 ≤ r+i-w ∨ 0 ≤ w-2*g-a+r ∧ 0 ≤ -w+2*g+a-r := by omega
  have h29 : 0 ≤ y := by omega
  have h30 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((87)*k+(22)*r+(-45)*e+(-37)*w+(-24)*g+(218)*i+(-76)*b+(-124)*v+(16)*(2*D)+(10)*(2*(a/2))+(12)*(16*(g/16))+(18)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 13 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk1 14 ⟨h14.2,h21,hh1,trivial⟩
   ·rcases h25 with h25|h25
    ·rcases lt_or_ge w (6) with hh3|hh3
     ·exact FQ.f12 frk13 17 ⟨bad,h0,h1,h20,h21,h25,h29,h3,h6,h9,hh0,hh1,hh3,trivial⟩
     ·rcases lt_or_ge u (0) with hh4|hh4
      ·exact FQ.f14 frk17 10 ⟨bad,h0,h1,h11,h17.1,h20,h25,h29,h3,h6,h9,hh0,hh1,hh3,hh4,trivial⟩
      ·rcases lt_or_ge (u/2) (0) with hh5|hh5
       ·exact FQ.f2 frk1 15 ⟨h19.2,hh4,hh5,trivial⟩
       ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
        ·exact FQ.f4 frk5 0 ⟨h12.2,h21,h24,h6,hh6,trivial⟩
        ·rcases lt_or_ge e (1) with hh7|hh7
         ·exact FQ.f13 frk15 8 ⟨bad,h0,h1,h12.1,h20,h24,h25,h29,h3,h9,hh0,hh1,hh6,hh7,trivial⟩
         ·rcases lt_or_ge u (1) with hh8|hh8
          ·exact FQ.f15 frk19 4 ⟨bad,h0,h1,h11,h17.1,h18,h21,h25,h29,h3,h6,h9,hh0,hh1,hh5,hh8,trivial⟩
          ·rcases lt_or_ge k (4) with hh9|hh9
           ·exact FQ.f15 frk19 5 ⟨bad,h1,h12.1,h17.2,h20,h22.2,h25,h29,h3,h6,h9,hh0,hh1,hh6,hh8,hh9,trivial⟩
           ·rcases h30 with h30|h30|h30|h30|h30
            ·exact FQ.f1 frk0 0 ⟨h30,hh7,trivial⟩
            ·rcases lt_or_ge w (8) with hh11|hh11
             ·rcases lt_or_ge v (1) with hh12|hh12
              ·exact FQ.f13 frk15 9 ⟨bad,h0,h1,h12.1,h20,h25,h29,h6,hh0,hh1,hh11,hh12,hh6,hh9,trivial⟩
              ·exact FQ.f13 frk15 10 ⟨bad,h0,h1,h12.1,h20,h25,h29,h6,h9,hh0,hh1,hh11,hh12,hh6,trivial⟩
             ·rcases lt_or_ge u (2) with hh12|hh12
              ·rcases lt_or_ge (g/8) (2) with hh13|hh13
               ·exact FQ.f15 frk19 6 ⟨bad,h0,h1,h11,h13.2,h17.1,h20,h29,h6,h9,hh0,hh1,hh11,hh12,hh13,hh9,trivial⟩
               ·exact FQ.f15 frk19 7 ⟨bad,h0,h1,h11,h13.1,h14.2,h17.1,h20,h25,h29,h3,h6,h9,hh0,hh12,hh13,trivial⟩
              ·rcases lt_or_ge (u/2) (1) with hh13|hh13
               ·exact FQ.f2 frk1 16 ⟨h19.2,hh12,hh13,trivial⟩
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·rcases h27 with h27|h27
                 ·exact FQ.f17 frk21 0 ⟨bad,h0,h1,h12.1,h13.2,h17.2,h18,h22.2,h27,h29,h3,h6,h9,hh0,hh1,hh13,hh14,hh6,trivial⟩
                 ·exact FQ.f18 frk22 0 ⟨bad,h0,h1,h12.1,h13.2,h17.2,h18,h22.2,h27.2,h29,h30,h9,hh0,hh1,hh12,hh13,hh14,hh6,hh7,trivial⟩
                ·exact FQ.f13 frk15 11 ⟨bad,h0,h1,h13.1,h14.2,h20,h24,h25,h29,h3,h6,h9,hh0,hh14,trivial⟩
            ·exact FQ.f12 frk13 18 ⟨bad,h1,h20,h24,h25,h29,h3,h30,h6,h9,hh0,hh1,hh9,trivial⟩
            ·exact FQ.f13 frk15 12 ⟨bad,h0,h1,h12.1,h20,h24,h25,h29,h30,h6,h9,hh0,hh1,hh6,trivial⟩
            ·rcases lt_or_ge u (2) with hh11|hh11
             ·rcases lt_or_ge ((r-e)/2) (5) with hh12|hh12
              ·exact FQ.f15 frk19 8 ⟨bad,h0,h1,h11,h12.2,h17.1,h20,h25,h30,h6,h9,hh0,hh1,hh11,hh12,hh9,trivial⟩
              ·exact FQ.f15 frk19 9 ⟨bad,h0,h1,h11,h12.1,h17.1,h20,h25,h3,h30,h6,h9,hh0,hh1,hh11,hh12,trivial⟩
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·exact FQ.f16 frk20 0 ⟨bad,h0,h1,h12.1,h13.2,h17.2,h20,h22.2,h3,h30,h6,h9,hh0,hh1,hh11,hh12,hh6,trivial⟩
              ·exact FQ.f13 frk15 13 ⟨bad,h0,h1,h13.1,h14.2,h20,h24,h25,h3,h30,h6,h9,hh0,hh12,trivial⟩
    ·exact FQ.f12 frk13 19 ⟨bad,h0,h1,h20,h21,h25,h29,h3,h6,h8,h9,hh0,hh1,trivial⟩
 ·have hn : g=8 → 4≤2*D ∧ (4≤n → 12≤2*D) := hf un np zz
  have h0 : 0 ≤ i := by clear * - ii;omega
  have h1 : 0 ≤ i-b := by clear * - bi;omega
  have h2 : 0 ≤ b := by clear * - bn;omega
  have h3 : 0 ≤ v := by clear * - vn;omega
  have h4 : 0 ≤ 1-i-v := by clear * - iv;omega
  have h5 : 0 ≤ e := by clear * - en;omega
  have h6 : 0 ≤ 1-e := by clear * - eu;omega
  have h7 : 0 ≤ r := by clear * - rn;omega
  have h9 : 0 ≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 ≤ a := by clear * - an;omega
  have h12 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have h14 : 0 ≤ g-16*(g/16) ∧ 0 ≤ 15+16*(g/16)-g := by omega
  have h15 : 0 ≤ a-2*(a/2) ∧ 0 ≤ 1+2*(a/2)-a := by omega
  have h17 : 0 ≤ 2*u-z-k+r-w ∧ 0 ≤ -(2*u-z-k+r-w) := by omega
  have h18 : 0 ≤ D+u-2*(u/2) := by omega
  have h19 : 0 ≤ u-2*(u/2) ∧ 0 ≤ 1-u+2*(u/2) := by omega
  have h21 : 0 ≤ g-9 ∨ 0 ≤ 2*D-4 := by omega
  have h22 : 0 ≤ g-9 ∨ 0 ≤ 3-n ∨ 0 ≤ 2*D-12 := by omega
  have h23 : 0 ≤ g-8 := by omega
  have h24 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h25 : 0 ≤ -v ∨ 0 ≤ e-1 := by omega
  have h26 : 0 ≤ k-r+w ∧ 0 ≤ -(k-r+w) := by omega
  have h27 : 0 ≤ u ∧ 0 ≤ -(u) := by omega
  have h29 : 0 ≤ -v ∨ 0 ≤ r-2 := by omega
  have h30 : 0 ≤ 2*n-a-2*g+w+r ∨ 0 ≤ 4*n-2*g+r+i := by omega
  have h31 : 0 ≤ r+i-g+2*D := by omega
  have h32 : 0 ≤ y := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((87)*k+(22)*r+(-45)*e+(-37)*w+(-24)*g+(218)*i+(-76)*b+(-124)*v+(16)*(2*D)+(10)*(2*(a/2))+(12)*(16*(g/16))+(18)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk1 17 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (u/2) (0) with hh1|hh1
   ·exact FQ.f2 frk1 18 ⟨h19.2,h27.1,hh1,trivial⟩
   ·rcases lt_or_ge (g/16) (0) with hh2|hh2
    ·exact FQ.f2 frk1 19 ⟨h14.2,h23,hh2,trivial⟩
    ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
     ·exact FQ.f3 frk3 8 ⟨h12.2,h6,h7,hh3,trivial⟩
     ·rcases h30 with h30|h30
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases h22 with h22|h22|h22
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exact FQ.f2 frk1 20 ⟨h13.2,h22,hh7,trivial⟩
         ·rcases lt_or_ge (g/16) (1) with hh8|hh8
          ·exact FQ.f3 frk3 9 ⟨h13.1,h14.2,hh7,hh8,trivial⟩
          ·rcases lt_or_ge i (1) with hh10|hh10
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·exact FQ.f14 frk17 11 ⟨bad,h12.1,h13.2,h26.1,h3,h31,h32,h9,hh0,hh10,hh11,hh3,hh5,hh8,trivial⟩
            ·rcases lt_or_ge (g/16) (2) with hh12|hh12
             ·exact FQ.f3 frk3 10 ⟨h13.1,h14.2,hh11,hh12,trivial⟩
             ·exact FQ.f13 frk15 14 ⟨bad,h12.1,h14.2,h26.1,h3,h31,h32,h9,hh0,hh10,hh12,hh3,hh5,trivial⟩
           ·rcases lt_or_ge (g/8) (4) with hh11|hh11
            ·exact FQ.f14 frk17 12 ⟨bad,h1,h12.1,h13.2,h26.1,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh3,hh8,trivial⟩
            ·rcases lt_or_ge k (0) with hh12|hh12
             ·exact FQ.f14 frk17 13 ⟨bad,h12.1,h13.1,h14.2,h26.1,h3,h31,h32,h4,h9,hh0,hh11,hh12,hh3,trivial⟩
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·exact FQ.f3 frk3 11 ⟨h13.1,h14.2,hh11,hh13,trivial⟩
              ·exact FQ.f12 frk13 20 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh10,hh12,hh13,trivial⟩
        ·exact FQ.f9 frk10 0 ⟨h10,h2,h22,h23,h26.1,h3,h30,h4,h9,hh5,trivial⟩
        ·rcases lt_or_ge g (9) with hh7|hh7
         ·exact FQ.f13 frk15 15 ⟨bad,h0,h1,h12.1,h22,h26.1,h3,h32,h9,hh0,hh2,hh3,hh5,hh7,trivial⟩
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact FQ.f2 frk1 21 ⟨h13.2,hh7,hh8,trivial⟩
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exact FQ.f3 frk3 12 ⟨h13.1,h14.2,hh8,hh9,trivial⟩
           ·rcases lt_or_ge i (1) with hh11|hh11
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·exact FQ.f14 frk17 14 ⟨bad,h12.1,h13.2,h26.1,h3,h31,h32,h9,hh0,hh11,hh12,hh3,hh5,hh9,trivial⟩
             ·rcases lt_or_ge (g/16) (2) with hh13|hh13
              ·exact FQ.f3 frk3 13 ⟨h13.1,h14.2,hh12,hh13,trivial⟩
              ·exact FQ.f13 frk15 16 ⟨bad,h12.1,h14.2,h26.1,h3,h31,h32,h9,hh0,hh11,hh13,hh3,hh5,trivial⟩
            ·rcases lt_or_ge (g/8) (4) with hh12|hh12
             ·exact FQ.f14 frk17 15 ⟨bad,h1,h12.1,h13.2,h26.1,h3,h31,h32,h6,h9,hh0,hh11,hh12,hh3,hh9,trivial⟩
             ·rcases lt_or_ge k (0) with hh13|hh13
              ·exact FQ.f14 frk17 16 ⟨bad,h12.1,h13.1,h14.2,h26.1,h3,h31,h32,h4,h9,hh0,hh12,hh13,hh3,trivial⟩
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·exact FQ.f3 frk3 14 ⟨h13.1,h14.2,hh12,hh14,trivial⟩
               ·exact FQ.f12 frk13 21 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh11,hh13,hh14,trivial⟩
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact FQ.f2 frk1 22 ⟨h13.2,h22,hh8,trivial⟩
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exact FQ.f3 frk3 15 ⟨h13.1,h14.2,hh8,hh9,trivial⟩
           ·exact FQ.f13 frk15 17 ⟨bad,h0,h1,h13.1,h26.1,h3,h31,h32,h6,h9,hh0,hh6,hh8,hh9,trivial⟩
         ·rcases h21 with h21|h21
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·exact FQ.f2 frk1 23 ⟨h13.2,h21,hh9,trivial⟩
           ·exact FQ.f15 frk19 10 ⟨bad,h0,h1,h10,h13.1,h14.2,h22,h26.1,h3,h30,h31,h32,h6,h9,hh0,hh9,trivial⟩
          ·rcases lt_or_ge ((r-e)/2) (3) with hh10|hh10
           ·exact FQ.f15 frk19 11 ⟨bad,h1,h10,h12.2,h21,h22,h23,h26.2,h3,h30,h32,h6,h9,hh0,hh10,hh2,trivial⟩
           ·rcases lt_or_ge k (3) with hh11|hh11
            ·exact FQ.f15 frk19 12 ⟨bad,h1,h10,h12.1,h21,h22,h26.1,h3,h30,h32,h6,h9,hh0,hh10,hh11,hh2,trivial⟩
            ·exact FQ.f14 frk17 17 ⟨bad,h0,h1,h10,h21,h22,h26.2,h3,h30,h32,h6,h9,hh0,hh11,hh2,trivial⟩
         ·exact FQ.f1 frk0 1 ⟨h22,hh6,trivial⟩
        ·rcases h29 with h29|h29
         ·rcases h22 with h22|h22|h22
          ·rcases lt_or_ge (g/8) (2) with hh10|hh10
           ·exact FQ.f2 frk1 24 ⟨h13.2,h22,hh10,trivial⟩
           ·rcases lt_or_ge (g/16) (1) with hh11|hh11
            ·exact FQ.f3 frk3 16 ⟨h13.1,h14.2,hh10,hh11,trivial⟩
            ·rcases lt_or_ge D (11) with hh13|hh13
             ·rcases lt_or_ge w (4) with hh15|hh15
              ·rcases lt_or_ge k (2) with hh16|hh16
               ·rcases lt_or_ge (g/8) (3) with hh17|hh17
                ·exact FQ.f13 frk15 18 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh11,hh17,hh5,trivial⟩
                ·exact FQ.f13 frk15 19 ⟨bad,h1,h13.1,h26.1,h3,h31,h32,h6,h9,hh0,hh11,hh13,hh16,hh17,trivial⟩
               ·exact FQ.f12 frk13 22 ⟨bad,h0,h1,h26.1,h29,h31,h32,h6,hh0,hh11,hh13,hh15,hh16,trivial⟩
              ·exact FQ.f12 frk13 23 ⟨bad,h0,h1,h26.1,h3,h31,h32,h6,h9,hh0,hh11,hh13,hh15,trivial⟩
             ·rcases lt_or_ge (g/8) (4) with hh14|hh14
              ·exact FQ.f13 frk15 20 ⟨bad,h0,h1,h13.2,h26.2,h29,h32,h6,h9,hh0,hh11,hh13,hh14,hh5,trivial⟩
              ·rcases lt_or_ge (g/16) (2) with hh15|hh15
               ·exact FQ.f3 frk3 17 ⟨h13.1,h14.2,hh14,hh15,trivial⟩
               ·rcases lt_or_ge k (2) with hh17|hh17
                ·rcases lt_or_ge w (2) with hh18|hh18
                 ·exact FQ.f12 frk13 24 ⟨bad,h0,h1,h14.2,h26.2,h29,h31,h32,h6,hh0,hh15,hh18,hh5,trivial⟩
                 ·rcases lt_or_ge D (23) with hh19|hh19
                  ·rcases lt_or_ge (g/8) (6) with hh20|hh20
                   ·exact FQ.f13 frk15 21 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh15,hh20,hh5,trivial⟩
                   ·exact FQ.f13 frk15 22 ⟨bad,h1,h13.1,h14.2,h26.1,h3,h31,h32,h6,h9,hh0,hh17,hh19,hh20,trivial⟩
                  ·exact FQ.f12 frk13 25 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh18,hh19,hh5,trivial⟩
                ·exact FQ.f12 frk13 26 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh15,hh17,trivial⟩
          ·exact FQ.f14 frk17 18 ⟨bad,h0,h1,h10,h22,h23,h26.2,h3,h30,h32,h6,h9,hh0,hh2,hh6,trivial⟩
          ·rcases lt_or_ge g (10) with hh10|hh10
           ·exact FQ.f12 frk13 27 ⟨bad,h0,h1,h22,h26.2,h29,h32,h6,h9,hh0,hh10,hh2,hh5,trivial⟩
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·exact FQ.f2 frk1 25 ⟨h13.2,hh10,hh11,trivial⟩
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·exact FQ.f3 frk3 18 ⟨h13.1,h14.2,hh11,hh12,trivial⟩
             ·rcases lt_or_ge D (11) with hh14|hh14
              ·rcases lt_or_ge w (4) with hh16|hh16
               ·rcases lt_or_ge k (2) with hh17|hh17
                ·rcases lt_or_ge (g/8) (3) with hh18|hh18
                 ·exact FQ.f13 frk15 23 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh12,hh18,hh5,trivial⟩
                 ·exact FQ.f13 frk15 24 ⟨bad,h1,h13.1,h26.1,h3,h31,h32,h6,h9,hh0,hh12,hh14,hh17,hh18,trivial⟩
                ·exact FQ.f12 frk13 28 ⟨bad,h0,h1,h26.1,h29,h31,h32,h6,hh0,hh12,hh14,hh16,hh17,trivial⟩
               ·exact FQ.f12 frk13 29 ⟨bad,h0,h1,h26.1,h3,h31,h32,h6,h9,hh0,hh12,hh14,hh16,trivial⟩
              ·rcases lt_or_ge (g/8) (4) with hh15|hh15
               ·exact FQ.f13 frk15 25 ⟨bad,h0,h1,h13.2,h26.2,h29,h32,h6,h9,hh0,hh12,hh14,hh15,hh5,trivial⟩
               ·rcases lt_or_ge (g/16) (2) with hh16|hh16
                ·exact FQ.f3 frk3 19 ⟨h13.1,h14.2,hh15,hh16,trivial⟩
                ·rcases lt_or_ge k (2) with hh18|hh18
                 ·rcases lt_or_ge w (2) with hh19|hh19
                  ·exact FQ.f12 frk13 30 ⟨bad,h0,h1,h14.2,h26.2,h29,h31,h32,h6,hh0,hh16,hh19,hh5,trivial⟩
                  ·rcases lt_or_ge D (23) with hh20|hh20
                   ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                    ·exact FQ.f13 frk15 26 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh16,hh21,hh5,trivial⟩
                    ·exact FQ.f13 frk15 27 ⟨bad,h1,h13.1,h14.2,h26.1,h3,h31,h32,h6,h9,hh0,hh18,hh20,hh21,trivial⟩
                   ·exact FQ.f12 frk13 31 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh19,hh20,hh5,trivial⟩
                 ·exact FQ.f12 frk13 32 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh16,hh18,trivial⟩
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact FQ.f3 frk3 20 ⟨h12.2,h29,h6,hh9,trivial⟩
          ·rcases h22 with h22|h22|h22
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·exact FQ.f2 frk1 26 ⟨h13.2,h22,hh11,trivial⟩
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·exact FQ.f3 frk3 21 ⟨h13.1,h14.2,hh11,hh12,trivial⟩
             ·rcases lt_or_ge i (1) with hh13|hh13
              ·rcases lt_or_ge k (2) with hh14|hh14
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·rcases lt_or_ge D (11) with hh18|hh18
                 ·rcases lt_or_ge (g/8) (3) with hh19|hh19
                  ·exact FQ.f14 frk17 19 ⟨bad,h0,h1,h12.1,h13.2,h3,h31,h32,h6,h9,hh0,hh12,hh19,hh5,hh9,trivial⟩
                  ·exact FQ.f9 frk10 1 ⟨h13.1,h2,h26.1,h3,h31,h9,hh13,hh14,hh18,hh19,trivial⟩
                 ·exact FQ.f14 frk17 20 ⟨bad,h0,h1,h12.1,h13.2,h3,h32,h6,h9,hh0,hh12,hh17,hh18,hh5,hh9,trivial⟩
                ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                 ·exact FQ.f3 frk3 22 ⟨h13.1,h14.2,hh17,hh18,trivial⟩
                 ·rcases lt_or_ge (g/8) (6) with hh19|hh19
                  ·exact FQ.f14 frk17 21 ⟨bad,h0,h1,h12.1,h13.2,h3,h31,h32,h6,h9,hh0,hh18,hh19,hh5,hh9,trivial⟩
                  ·rcases lt_or_ge D (23) with hh20|hh20
                   ·exact FQ.f9 frk10 2 ⟨h13.1,h2,h26.1,h3,h31,h9,hh13,hh14,hh19,hh20,trivial⟩
                   ·exact FQ.f13 frk15 28 ⟨bad,h0,h1,h12.1,h14.2,h3,h31,h32,h6,h9,hh0,hh20,hh5,hh9,trivial⟩
               ·rcases lt_or_ge (g/8) (4) with hh15|hh15
                ·exact FQ.f13 frk15 29 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh12,hh14,hh15,trivial⟩
                ·rcases lt_or_ge (g/16) (2) with hh17|hh17
                 ·exact FQ.f3 frk3 23 ⟨h13.1,h14.2,hh15,hh17,trivial⟩
                 ·exact FQ.f12 frk13 33 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh14,hh17,trivial⟩
              ·rcases lt_or_ge g (31) with hh15|hh15
               ·exact FQ.f12 frk13 34 ⟨bad,h1,h26.2,h31,h32,h6,h9,hh0,hh12,hh13,hh15,hh5,trivial⟩
               ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                ·exact FQ.f2 frk1 27 ⟨h13.2,hh15,hh16,trivial⟩
                ·rcases lt_or_ge (g/16) (2) with hh17|hh17
                 ·exact FQ.f3 frk3 24 ⟨h13.1,h14.2,hh16,hh17,trivial⟩
                 ·exact FQ.f12 frk13 35 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh13,hh17,hh5,trivial⟩
           ·exact FQ.f14 frk17 22 ⟨bad,h0,h1,h10,h22,h23,h26.2,h3,h30,h32,h6,h9,hh0,hh2,hh6,trivial⟩
           ·rcases lt_or_ge g (10) with hh11|hh11
            ·exact FQ.f13 frk15 30 ⟨bad,h0,h1,h12.1,h22,h26.2,h32,h6,h9,hh0,hh11,hh2,hh5,hh9,trivial⟩
            ·rcases lt_or_ge (g/8) (2) with hh12|hh12
             ·exact FQ.f2 frk1 28 ⟨h13.2,hh11,hh12,trivial⟩
             ·rcases lt_or_ge (g/16) (1) with hh14|hh14
              ·exact FQ.f3 frk3 25 ⟨h13.1,h14.2,hh12,hh14,trivial⟩
              ·rcases lt_or_ge i (1) with hh15|hh15
               ·rcases lt_or_ge k (2) with hh16|hh16
                ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                 ·rcases lt_or_ge D (11) with hh20|hh20
                  ·rcases lt_or_ge (g/8) (3) with hh21|hh21
                   ·exact FQ.f13 frk15 31 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh14,hh21,hh5,trivial⟩
                   ·exact FQ.f9 frk10 3 ⟨h13.1,h2,h26.1,h3,h31,h9,hh15,hh16,hh20,hh21,trivial⟩
                  ·exact FQ.f14 frk17 23 ⟨bad,h0,h1,h12.1,h13.2,h3,h32,h6,h9,hh0,hh14,hh19,hh20,hh5,hh9,trivial⟩
                 ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                  ·exact FQ.f3 frk3 26 ⟨h13.1,h14.2,hh19,hh20,trivial⟩
                  ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                   ·exact FQ.f13 frk15 32 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh20,hh21,hh5,trivial⟩
                   ·rcases lt_or_ge D (23) with hh22|hh22
                    ·exact FQ.f9 frk10 4 ⟨h13.1,h2,h26.1,h3,h31,h9,hh15,hh16,hh21,hh22,trivial⟩
                    ·exact FQ.f13 frk15 33 ⟨bad,h0,h1,h12.1,h14.2,h3,h31,h32,h6,h9,hh0,hh22,hh5,hh9,trivial⟩
                ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                 ·exact FQ.f13 frk15 34 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh14,hh16,hh17,trivial⟩
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·exact FQ.f3 frk3 27 ⟨h13.1,h14.2,hh17,hh19,trivial⟩
                  ·exact FQ.f12 frk14 0 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh16,hh19,trivial⟩
               ·rcases lt_or_ge g (31) with hh17|hh17
                ·exact FQ.f12 frk14 1 ⟨bad,h1,h26.2,h31,h32,h6,h9,hh0,hh14,hh15,hh17,hh5,trivial⟩
                ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                 ·exact FQ.f2 frk1 29 ⟨h13.2,hh17,hh18,trivial⟩
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·exact FQ.f3 frk3 28 ⟨h13.1,h14.2,hh18,hh19,trivial⟩
                  ·exact FQ.f12 frk14 2 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh15,hh19,hh5,trivial⟩
      ·rcases lt_or_ge k (1) with hh5|hh5
       ·rcases lt_or_ge n (4) with hh6|hh6
        ·exact FQ.f13 frk15 35 ⟨bad,h23,h26.1,h3,h30,h31,h32,h4,h6,h9,hh0,hh2,hh5,hh6,trivial⟩
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact FQ.f2 frk1 30 ⟨h13.2,h22,hh8,trivial⟩
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exact FQ.f3 frk3 29 ⟨h13.1,h14.2,hh8,hh9,trivial⟩
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·rcases lt_or_ge (g/8) (4) with hh11|hh11
             ·exact FQ.f14 frk17 24 ⟨bad,h12.1,h13.2,h26.1,h3,h31,h32,h9,hh0,hh10,hh11,hh3,hh5,hh9,trivial⟩
             ·rcases lt_or_ge (g/16) (2) with hh12|hh12
              ·exact FQ.f3 frk3 30 ⟨h13.1,h14.2,hh11,hh12,trivial⟩
              ·exact FQ.f13 frk16 0 ⟨bad,h12.1,h14.2,h26.1,h3,h31,h32,h9,hh0,hh10,hh12,hh3,hh5,trivial⟩
            ·rcases lt_or_ge (g/8) (4) with hh11|hh11
             ·exact FQ.f14 frk17 25 ⟨bad,h1,h12.1,h13.2,h26.1,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh3,hh9,trivial⟩
             ·rcases lt_or_ge k (0) with hh12|hh12
              ·exact FQ.f14 frk17 26 ⟨bad,h12.1,h13.1,h14.2,h26.1,h3,h31,h32,h4,h9,hh0,hh11,hh12,hh3,trivial⟩
              ·rcases lt_or_ge (g/16) (2) with hh14|hh14
               ·exact FQ.f3 frk3 31 ⟨h13.1,h14.2,hh11,hh14,trivial⟩
               ·exact FQ.f12 frk14 3 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh10,hh12,hh14,trivial⟩
         ·exact FQ.f1 frk0 2 ⟨h22,hh6,trivial⟩
         ·rcases lt_or_ge g (9) with hh8|hh8
          ·exact FQ.f13 frk16 1 ⟨bad,h0,h1,h12.1,h22,h26.1,h3,h32,h9,hh0,hh2,hh3,hh5,hh8,trivial⟩
          ·rcases lt_or_ge (g/8) (2) with hh9|hh9
           ·exact FQ.f2 frk1 31 ⟨h13.2,hh8,hh9,trivial⟩
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·exact FQ.f3 frk3 32 ⟨h13.1,h14.2,hh10,hh9,trivial⟩
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·rcases lt_or_ge (g/8) (4) with hh12|hh12
              ·exact FQ.f14 frk17 27 ⟨bad,h12.1,h13.2,h26.1,h3,h31,h32,h9,hh0,hh10,hh11,hh12,hh3,hh5,trivial⟩
              ·rcases lt_or_ge (g/16) (2) with hh13|hh13
               ·exact FQ.f3 frk3 33 ⟨h13.1,h14.2,hh12,hh13,trivial⟩
               ·exact FQ.f13 frk16 2 ⟨bad,h12.1,h14.2,h26.1,h3,h31,h32,h9,hh0,hh11,hh13,hh3,hh5,trivial⟩
             ·rcases lt_or_ge (g/8) (4) with hh12|hh12
              ·exact FQ.f14 frk17 28 ⟨bad,h1,h12.1,h13.2,h26.1,h3,h31,h32,h6,h9,hh0,hh10,hh11,hh12,hh3,trivial⟩
              ·rcases lt_or_ge k (0) with hh13|hh13
               ·exact FQ.f14 frk17 29 ⟨bad,h12.1,h13.1,h14.2,h26.1,h3,h31,h32,h4,h9,hh0,hh12,hh13,hh3,trivial⟩
               ·rcases lt_or_ge (g/16) (2) with hh15|hh15
                ·exact FQ.f3 frk3 34 ⟨h13.1,h14.2,hh12,hh15,trivial⟩
                ·exact FQ.f12 frk14 4 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh11,hh13,hh15,trivial⟩
       ·rcases lt_or_ge D (4) with hh6|hh6
        ·rcases h22 with h22|h22|h22
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact FQ.f2 frk1 32 ⟨h13.2,h22,hh8,trivial⟩
          ·rcases lt_or_ge (g/16) (1) with hh9|hh9
           ·exact FQ.f3 frk3 35 ⟨h13.1,h14.2,hh8,hh9,trivial⟩
           ·exact FQ.f13 frk16 3 ⟨bad,h0,h1,h13.1,h26.1,h3,h31,h32,h6,h9,hh0,hh6,hh8,hh9,trivial⟩
         ·rcases lt_or_ge ((r-e)/2) (2) with hh8|hh8
          ·exact FQ.f14 frk17 30 ⟨bad,h1,h12.2,h22,h23,h26.2,h30,h31,h32,h4,h6,hh0,hh2,hh5,hh8,trivial⟩
          ·rcases lt_or_ge w (3) with hh9|hh9
           ·rcases h25 with h25|h25
            ·exact FQ.f14 frk17 31 ⟨bad,h0,h1,h12.1,h22,h25,h26.1,h30,h31,h32,h5,hh0,hh2,hh8,hh9,trivial⟩
            ·rcases h21 with h21|h21
             ·exact FQ.f13 frk16 4 ⟨bad,h0,h1,h21,h22,h26.1,h30,h31,h32,h4,h6,hh0,hh2,hh9,trivial⟩
             ·rcases lt_or_ge g (9) with hh12|hh12
              ·exact FQ.f13 frk16 5 ⟨bad,h0,h1,h12.1,h21,h25,h26.1,h32,h9,hh0,hh12,hh2,hh8,hh9,trivial⟩
              ·exact FQ.f13 frk16 6 ⟨bad,h0,h1,h21,h22,h26.1,h30,h32,h4,h6,hh0,hh12,hh2,hh9,trivial⟩
           ·rcases h21 with h21|h21
            ·rcases lt_or_ge (g/8) (2) with hh11|hh11
             ·exact FQ.f2 frk1 33 ⟨h13.2,h21,hh11,trivial⟩
             ·exact FQ.f17 frk21 1 ⟨bad,h0,h1,h13.1,h14.2,h17.2,h18,h22,h24.2,h27.2,h3,h30,h32,h6,h9,hh0,hh1,hh11,trivial⟩
            ·rcases lt_or_ge r (5) with hh11|hh11
             ·exact FQ.f14 frk17 32 ⟨bad,h1,h12.1,h21,h22,h26.2,h3,h30,h32,h9,hh0,hh11,hh2,hh8,hh9,trivial⟩
             ·rcases lt_or_ge w (4) with hh12|hh12
              ·rcases lt_or_ge v (1) with hh13|hh13
               ·rcases lt_or_ge g (9) with hh14|hh14
                ·exact FQ.f12 frk14 5 ⟨bad,h0,h1,h21,h26.1,h32,h6,hh0,hh11,hh12,hh13,hh14,hh2,trivial⟩
                ·exact FQ.f13 frk16 7 ⟨bad,h0,h1,h21,h22,h26.1,h30,h32,h6,hh0,hh12,hh13,hh14,hh2,trivial⟩
               ·exact FQ.f13 frk16 8 ⟨bad,h0,h1,h21,h22,h26.2,h30,h32,h6,h9,hh0,hh13,hh2,hh9,trivial⟩
              ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·exact FQ.f14 frk17 33 ⟨bad,h1,h12.2,h13.2,h21,h26.2,h3,h32,h6,h9,hh0,hh12,hh13,hh14,hh2,trivial⟩
                ·exact FQ.f8 frk9 2 ⟨h12.2,h13.1,h22,h3,h30,h4,h6,hh13,hh14,trivial⟩
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·exact FQ.f14 frk17 34 ⟨bad,h0,h1,h12.1,h13.2,h21,h26.1,h3,h32,h6,h9,hh0,hh13,hh14,hh2,trivial⟩
                ·exact FQ.f14 frk17 35 ⟨bad,h0,h1,h13.1,h14.2,h21,h22,h26.1,h3,h30,h32,h6,h9,hh0,hh14,trivial⟩
         ·exact FQ.f1 frk0 3 ⟨h22,hh6,trivial⟩
        ·rcases h29 with h29|h29
         ·rcases lt_or_ge n (4) with hh9|hh9
          ·rcases lt_or_ge ((r-e)/2) (2) with hh10|hh10
           ·exact FQ.f14 frk18 0 ⟨bad,h1,h12.2,h23,h26.2,h29,h30,h32,h6,hh0,hh10,hh2,hh5,hh6,hh9,trivial⟩
           ·exact FQ.f14 frk18 1 ⟨bad,h0,h1,h12.1,h26.1,h3,h30,h32,h6,h9,hh0,hh10,hh2,hh6,hh9,trivial⟩
          ·rcases h22 with h22|h22|h22
           ·rcases lt_or_ge (g/8) (2) with hh11|hh11
            ·exact FQ.f2 frk1 34 ⟨h13.2,h22,hh11,trivial⟩
            ·rcases lt_or_ge (g/16) (1) with hh12|hh12
             ·exact FQ.f3 frk4 0 ⟨h13.1,h14.2,hh11,hh12,trivial⟩
             ·rcases lt_or_ge D (11) with hh15|hh15
              ·rcases lt_or_ge w (4) with hh17|hh17
               ·rcases lt_or_ge k (2) with hh18|hh18
                ·rcases lt_or_ge (g/8) (3) with hh19|hh19
                 ·exact FQ.f13 frk16 9 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh12,hh19,hh5,trivial⟩
                 ·exact FQ.f13 frk16 10 ⟨bad,h1,h13.1,h26.1,h3,h31,h32,h6,h9,hh0,hh12,hh15,hh18,hh19,trivial⟩
                ·exact FQ.f12 frk14 6 ⟨bad,h0,h1,h26.1,h29,h31,h32,h6,hh0,hh12,hh15,hh17,hh18,trivial⟩
               ·exact FQ.f12 frk14 7 ⟨bad,h0,h1,h26.1,h3,h31,h32,h6,h9,hh0,hh12,hh15,hh17,trivial⟩
              ·rcases lt_or_ge (g/8) (4) with hh16|hh16
               ·exact FQ.f13 frk16 11 ⟨bad,h0,h1,h13.2,h26.2,h29,h32,h6,h9,hh0,hh12,hh15,hh16,hh5,trivial⟩
               ·rcases lt_or_ge (g/16) (2) with hh17|hh17
                ·exact FQ.f3 frk4 1 ⟨h13.1,h14.2,hh16,hh17,trivial⟩
                ·rcases lt_or_ge k (2) with hh19|hh19
                 ·rcases lt_or_ge w (2) with hh20|hh20
                  ·exact FQ.f12 frk14 8 ⟨bad,h0,h1,h14.2,h26.2,h29,h31,h32,h6,hh0,hh17,hh20,hh5,trivial⟩
                  ·rcases lt_or_ge D (23) with hh21|hh21
                   ·rcases lt_or_ge (g/8) (6) with hh22|hh22
                    ·exact FQ.f13 frk16 12 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh17,hh22,hh5,trivial⟩
                    ·exact FQ.f13 frk16 13 ⟨bad,h1,h13.1,h14.2,h26.1,h3,h31,h32,h6,h9,hh0,hh19,hh21,hh22,trivial⟩
                   ·exact FQ.f12 frk14 9 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh20,hh21,hh5,trivial⟩
                 ·exact FQ.f12 frk14 10 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh17,hh19,trivial⟩
           ·exact FQ.f1 frk0 4 ⟨h22,hh9,trivial⟩
           ·rcases lt_or_ge g (10) with hh11|hh11
            ·exact FQ.f12 frk14 11 ⟨bad,h0,h1,h22,h26.2,h29,h32,h6,h9,hh0,hh11,hh2,hh5,trivial⟩
            ·rcases lt_or_ge (g/8) (2) with hh12|hh12
             ·exact FQ.f2 frk1 35 ⟨h13.2,hh11,hh12,trivial⟩
             ·rcases lt_or_ge (g/16) (1) with hh13|hh13
              ·exact FQ.f3 frk4 2 ⟨h13.1,h14.2,hh12,hh13,trivial⟩
              ·rcases lt_or_ge D (11) with hh16|hh16
               ·rcases lt_or_ge w (4) with hh18|hh18
                ·rcases lt_or_ge k (2) with hh19|hh19
                 ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                  ·exact FQ.f13 frk16 14 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh13,hh20,hh5,trivial⟩
                  ·exact FQ.f13 frk16 15 ⟨bad,h1,h13.1,h26.1,h3,h31,h32,h6,h9,hh0,hh13,hh16,hh19,hh20,trivial⟩
                 ·exact FQ.f12 frk14 12 ⟨bad,h0,h1,h26.1,h29,h31,h32,h6,hh0,hh13,hh16,hh18,hh19,trivial⟩
                ·exact FQ.f12 frk14 13 ⟨bad,h0,h1,h26.1,h3,h31,h32,h6,h9,hh0,hh13,hh16,hh18,trivial⟩
               ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                ·exact FQ.f13 frk16 16 ⟨bad,h0,h1,h13.2,h26.2,h29,h32,h6,h9,hh0,hh13,hh16,hh17,hh5,trivial⟩
                ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                 ·exact FQ.f3 frk4 3 ⟨h13.1,h14.2,hh17,hh18,trivial⟩
                 ·rcases lt_or_ge k (2) with hh20|hh20
                  ·rcases lt_or_ge w (2) with hh21|hh21
                   ·exact FQ.f12 frk14 14 ⟨bad,h0,h1,h14.2,h26.2,h29,h31,h32,h6,hh0,hh18,hh21,hh5,trivial⟩
                   ·rcases lt_or_ge D (23) with hh22|hh22
                    ·rcases lt_or_ge (g/8) (6) with hh23|hh23
                     ·exact FQ.f13 frk16 17 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh18,hh23,hh5,trivial⟩
                     ·exact FQ.f13 frk16 18 ⟨bad,h1,h13.1,h14.2,h26.1,h3,h31,h32,h6,h9,hh0,hh20,hh22,hh23,trivial⟩
                    ·exact FQ.f12 frk14 15 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh21,hh22,hh5,trivial⟩
                  ·exact FQ.f12 frk14 16 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh18,hh20,trivial⟩
         ·rcases lt_or_ge ((r-e)/2) (1) with hh9|hh9
          ·exact FQ.f3 frk4 4 ⟨h12.2,h29,h6,hh9,trivial⟩
          ·rcases lt_or_ge n (4) with hh10|hh10
           ·rcases lt_or_ge ((r-e)/2) (2) with hh11|hh11
            ·exact FQ.f14 frk18 2 ⟨bad,h1,h12.2,h23,h26.2,h30,h32,h6,h9,hh0,hh10,hh11,hh2,hh5,hh6,trivial⟩
            ·exact FQ.f14 frk18 3 ⟨bad,h0,h1,h12.1,h26.1,h3,h30,h32,h6,h9,hh0,hh10,hh11,hh2,hh6,trivial⟩
           ·rcases h22 with h22|h22|h22
            ·rcases lt_or_ge (g/8) (2) with hh12|hh12
             ·exact FQ.f2 frk2 0 ⟨h13.2,h22,hh12,trivial⟩
             ·rcases lt_or_ge (g/16) (1) with hh13|hh13
              ·exact FQ.f3 frk4 5 ⟨h13.1,h14.2,hh12,hh13,trivial⟩
              ·rcases lt_or_ge i (1) with hh14|hh14
               ·rcases lt_or_ge k (2) with hh15|hh15
                ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                 ·rcases lt_or_ge D (11) with hh19|hh19
                  ·rcases lt_or_ge (g/8) (3) with hh20|hh20
                   ·exact FQ.f14 frk18 4 ⟨bad,h0,h1,h12.1,h13.2,h3,h31,h32,h6,h9,hh0,hh13,hh20,hh5,hh9,trivial⟩
                   ·exact FQ.f9 frk10 5 ⟨h13.1,h2,h26.1,h3,h31,h9,hh14,hh15,hh19,hh20,trivial⟩
                  ·exact FQ.f14 frk18 5 ⟨bad,h0,h1,h12.1,h13.2,h3,h32,h6,h9,hh0,hh13,hh18,hh19,hh5,hh9,trivial⟩
                 ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                  ·exact FQ.f3 frk4 6 ⟨h13.1,h14.2,hh18,hh19,trivial⟩
                  ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                   ·exact FQ.f14 frk18 6 ⟨bad,h0,h1,h12.1,h13.2,h3,h31,h32,h6,h9,hh0,hh19,hh21,hh5,hh9,trivial⟩
                   ·rcases lt_or_ge D (23) with hh22|hh22
                    ·exact FQ.f9 frk10 6 ⟨h13.1,h2,h26.1,h3,h31,h9,hh14,hh15,hh21,hh22,trivial⟩
                    ·exact FQ.f13 frk16 19 ⟨bad,h0,h1,h12.1,h14.2,h3,h31,h32,h6,h9,hh0,hh22,hh5,hh9,trivial⟩
                ·rcases lt_or_ge (g/8) (4) with hh16|hh16
                 ·exact FQ.f13 frk16 20 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh13,hh15,hh16,trivial⟩
                 ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                  ·exact FQ.f3 frk4 7 ⟨h13.1,h14.2,hh16,hh18,trivial⟩
                  ·exact FQ.f12 frk14 17 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh15,hh18,trivial⟩
               ·rcases lt_or_ge g (31) with hh16|hh16
                ·exact FQ.f12 frk14 18 ⟨bad,h1,h26.2,h31,h32,h6,h9,hh0,hh13,hh14,hh16,hh5,trivial⟩
                ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                 ·exact FQ.f2 frk2 1 ⟨h13.2,hh16,hh17,trivial⟩
                 ·rcases lt_or_ge (g/16) (2) with hh18|hh18
                  ·exact FQ.f3 frk4 8 ⟨h13.1,h14.2,hh17,hh18,trivial⟩
                  ·exact FQ.f12 frk14 19 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh14,hh18,hh5,trivial⟩
            ·exact FQ.f1 frk0 5 ⟨h22,hh10,trivial⟩
            ·rcases lt_or_ge g (10) with hh12|hh12
             ·exact FQ.f13 frk16 21 ⟨bad,h0,h1,h12.1,h22,h26.2,h32,h6,h9,hh0,hh12,hh2,hh5,hh9,trivial⟩
             ·rcases lt_or_ge (g/8) (2) with hh13|hh13
              ·exact FQ.f2 frk2 2 ⟨h13.2,hh12,hh13,trivial⟩
              ·rcases lt_or_ge (g/16) (1) with hh14|hh14
               ·exact FQ.f3 frk4 9 ⟨h13.1,h14.2,hh13,hh14,trivial⟩
               ·rcases lt_or_ge i (1) with hh15|hh15
                ·rcases lt_or_ge k (2) with hh16|hh16
                 ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                  ·rcases lt_or_ge D (11) with hh20|hh20
                   ·rcases lt_or_ge (g/8) (3) with hh21|hh21
                    ·exact FQ.f13 frk16 22 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh14,hh21,hh5,trivial⟩
                    ·exact FQ.f9 frk10 7 ⟨h13.1,h2,h26.1,h3,h31,h9,hh15,hh16,hh20,hh21,trivial⟩
                   ·exact FQ.f14 frk18 7 ⟨bad,h0,h1,h12.1,h13.2,h3,h32,h6,h9,hh0,hh14,hh19,hh20,hh5,hh9,trivial⟩
                  ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                   ·exact FQ.f3 frk4 10 ⟨h13.1,h14.2,hh19,hh20,trivial⟩
                   ·rcases lt_or_ge (g/8) (6) with hh21|hh21
                    ·exact FQ.f13 frk16 23 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh20,hh21,hh5,trivial⟩
                    ·rcases lt_or_ge D (23) with hh22|hh22
                     ·exact FQ.f9 frk10 8 ⟨h13.1,h2,h26.1,h3,h31,h9,hh15,hh16,hh21,hh22,trivial⟩
                     ·exact FQ.f13 frk16 24 ⟨bad,h0,h1,h12.1,h14.2,h3,h31,h32,h6,h9,hh0,hh22,hh5,hh9,trivial⟩
                 ·rcases lt_or_ge (g/8) (4) with hh17|hh17
                  ·exact FQ.f13 frk16 25 ⟨bad,h0,h1,h13.2,h26.2,h31,h32,h6,h9,hh0,hh14,hh16,hh17,trivial⟩
                  ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                   ·exact FQ.f3 frk4 11 ⟨h13.1,h14.2,hh17,hh19,trivial⟩
                   ·exact FQ.f12 frk14 20 ⟨bad,h0,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh16,hh19,trivial⟩
                ·rcases lt_or_ge g (31) with hh17|hh17
                 ·exact FQ.f12 frk14 21 ⟨bad,h1,h26.2,h31,h32,h6,h9,hh0,hh14,hh15,hh17,hh5,trivial⟩
                 ·rcases lt_or_ge (g/8) (4) with hh18|hh18
                  ·exact FQ.f2 frk2 3 ⟨h13.2,hh17,hh18,trivial⟩
                  ·rcases lt_or_ge (g/16) (2) with hh19|hh19
                   ·exact FQ.f3 frk4 12 ⟨h13.1,h14.2,hh18,hh19,trivial⟩
                   ·exact FQ.f12 frk14 22 ⟨bad,h1,h14.2,h26.2,h31,h32,h6,h9,hh0,hh15,hh19,hh5,trivial⟩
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
  have h21 : 0 ≤ g-8 := by omega
  have h22 : 0 ≤ z ∧ 0 ≤ -(z) := by omega
  have h24 : 0 ≤ w-2*g-a+r ∧ 0 ≤ -(w-2*g-a+r) := by omega
  have h25 : 0 ≤ 2*r+i-4*v-w := by omega
  have h26 : 0 ≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have h27 : 0 ≤ -v ∨ 0 ≤ a-1 ∧ 0 ≤ 1-a := by omega
  have h28 : 0 ≤ y := by omega
  have h29 : 0 ≤ -e ∨ 0 ≤ -a ∨ 0 ≤ i-1 ∨ 0 ≤ v-1 ∨ 0 ≤ y-1 := by omega
  by_contra! bad64
  have bad : 0 ≤ -1-((87)*k+(22)*r+(-45)*e+(-37)*w+(-24)*g+(218)*i+(-76)*b+(-124)*v+(16)*(2*D)+(10)*(2*(a/2))+(12)*(16*(g/16))+(18)*y) := by clear * - bad64 yn;omega
  rcases lt_or_ge (a/2) (0) with hh0|hh0
  ·exact FQ.f2 frk2 4 ⟨h10,h15.2,hh0,trivial⟩
  ·rcases lt_or_ge (g/16) (0) with hh1|hh1
   ·exact FQ.f2 frk2 5 ⟨h14.2,h21,hh1,trivial⟩
   ·rcases lt_or_ge u (6) with hh2|hh2
    ·rcases lt_or_ge r (6) with hh3|hh3
     ·exact FQ.f15 frk19 13 ⟨bad,h10,h11,h17.1,h20,h21,h24.1,h28,h3,h4,h6,h9,hh0,hh1,hh2,hh3,trivial⟩
     ·rcases lt_or_ge w (11) with hh4|hh4
      ·rcases lt_or_ge ((r-e)/2) (3) with hh5|hh5
       ·exact FQ.f3 frk4 13 ⟨h12.2,h6,hh3,hh5,trivial⟩
       ·rcases lt_or_ge u (5) with hh6|hh6
        ·rcases lt_or_ge r (7) with hh7|hh7
         ·exact FQ.f16 frk20 1 ⟨bad,h1,h10,h11,h12.1,h17.1,h20,h21,h24.1,h28,h3,h9,hh0,hh1,hh5,hh6,hh7,trivial⟩
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·rcases lt_or_ge (u/2) (2) with hh9|hh9
           ·rcases lt_or_ge w (10) with hh10|hh10
            ·rcases lt_or_ge w (9) with hh11|hh11
             ·rcases lt_or_ge ((r-e)/2) (4) with hh12|hh12
              ·exact FQ.f6 frk7 1 ⟨h10,h12.2,h21,h24.1,h6,hh11,hh12,trivial⟩
              ·rcases lt_or_ge r (9) with hh13|hh13
               ·exact FQ.f14 frk18 8 ⟨bad,h0,h1,h10,h12.1,h20,h24.1,h28,h3,h9,hh0,hh1,hh11,hh12,hh13,trivial⟩
               ·rcases lt_or_ge k (5) with hh14|hh14
                ·rcases lt_or_ge u (2) with hh15|hh15
                 ·rcases lt_or_ge w (8) with hh16|hh16
                  ·rcases lt_or_ge k (4) with hh17|hh17
                   ·rcases lt_or_ge ((r-e)/2) (5) with hh18|hh18
                    ·exact FQ.f14 frk18 9 ⟨bad,h1,h10,h12.2,h20,h21,h24.1,h28,h3,h6,h9,hh0,hh1,hh17,hh18,trivial⟩
                    ·exact FQ.f15 frk19 14 ⟨bad,h0,h1,h10,h12.1,h13.2,h20,h24.1,h28,h3,h6,h9,hh0,hh1,hh18,hh8,trivial⟩
                   ·rcases h27 with h27|h27
                    ·exact FQ.f13 frk16 26 ⟨bad,h0,h1,h10,h20,h24.1,h27,h28,h6,hh0,hh1,hh13,hh16,hh17,trivial⟩
                    ·exact FQ.f13 frk16 27 ⟨bad,h0,h1,h15.2,h20,h21,h24.1,h27.1,h28,h6,h9,hh1,hh16,hh17,trivial⟩
                  ·exact FQ.f16 frk20 2 ⟨bad,h0,h1,h11,h13.2,h15.2,h17.1,h20,h24.2,h28,h3,h6,h9,hh1,hh15,hh16,hh8,trivial⟩
                 ·exact FQ.f5 frk6 4 ⟨h17.2,h22.2,hh11,hh13,hh14,hh15,trivial⟩
                ·exact FQ.f13 frk16 28 ⟨bad,h0,h1,h13.2,h20,h28,h6,h9,hh0,hh1,hh11,hh13,hh14,hh8,trivial⟩
             ·rcases lt_or_ge i (1) with hh12|hh12
              ·rcases h29 with h29|h29|h29|h29|h29
               ·exact FQ.f16 frk20 3 ⟨bad,h0,h1,h11,h13.2,h17.1,h19.2,h20,h28,h29,h3,h9,hh0,hh1,hh11,hh8,hh9,trivial⟩
               ·exact FQ.f12 frk14 23 ⟨h11,h13.2,h17.1,h19.2,h2,h24.2,h29,h3,h9,hh11,hh12,hh8,hh9,trivial⟩
               ·exact FQ.f1 frk0 6 ⟨h29,hh12,trivial⟩
               ·exact FQ.f16 frk20 4 ⟨bad,h0,h1,h11,h13.2,h17.1,h19.2,h20,h28,h29,h6,h9,hh0,hh1,hh11,hh8,hh9,trivial⟩
               ·rcases lt_or_ge ((r-e)/2) (4) with hh14|hh14
                ·exact FQ.f11 frk12 16 ⟨h11,h12.2,h17.1,h19.2,h2,h3,h6,h9,hh11,hh12,hh14,hh9,trivial⟩
                ·exact FQ.f15 frk19 15 ⟨bad,h0,h1,h12.1,h13.2,h15.2,h20,h24.2,h29,h3,h6,h9,hh1,hh11,hh14,hh8,trivial⟩
              ·rcases lt_or_ge k (4) with hh13|hh13
               ·exact FQ.f13 frk16 29 ⟨bad,h10,h20,h24.1,h28,h3,h4,h6,h9,hh0,hh1,hh11,hh13,hh7,trivial⟩
               ·exact FQ.f13 frk16 30 ⟨bad,h1,h10,h20,h24.1,h28,h4,h6,hh0,hh1,hh10,hh12,hh13,hh7,trivial⟩
            ·exact FQ.f17 frk21 2 ⟨bad,h0,h1,h11,h13.2,h15.2,h17.1,h19.2,h20,h24.2,h28,h3,h6,h9,hh1,hh10,hh8,hh9,trivial⟩
           ·rcases h29 with h29|h29|h29|h29|h29
            ·exact FQ.f16 frk20 5 ⟨bad,h0,h1,h13.2,h17.2,h18,h22.2,h28,h29,h3,h9,hh0,hh1,hh6,hh7,hh8,hh9,trivial⟩
            ·exact FQ.f17 frk21 3 ⟨bad,h0,h1,h13.2,h17.2,h18,h19.1,h22.2,h24.2,h28,h29,h6,h9,hh0,hh1,hh7,hh8,hh9,trivial⟩
            ·exact FQ.f16 frk20 6 ⟨bad,h1,h10,h17.2,h18,h19.1,h22.2,h24.1,h28,h29,h6,h9,hh0,hh1,hh4,hh7,hh9,trivial⟩
            ·exact FQ.f16 frk20 7 ⟨bad,h0,h1,h10,h11,h17.1,h18,h21,h24.1,h28,h29,h6,h9,hh0,hh1,hh6,hh9,trivial⟩
            ·exact FQ.f16 frk20 8 ⟨bad,h0,h1,h13.2,h17.2,h18,h22.2,h29,h3,h6,h9,hh0,hh1,hh6,hh7,hh8,hh9,trivial⟩
          ·exact FQ.f14 frk18 10 ⟨bad,h0,h1,h10,h13.1,h14.2,h20,h24.1,h28,h3,h6,h9,hh0,hh4,hh8,trivial⟩
        ·rcases h27 with h27|h27
         ·exact FQ.f16 frk20 9 ⟨bad,h0,h1,h10,h12.1,h17.2,h20,h22.2,h24.1,h27,h28,hh0,hh1,hh3,hh4,hh5,hh6,trivial⟩
         ·exact FQ.f16 frk20 10 ⟨bad,h0,h1,h12.1,h15.2,h17.2,h20,h22.2,h24.1,h27.1,h28,h6,h9,hh1,hh4,hh5,hh6,trivial⟩
      ·rcases lt_or_ge k (6) with hh5|hh5
       ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
        ·exact FQ.f3 frk4 14 ⟨h12.2,h6,hh3,hh6,trivial⟩
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·exact FQ.f5 frk6 5 ⟨h2,h3,h9,hh4,hh5,hh7,trivial⟩
         ·rcases lt_or_ge (g/8) (2) with hh8|hh8
          ·exact FQ.f15 frk19 16 ⟨bad,h1,h12.1,h13.2,h15.2,h20,h24.2,h28,h3,h6,h9,hh1,hh4,hh6,hh7,hh8,trivial⟩
          ·exact FQ.f14 frk18 11 ⟨bad,h1,h10,h13.1,h14.2,h20,h24.1,h28,h3,h6,h9,hh0,hh5,hh7,hh8,trivial⟩
       ·rcases lt_or_ge (g/8) (2) with hh7|hh7
        ·rcases h27 with h27|h27
         ·exact FQ.f16 frk20 11 ⟨bad,h0,h1,h11,h13.2,h15.2,h17.1,h20,h24.2,h27,h28,h6,hh1,hh2,hh4,hh5,hh7,trivial⟩
         ·exact FQ.f8 frk9 3 ⟨h11,h13.2,h17.1,h24.2,h27.2,hh2,hh4,hh5,hh7,trivial⟩
        ·rcases lt_or_ge k (9) with hh8|hh8
         ·exact FQ.f14 frk18 12 ⟨bad,h0,h1,h10,h13.1,h14.2,h20,h24.1,h28,h3,h6,h9,hh0,hh7,hh8,trivial⟩
         ·exact FQ.f16 frk20 12 ⟨bad,h0,h1,h10,h11,h13.1,h14.2,h17.1,h20,h24.1,h28,h6,h9,hh0,hh2,hh7,hh8,trivial⟩
    ·rcases lt_or_ge (u/2) (3) with hh3|hh3
     ·exact FQ.f2 frk2 6 ⟨h19.2,hh2,hh3,trivial⟩
     ·rcases lt_or_ge w (12) with hh4|hh4
      ·exact FQ.f16 frk20 13 ⟨bad,h0,h1,h10,h17.2,h18,h22.2,h24.1,h25,h26,h28,h6,hh0,hh1,hh2,hh3,hh4,trivial⟩
      ·rcases lt_or_ge (g/8) (2) with hh6|hh6
       ·exact FQ.f17 frk21 4 ⟨bad,h0,h1,h13.2,h15.2,h17.2,h18,h22.2,h24.2,h26,h28,h6,h9,hh1,hh2,hh3,hh4,hh6,trivial⟩
       ·rcases lt_or_ge (g/16) (1) with hh7|hh7
        ·exact FQ.f3 frk4 15 ⟨h13.1,h14.2,hh6,hh7,trivial⟩
        ·exact FQ.f13 frk16 31 ⟨bad,h0,h1,h10,h14.2,h20,h24.1,h26,h28,h3,h6,h9,hh0,hh7,trivial⟩
end ProximityPrize.SubmissionBinaryLower.T60
