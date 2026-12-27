import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 112854 (.v 1))) (.mul (-105947) (.v 2))) (.mul 36667 (.v 3))) (.mul 50895 (.sub (.v 4) (.v 5)))) (.mul (-87551) (.v 6))) (.mul (-26021) (.sub (.v 7) (.v 5)))) (.mul 5902 (.v 8))) (.mul 99984 (.v 9))) (.mul 4 (.v 10))) (.mul 3129 (.v 11))) (.mul 1507 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 16) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.mul 0 (.k 16)) (.v 13)





private noncomputable def fr22:FQ.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr24:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr25:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr26:FQ.R:=.le (.mul (-4) (.k 16)) (.v 12)
private noncomputable def fr27:FQ.R:=.le (.mul (-3) (.k 16)) (.v 13)

private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr30:FQ.R:=.le (.mul (-8) (.k 16)) (.v 12)
private noncomputable def fr31:FQ.R:=.le (.mul (-6) (.k 16)) (.v 13)

private noncomputable def fr33:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr34:FQ.R:=.le (.mul (-12) (.k 16)) (.v 12)

private noncomputable def fr36:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def fr39:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr42:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr44:FQ.R:=.le (.mul (-2) (.k 16)) (.v 13)
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def fr48:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr49:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 112854 (.v 1))) (.mul (-105947) (.v 2))) (.mul 36667 (.v 3))) (.mul 50895 (.sub (.v 4) (.v 5)))) (.mul (-87551) (.v 6))) (.mul (-26021) (.sub (.v 7) (.v 5)))) (.mul 5902 (.v 8))) (.mul 75113 (.v 6))) (.mul 99984 (.v 9))) (.mul (-26088) (.v 14))) (.mul 4 (.v 10))) (.mul 3129 (.v 11))) (.mul 1507 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr51:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr52:FQ.R:=.le (.sub (.v 14) (.k 16)) (.v 8)
private noncomputable def fr53:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def fr54:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def fr55:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr57:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr58:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr59:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr60:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr62:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def fr63:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def fr64:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr65:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def fr66:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr67:FQ.R:=.eq (.v 14) (.mul 3 (.k 16))
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr69:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr70:FQ.R:=.le (.mul 4 (.k 16)) (.v 14)
private noncomputable def fr71:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)

private noncomputable def fr73:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr75:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 12)
private noncomputable def fr76:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr78:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr80:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr81:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr82:FQ.R:=.le (.mul (-5) (.k 16)) (.v 12)
private noncomputable def fr83:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr84:FQ.R:=.le (.v 16) (.k 16)
private noncomputable def fr85:FQ.R:=.le (.mul (-4) (.k 16)) (.v 13)
private noncomputable def fr86:FQ.R:=.le (.mul 2 (.k 16)) (.v 11)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def fr88:FQ.R:=.le (.mul 6 (.k 16)) (.v 13)
private noncomputable def fr89:FQ.R:=.le (.v 15) (.k 16)
private noncomputable def fr90:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def fr92:FQ.R:=.le (.v 16) (.mul 2 (.k 16))
private noncomputable def fr93:FQ.R:=.le (.v 15) (.mul 2 (.k 16))
private noncomputable def fr94:FQ.R:=.le (.mul 9 (.k 16)) (.v 12)
private noncomputable def fr95:FQ.R:=.le (.v 16) (.mul 3 (.k 16))
private noncomputable def fr96:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr97:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 11)

private noncomputable def fr99:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr100:FQ.R:=.le (.v 15) (.mul 3 (.k 16))
private noncomputable def fr101:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr102:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr104:FQ.R:=.eq (.v 14) (.k 16)
private noncomputable def fr105:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 11)
private noncomputable def fr106:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr107:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr108:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr109:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr110:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 17))) (.v 12)
private noncomputable def fr111:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 11)
private noncomputable def fr112:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr113:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr115:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr116:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def fr117:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr118:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr119:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def fr123:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr124:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 15)) (.v 4))
private noncomputable def fr125:FQ.R:=.le (.mul (-9) (.k 16)) (.v 12)
private noncomputable def fr126:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))



private noncomputable def fr130:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr131:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr132:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr133:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def fr135:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def fr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr137:FQ.R:=.le (.mul (-6) (.k 16)) (.v 12)
private noncomputable def fr138:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr139:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr140:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def fr141:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr142:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 0)
private noncomputable def fr143:FQ.R:=.le (.v 1) (.k 14)
private noncomputable def fr144:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr145:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr146:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr148:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr149:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr150:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr152:FQ.R:=.le (.mul (-3) (.k 16)) (.v 12)
private noncomputable def fr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr154:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr155:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def fr157:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def fr158:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.mul 0 (.k 16)) (.v 12)
private noncomputable def fr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr161:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr162:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr164:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr166:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr167:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr168:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr169:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr170:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr172:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr173:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr174:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def fr175:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr176:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr178:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def fr179:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr180:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def fr181:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr183:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr184:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr186:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr187:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr188:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr189:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def fr191:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr192:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr193:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def fr194:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr195:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr196:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr197:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 0))
private noncomputable def fr198:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr199:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr200:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr201:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr202:FQ.R:=.le (.v 9) (.k 71)
private noncomputable def fr203:FQ.R:=.le (.v 5) (.k 22)
private noncomputable def fr204:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
private noncomputable def fr205:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr206:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr207:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 4)) (.k 0)
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr209:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def fr210:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def fr212:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr213:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr214:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def fr215:FQ.R:=.le (.v 9) (.k 231)

private noncomputable def fr217:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr218:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr219:FQ.R:=.eq (.v 14) (.mul 2 (.k 16))
private noncomputable def fr220:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 16))
private noncomputable def fr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 16))
private noncomputable def fr222:FQ.R:=.le (.mul 11 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr223:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def fr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def fr225:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr62,fr63],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr23,fr140,fr141,fr126,fr142,fr143],[4,8,(-4),1,4,8]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr4,fr36,fr37,fr38,fr39],[4,4,4,1,4]⟩,⟨[fr4,fr205,fr140,fr206,fr207,fr208,fr209],[1,1,4,(-2),1,1,3]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr130,fr3,fr59,fr4,fr131,fr156,fr157,fr164],[4,14,6,2,2,1,4,6]⟩,⟨[fr4,fr173,fr167,fr174,fr175,fr176,fr177,fr178],[3,3,5,6,1,(-1),1,9]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr59,fr114,fr4,fr115,fr116,fr117,fr118,fr119],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr59,fr114,fr4,fr115,fr116,fr117,fr118,fr120],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr59,fr114,fr4,fr115,fr116,fr118,fr153,fr154],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr186,fr187,fr188,fr189,fr190,fr191,fr192,fr193],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr4,fr194,fr195,fr175,fr176,fr196,fr197],[3,1,3,1,2,2,1]⟩,⟨[fr186,fr187,fr188,fr189,fr213,fr191,fr192,fr214],[14,4,12,8,3,6,6,12]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr130,fr3,fr59,fr1,fr4,fr131,fr132,fr133,fr134,fr135],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr130,fr3,fr1,fr4,fr132,fr155,fr133,fr156,fr157,fr158],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr23,fr4,fr198,fr116,fr199,fr188,fr190,fr200,fr201,fr202,fr203],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[fr23,fr4,fr198,fr116,fr199,fr188,fr213,fr200,fr201,fr215,fr203],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,11804,74632,138354,25711,11,8,449706,199968,49759,125343,(-73312),6258,3014,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15,fr16],[2,11804,74632,138354,25711,11,449706,199968,49759,125343,(-73312),6258,3014,8,4]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr23,fr4,fr6,fr24,fr7,fr8,fr10,fr25,fr26,fr27],[4,23608,12516,149264,77716,44,51400,16,99452,700376,399936,250752,(-36667),6028,8]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr23,fr4,fr24,fr7,fr8,fr10,fr25,fr26,fr15,fr16],[4,23608,12516,149264,77716,44,51400,99452,700376,399936,250752,(-36667),6028,16,8]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr23,fr4,fr6,fr24,fr7,fr8,fr10,fr29,fr30,fr31],[4,23608,12516,149264,77716,44,51400,16,99452,700376,399936,250752,(-36667),6028,8]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr23,fr4,fr6,fr24,fr7,fr8,fr10,fr33,fr34,fr31],[4,23608,12516,149264,77716,44,51400,16,99452,700376,399936,250752,36667,6028,8]⟩,⟨[fr0,fr1,fr22,fr40,fr2,fr4,fr5,fr6,fr7,fr8,fr41,fr42,fr43,fr44,fr45],[4,23608,12516,77672,238716,134984,83584,16,700376,399936,89452,6028,(-12959),8,183080]⟩,⟨[fr0,fr1,fr22,fr40,fr2,fr4,fr5,fr7,fr8,fr41,fr42,fr43,fr15,fr16,fr45],[4,23608,12516,77672,238716,134984,83584,700376,399936,89452,6028,(-12959),16,8,183080]⟩,⟨[fr0,fr1,fr22,fr40,fr2,fr4,fr5,fr6,fr7,fr8,fr41,fr46,fr42,fr47,fr48],[4,23608,12516,260752,55636,134984,83584,16,700376,399936,89452,183080,6028,32803,8]⟩]
private theorem frk10:FQ.allOk 14 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr49,fr22,fr40,fr2,fr50,fr4,fr5,fr6,fr7,fr8,fr51,fr52,fr53,fr54,fr48,fr55],[1,3129,12438,4513,38901,20779,7929,4,249325,99984,74231,5902,45420,1507,2,32803]⟩,⟨[fr49,fr22,fr40,fr59,fr4,fr5,fr6,fr7,fr8,fr51,fr52,fr53,fr54,fr60,fr31,fr55],[4,12516,49752,33816,134984,83584,16,756012,399936,55636,23608,285416,6028,12959,8,183080]⟩,⟨[fr49,fr22,fr40,fr59,fr4,fr5,fr6,fr7,fr8,fr51,fr52,fr53,fr25,fr34,fr31,fr55],[4,12516,49752,33816,134984,83584,16,756012,399936,55636,23608,285416,5125,6028,8,183080]⟩,⟨[fr49,fr22,fr40,fr2,fr4,fr5,fr6,fr7,fr8,fr51,fr64,fr25,fr34,fr65,fr66,fr31],[4,12516,49752,149264,134984,83584,16,789828,399936,89452,183080,5125,6028,102336,(-23608),8]⟩,⟨[fr49,fr22,fr40,fr2,fr4,fr5,fr6,fr7,fr8,fr51,fr64,fr25,fr34,fr67,fr68,fr31],[12,37548,149256,447792,404952,250752,48,2369484,1199808,268356,549240,15375,18084,(-283400),23608,24]⟩,⟨[fr49,fr22,fr40,fr4,fr5,fr6,fr7,fr8,fr51,fr69,fr25,fr34,fr70,fr71,fr55,fr31],[4,12516,83568,134984,83584,16,756012,399936,55636,33816,5125,6028,261808,23608,183080,8]⟩,⟨[fr49,fr2,fr4,fr5,fr6,fr7,fr8,fr51,fr52,fr69,fr64,fr73,fr74,fr75,fr12,fr31],[4,201848,134984,83584,16,737244,399936,36868,23608,52584,80744,102336,12959,6028,12516,8]⟩,⟨[fr49,fr22,fr40,fr2,fr4,fr6,fr7,fr8,fr51,fr52,fr64,fr73,fr76,fr75,fr33,fr31],[4,12516,31000,400016,51400,16,1124164,399936,423788,23608,80744,18752,250752,6028,54751,8]⟩,⟨[fr49,fr22,fr40,fr2,fr4,fr6,fr7,fr8,fr51,fr52,fr64,fr73,fr76,fr78,fr26,fr31],[4,12516,31000,400016,51400,16,1124164,399936,423788,23608,80744,18752,250752,36667,6028,8]⟩,⟨[fr49,fr22,fr40,fr2,fr4,fr6,fr7,fr8,fr51,fr52,fr64,fr73,fr76,fr80,fr34,fr31],[4,12516,31000,400016,51400,16,1124164,399936,423788,23608,80744,18752,250752,36667,6028,8]⟩,⟨[fr49,fr1,fr2,fr101,fr4,fr5,fr6,fr24,fr7,fr8,fr81,fr103,fr104,fr87,fr94,fr88],[10,59020,373160,44301,248858,120358,40,124380,1750940,999840,51250,289019,260880,31290,15070,20]⟩,⟨[fr49,fr1,fr22,fr3,fr4,fr5,fr6,fr7,fr8,fr69,fr104,fr136,fr137,fr85,fr138,fr139],[4,23608,12516,750356,276280,224880,16,700376,399936,274624,104352,(-30199),6028,8,324376,423888]⟩,⟨[fr49,fr1,fr22,fr40,fr2,fr4,fr6,fr7,fr8,fr104,fr136,fr137,fr85,fr144,fr145,fr146],[4,23608,12516,49752,400016,51400,16,700376,399936,104352,26021,6028,8,250752,423788,99496]⟩,⟨[fr49,fr1,fr22,fr40,fr59,fr4,fr6,fr7,fr8,fr104,fr159,fr160,fr16,fr161,fr162,fr163],[4,23608,12516,49752,423788,51400,16,700376,399936,104352,6028,(-36667),8,350248,250752,823804]⟩,⟨[fr49,fr1,fr22,fr3,fr4,fr5,fr6,fr7,fr8,fr69,fr104,fr160,fr159,fr16,fr165,fr166],[4,23608,12516,750356,276280,224880,16,700376,399936,274624,104352,(-30199),6028,8,324376,423888]⟩,⟨[fr49,fr1,fr22,fr167,fr2,fr4,fr6,fr7,fr8,fr104,fr160,fr159,fr16,fr165,fr168,fr145],[4,23608,12516,49744,400016,51400,16,700376,399936,104352,26021,6028,8,99496,250752,423788]⟩]
private theorem frk11:FQ.allOk 15 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr49,fr22,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr52,fr53,fr57,fr54,fr48,fr58],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23608,138952,5341,6028,8,109848]⟩,⟨[fr49,fr22,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr52,fr53,fr57,fr54,fr31,fr58],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23608,138952,5349,6028,8,109848]⟩,⟨[fr49,fr22,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr52,fr53,fr25,fr34,fr31,fr58],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23608,138952,23433,6028,8,109848]⟩,⟨[fr49,fr22,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr25,fr34,fr70,fr71,fr58,fr31],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23433,6028,115344,23608,109848,8]⟩,⟨[fr49,fr1,fr40,fr59,fr4,fr5,fr6,fr7,fr8,fr51,fr53,fr81,fr12,fr89,fr82,fr90,fr85],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,3129,22885,1507,22885,2]⟩,⟨[fr49,fr1,fr40,fr59,fr4,fr5,fr6,fr7,fr8,fr51,fr53,fr81,fr12,fr82,fr90,fr89,fr85],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,3129,1507,22885,22885,2]⟩,⟨[fr49,fr1,fr40,fr59,fr4,fr5,fr6,fr7,fr8,fr51,fr53,fr81,fr93,fr86,fr91,fr90,fr16],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,22885,3129,1507,22885,2]⟩,⟨[fr49,fr1,fr40,fr59,fr4,fr5,fr6,fr7,fr8,fr51,fr53,fr81,fr86,fr91,fr90,fr93,fr16],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,3129,1507,22885,22885,2]⟩,⟨[fr49,fr1,fr40,fr4,fr5,fr6,fr7,fr8,fr51,fr53,fr69,fr81,fr86,fr91,fr90,fr93,fr16],[1,5902,20892,33746,20896,4,189003,99984,13909,65452,8454,5125,3129,1507,22885,22885,2]⟩,⟨[fr49,fr1,fr40,fr4,fr5,fr6,fr7,fr8,fr51,fr53,fr69,fr81,fr86,fr94,fr90,fr100,fr16],[1,5902,20892,33746,20896,4,189003,99984,13909,65452,8454,5125,3129,1507,22885,22885,2]⟩,⟨[fr49,fr1,fr40,fr3,fr4,fr5,fr6,fr7,fr8,fr53,fr69,fr123,fr124,fr29,fr12,fr125,fr31],[4,23608,10336,127444,281448,10352,16,700376,399936,115344,70432,109848,(-109848),23433,12516,6028,8]⟩,⟨[fr49,fr1,fr22,fr40,fr2,fr4,fr5,fr6,fr147,fr53,fr124,fr136,fr137,fr85,fr148,fr149,fr150],[4,23608,12516,49752,39416,171600,120200,16,399936,115344,(-109848),23433,6028,8,(-57012),(-109848),99496]⟩,⟨[fr49,fr1,fr40,fr3,fr4,fr5,fr6,fr7,fr8,fr53,fr69,fr123,fr124,fr151,fr12,fr152,fr44],[4,23608,10336,127444,281448,10352,16,700376,399936,115344,70432,109848,(-109848),23433,12516,6028,8]⟩,⟨[fr49,fr1,fr22,fr2,fr4,fr6,fr147,fr69,fr124,fr104,fr160,fr159,fr16,fr165,fr148,fr149,fr150],[4,23608,12516,951264,51400,16,399936,551248,250752,605856,(-36667),6028,8,601000,(-127460),250752,99496]⟩,⟨[fr49,fr1,fr167,fr2,fr4,fr6,fr96,fr169,fr124,fr170,fr104,fr171,fr12,fr26,fr27,fr145,fr172],[12,70824,101496,348296,154200,48,99496,250752,652760,99496,615568,(-110001),37548,18084,24,773884,1199808]⟩,⟨[fr49,fr1,fr4,fr6,fr147,fr8,fr124,fr104,fr171,fr12,fr26,fr27,fr145,fr179,fr180,fr181,fr161],[4,23608,51400,16,350188,49748,200008,504368,(-73983),12516,6028,8,223780,200008,350264,149264,649768]⟩,⟨[fr49,fr1,fr167,fr2,fr4,fr6,fr147,fr8,fr124,fr104,fr171,fr12,fr26,fr27,fr145,fr185,fr165],[4,23608,49744,400016,51400,16,350188,49748,125376,355104,(-36667),12516,6028,8,423788,125376,224872]⟩,⟨[fr49,fr1,fr40,fr2,fr56,fr4,fr6,fr147,fr8,fr124,fr104,fr171,fr12,fr26,fr27,fr145,fr184],[2,11804,24876,200008,24874,25700,8,175094,24874,(-24874),2428,19229,6258,3014,4,211894,150250]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr49,fr1,fr167,fr2,fr4,fr6,fr147,fr8,fr169,fr124,fr104,fr171,fr12,fr26,fr27,fr145,fr204],[12,70824,200992,149304,154200,48,1050564,149244,350248,1050744,1013552,(-110001),37548,18084,24,1271364,298488]⟩,⟨[fr49,fr1,fr40,fr2,fr4,fr6,fr147,fr124,fr170,fr104,fr171,fr12,fr26,fr27,fr148,fr149,fr150],[12,70824,149256,599048,154200,48,1199808,151256,601000,615568,(-110001),37548,18084,24,(-1132636),151256,298488]⟩,⟨[fr49,fr1,fr22,fr167,fr2,fr4,fr6,fr96,fr169,fr124,fr170,fr104,fr80,fr30,fr31,fr145,fr172],[12,70824,37548,101496,348296,154200,48,99496,250752,652760,99496,615568,110001,18084,24,773884,1199808]⟩,⟨[fr49,fr1,fr22,fr4,fr6,fr147,fr8,fr124,fr104,fr80,fr30,fr31,fr145,fr179,fr180,fr210,fr161],[4,23608,12516,51400,16,350188,49748,200008,504368,73983,6028,8,223780,200008,350264,149264,649768]⟩,⟨[fr49,fr1,fr22,fr167,fr2,fr4,fr6,fr147,fr8,fr124,fr104,fr80,fr30,fr31,fr145,fr185,fr165],[4,23608,12516,49744,400016,51400,16,350188,49748,125376,355104,36667,6028,8,423788,125376,224872]⟩,⟨[fr49,fr1,fr22,fr40,fr2,fr56,fr4,fr6,fr147,fr8,fr124,fr104,fr211,fr30,fr31,fr145,fr212],[2,11804,6258,24876,200008,24874,25700,8,175094,24874,(-24874),2428,19229,3014,4,211894,150250]⟩,⟨[fr49,fr1,fr22,fr167,fr2,fr4,fr6,fr147,fr8,fr169,fr124,fr104,fr80,fr30,fr31,fr145,fr204],[12,70824,37548,200992,149304,154200,48,1050564,149244,350248,1050744,1013552,110001,18084,24,1271364,298488]⟩,⟨[fr49,fr1,fr22,fr40,fr2,fr4,fr6,fr147,fr124,fr170,fr104,fr80,fr30,fr31,fr148,fr149,fr150],[12,70824,37548,149256,599048,154200,48,1199808,151256,601000,615568,110001,18084,24,(-1132636),151256,298488]⟩,⟨[fr49,fr1,fr22,fr2,fr4,fr6,fr7,fr8,fr69,fr169,fr124,fr170,fr217,fr104,fr34,fr218,fr31],[12,70824,37548,449792,154200,48,2101128,1199808,2000,113550,340650,317341,18853,615568,18084,110001,24]⟩,⟨[fr49,fr22,fr40,fr3,fr4,fr5,fr6,fr7,fr8,fr69,fr123,fr124,fr219,fr66,fr152,fr44,fr220],[4,12516,10336,127444,281448,10352,16,700376,399936,70432,109848,(-109848),(-138952),(-23608),6028,8,23433]⟩,⟨[fr49,fr40,fr3,fr4,fr5,fr6,fr7,fr8,fr69,fr123,fr124,fr219,fr66,fr152,fr44,fr221,fr12],[4,10336,127444,281448,10352,16,700376,399936,70432,109848,(-109848),(-138952),(-23608),6028,8,23433,12516]⟩,⟨[fr49,fr22,fr40,fr2,fr4,fr5,fr6,fr7,fr8,fr169,fr124,fr170,fr219,fr66,fr152,fr44,fr222],[16,50064,14536,597056,218502,12902,64,2801504,1599744,184472,553416,410886,691920,(-94432),24112,32,140217]⟩,⟨[fr49,fr22,fr40,fr3,fr4,fr5,fr6,fr7,fr8,fr69,fr123,fr124,fr67,fr68,fr152,fr44,fr223],[12,37548,31008,382332,844344,31056,48,2101128,1199808,211296,329544,(-329544),(-393248),23608,18084,24,70299]⟩,⟨[fr49,fr167,fr2,fr4,fr5,fr6,fr7,fr8,fr169,fr123,fr170,fr67,fr68,fr152,fr44,fr224,fr12],[48,509808,130920,2315754,38706,192,8404512,4799232,276708,830124,402534,(-43472),94432,72336,96,(-5589),150192]⟩,⟨[fr49,fr22,fr2,fr4,fr6,fr7,fr8,fr69,fr169,fr124,fr170,fr217,fr67,fr68,fr152,fr44,fr225],[12,37548,449792,154200,48,2101128,1199808,2000,113550,340650,317341,18853,568352,23608,18084,24,110001]⟩,⟨[fr49,fr22,fr167,fr2,fr4,fr5,fr6,fr7,fr8,fr52,fr69,fr169,fr123,fr170,fr71,fr152,fr44],[2,6258,18758,7318,97887,1147,8,350188,199968,4816,3726,11840,35520,15375,6988,3014,4]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr49,fr1,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr53,fr81,fr12,fr82,fr83,fr84,fr85],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,6258,3014,13731,13731,4]⟩,⟨[fr49,fr1,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr53,fr81,fr86,fr91,fr83,fr92,fr16],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,6258,3014,13731,13731,4]⟩,⟨[fr49,fr1,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr53,fr81,fr86,fr94,fr83,fr95,fr16],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,6258,3014,13731,13731,4]⟩,⟨[fr49,fr1,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr53,fr81,fr95,fr86,fr94,fr83,fr16],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,13731,6258,3014,13731,4]⟩,⟨[fr49,fr1,fr2,fr56,fr101,fr4,fr5,fr6,fr7,fr8,fr102,fr81,fr103,fr97,fr104,fr94,fr83,fr88],[10,59020,123620,125160,19269,340642,212142,40,1875320,999840,124380,134690,105451,31290,10560,15070,31290,20]⟩,⟨[fr49,fr2,fr101,fr4,fr5,fr6,fr7,fr8,fr102,fr52,fr108,fr103,fr111,fr65,fr112,fr113,fr90,fr106],[2,19140,2737,56893,31193,8,375064,199968,24876,11804,5125,33311,6258,20860,4,3014,6266,9042]⟩,⟨[fr49,fr1,fr40,fr2,fr4,fr6,fr147,fr8,fr182,fr183,fr124,fr104,fr171,fr12,fr26,fr27,fr145,fr184],[2,11804,24876,200008,25700,8,175094,24874,24874,24874,(-24874),2428,19229,6258,3014,4,211894,150250]⟩,⟨[fr49,fr1,fr22,fr40,fr2,fr4,fr6,fr147,fr8,fr182,fr183,fr124,fr104,fr211,fr30,fr31,fr145,fr212],[2,11804,6258,24876,200008,25700,8,175094,24874,24874,24874,(-24874),2428,19229,3014,4,211894,150250]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr49,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr52,fr108,fr12,fr97,fr65,fr109,fr110,fr83,fr107],[2,24876,19708,28506,54924,62367,36667,8,350188,199968,11804,23433,1577,4681,69476,4,3014,4689,9042]⟩,⟨[fr49,fr2,fr23,fr56,fr4,fr5,fr6,fr24,fr7,fr8,fr52,fr81,fr103,fr97,fr65,fr109,fr110,fr83,fr99],[6,94452,3459,75192,227540,150440,24,74628,1050564,599904,35412,80878,16961,18774,137772,12,9042,18798,27126]⟩,⟨[fr49,fr40,fr2,fr3,fr56,fr4,fr5,fr6,fr7,fr8,fr52,fr108,fr97,fr105,fr65,fr109,fr110,fr106,fr107],[14,174132,125340,174310,365544,436569,256669,56,2451316,1399776,82628,157723,15714,28092,511564,28,21098,15770,91386]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_joint_01:MixRules62 .psi 16 ⟨100004,112854,-105947,36667,50895,-87551,-26021,0,5902,75113,0,99984,-26088,4,3129,0,1507⟩ 2:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so un ut ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 re un ut erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ez z0x1 d0x0 d0x2 d1x0
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so un ut ez z0x1 d0x0 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ez kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.cz un ut uv cm hg z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x1 d0x0 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x0 z0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 5 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 6 ζ h.q.hi h.b0 h.so h.cz un ut uv cm ie gr her z0x0 z0x2 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv hg ie hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv hg ie hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut ue hk rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut ue hk rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut ue hk rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 10 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz re un ut hk rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz re un ut cm hk rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hi h.q.hs h.b0 h.so h.cz un ut ue cm hs rv lmu2 g0x0 y2 y d0x0 d1x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 11 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ie g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk4 0 h.q.ha hg high.eq wax0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hg high.eq wax0 wax1 d0x1 d3x0 d3x1 d3x5
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut hg ie la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
     ·rcases step53 w (21) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk8 1 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz un ut g0x0 wax2 d0x0 d0x2 d1x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d3x0
     ·rcases step53 k (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 14 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ie g0x0 wax0 wax2 d0x2 d2x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d4x0 d4x1 d4x5
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 k (13) with d4x0|d4x0
       ·rcases step53 r (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ζ h.q.hc h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut yn ya high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 3 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 r (10) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.hc h.q.hL h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 y7 d0x1 d1x0 d2x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut yn ya high.eq g0x0 eq7 y7 d0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 y7 d0x1 d1x0 d2x1 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 5 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk9 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x5
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 11 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 12 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 14 ζ h.q.hL h.q.hi h.b0 h.cz un ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 15 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut cm ie lm la high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
