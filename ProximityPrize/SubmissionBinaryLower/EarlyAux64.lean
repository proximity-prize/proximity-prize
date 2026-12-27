import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsEarlyAux64
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 25004 (.sub (.v 0) (.v 1))) (.mul 25004 (.v 1))) (.mul (-23544) (.v 2))) (.mul 10341 (.v 3))) (.mul 9099 (.sub (.v 4) (.v 5)))) (.mul (-5566) (.v 6))) (.mul (-3222) (.sub (.v 7) (.v 5)))) (.mul 2978 (.v 8))) (.mul 22378 (.v 9))) (.mul 1582 (.v 10))) (.mul 781 (.v 11))) (.mul 247 (.v 12))) (.mul 64 (.v 13))) (.mul 263 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 16) (.v 10)
private noncomputable def fr17:FQ.R:=.le (.mul (-6) (.k 16)) (.v 14)





private noncomputable def fr23:FQ.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def fr24:FQ.R:=.le (.mul (-2) (.k 16)) (.v 12)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr26:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr28:FQ.R:=.le (.mul (-4) (.k 16)) (.v 13)
private noncomputable def fr29:FQ.R:=.le (.mul (-4) (.k 16)) (.v 14)

private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr32:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr33:FQ.R:=.le (.mul (-8) (.k 16)) (.v 13)

private noncomputable def fr35:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr36:FQ.R:=.le (.mul (-12) (.k 16)) (.v 13)

private noncomputable def fr38:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr40:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def fr41:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr42:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr43:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr44:FQ.R:=.le (.neg (.k 16)) (.v 12)
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr46:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr47:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr49:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr50:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def fr51:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr52:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 25004 (.sub (.v 0) (.v 1))) (.mul 25004 (.v 1))) (.mul (-23544) (.v 2))) (.mul 10341 (.v 3))) (.mul 9099 (.sub (.v 4) (.v 5)))) (.mul (-5566) (.v 6))) (.mul (-3222) (.sub (.v 7) (.v 5)))) (.mul 2978 (.v 8))) (.mul 22378 (.v 9))) (.mul (-8385) (.v 15))) (.mul 1582 (.v 10))) (.mul 781 (.v 11))) (.mul 247 (.v 12))) (.mul 64 (.v 13))) (.mul 263 (.v 14))) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 8)
private noncomputable def fr55:FQ.R:=.le (.k 16) (.v 15)
private noncomputable def fr56:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr57:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr59:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr60:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr63:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr64:FQ.R:=.le (.v 7) (.k 14)
private noncomputable def fr65:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 7)
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def fr67:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def fr68:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def fr70:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr71:FQ.R:=.eq (.v 15) (.mul 3 (.k 16))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr73:FQ.R:=.le (.mul 4 (.k 16)) (.v 15)
private noncomputable def fr74:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)

private noncomputable def fr76:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr77:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr79:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr80:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr82:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr84:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr85:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr86:FQ.R:=.le (.mul (-5) (.k 16)) (.v 13)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr88:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def fr89:FQ.R:=.le (.mul (-2) (.k 16)) (.v 14)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.k 16)) (.v 11)
private noncomputable def fr91:FQ.R:=.le (.mul 0 (.k 16)) (.v 14)
private noncomputable def fr92:FQ.R:=.le (.k 16) (.v 12)
private noncomputable def fr93:FQ.R:=.le (.mul 3 (.k 16)) (.v 14)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def fr95:FQ.R:=.le (.mul 3 (.k 16)) (.v 12)
private noncomputable def fr96:FQ.R:=.le (.mul 15 (.k 16)) (.v 14)
private noncomputable def fr97:FQ.R:=.le (.v 16) (.k 16)
private noncomputable def fr98:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr99:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr100:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def fr101:FQ.R:=.le (.v 16) (.mul 2 (.k 16))
private noncomputable def fr102:FQ.R:=.le (.mul 9 (.k 16)) (.v 13)
private noncomputable def fr103:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 11)

private noncomputable def fr106:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr107:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr108:FQ.R:=.le (.v 16) (.mul 3 (.k 16))
private noncomputable def fr109:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def fr110:FQ.R:=.le (.v 7) (.k 5)
private noncomputable def fr111:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr112:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr113:FQ.R:=.le (.mul 3 (.v 4)) (.sub (.add (.mul 2 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 1)))
private noncomputable def fr114:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 3))
private noncomputable def fr115:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 4)
private noncomputable def fr116:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr117:FQ.R:=.eq (.v 15) (.k 16)
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr119:FQ.R:=.le (.v 7) (.k 4)
private noncomputable def fr120:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr121:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr122:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr123:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr124:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr125:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 7)
private noncomputable def fr126:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr127:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr128:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr129:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 16))) (.v 12)
private noncomputable def fr130:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 11)
private noncomputable def fr131:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr132:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr133:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr135:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr136:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr137:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 16))) (.v 12)
private noncomputable def fr138:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 11)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 16))) (.v 12)
private noncomputable def fr140:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr141:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr142:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 16))
private noncomputable def fr143:FQ.R:=.le (.mul 4 (.v 15)) (.v 11)
private noncomputable def fr144:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def fr145:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr147:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr148:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def fr149:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr150:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 16))
private noncomputable def fr156:FQ.R:=.le (.v 4) (.k 15)
private noncomputable def fr157:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr158:FQ.R:=.le (.mul (-9) (.k 16)) (.v 13)
private noncomputable def fr159:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 4)




private noncomputable def fr164:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr165:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 16)) (.v 4))
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr167:FQ.R:=.le (.mul (-6) (.k 16)) (.v 13)
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr169:FQ.R:=.le (.mul (-3) (.k 16)) (.v 13)
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr171:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr172:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr173:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr174:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr175:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def fr177:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def fr178:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr179:FQ.R:=.le (.mul 0 (.k 16)) (.v 13)
private noncomputable def fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr181:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr182:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr183:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr184:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr185:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def fr186:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr187:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr188:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr189:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr190:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr192:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr193:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def fr194:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def fr195:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr197:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr199:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr200:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def fr201:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr202:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr203:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def fr204:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr205:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def fr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def fr207:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr208:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr209:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def fr210:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr211:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr212:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))

private noncomputable def fr214:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr215:FQ.R:=.eq (.v 15) (.mul 2 (.k 16))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr66,fr67],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr111,fr5,fr112,fr113,fr114,fr115],[2,7,3,1,2,3]⟩]
private theorem frk4:FQ.allOk 5 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr5,fr38,fr39,fr40,fr41],[4,4,4,1,4]⟩]
private theorem frk5:FQ.allOk 6 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr172,fr25,fr107,fr5,fr184,fr176,fr177,fr185],[4,14,6,2,2,1,4,6]⟩,⟨[fr5,fr112,fr2,fr193,fr194,fr195,fr196,fr197],[3,3,5,6,1,(-1),1,9]⟩]
private theorem frk6:FQ.allOk 7 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr25,fr107,fr146,fr5,fr147,fr148,fr149,fr150,fr151],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr25,fr107,fr146,fr5,fr147,fr148,fr149,fr150,fr152],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr25,fr107,fr146,fr5,fr147,fr148,fr150,fr155,fr156],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr25,fr107,fr146,fr5,fr147,fr148,fr150,fr170,fr171],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr202,fr203,fr204,fr205,fr206,fr207,fr208,fr209],[14,4,12,8,(-3),6,6,12]⟩]
private theorem frk7:FQ.allOk 8 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr172,fr25,fr1,fr5,fr173,fr174,fr175,fr176,fr177,fr178],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem frk8:FQ.allOk 9 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[5,14890,9997,57205,7668,774,774,7910,270049,111890,37827,19485,3905,1235,320,1315]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[5,14890,9997,57205,7668,774,774,270049,111890,37827,19485,3905,1235,320,7910,1315]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr3,fr25,fr7,fr8,fr9,fr10,fr26,fr27,fr28,fr29],[4,11912,3124,988,55496,45764,61344,6328,202532,89512,23508,54252,(-10341),256,1052]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr3,fr25,fr8,fr9,fr10,fr26,fr27,fr28,fr16,fr17],[4,11912,3124,988,55496,45764,61344,202532,89512,23508,54252,(-10341),256,6328,1052]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr3,fr25,fr31,fr7,fr8,fr9,fr26,fr32,fr33,fr17],[4,11912,3124,988,31988,45764,14328,23508,6328,155516,89512,54252,(-10341),256,1052]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr3,fr25,fr31,fr7,fr8,fr9,fr26,fr35,fr36,fr17],[4,11912,3124,988,31988,45764,14328,23508,6328,155516,89512,54252,10341,256,1052]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr11,fr42,fr43,fr44,fr29,fr45],[4,11912,3124,8408,45764,7164,7164,6328,155516,89512,32760,663,256,988,1052,30672]⟩,⟨[fr0,fr1,fr23,fr24,fr46,fr3,fr47,fr8,fr9,fr11,fr48,fr42,fr43,fr16,fr17],[4,11912,3124,988,22264,22256,7164,155516,89512,47088,23508,8331,256,6328,1052]⟩,⟨[fr0,fr1,fr23,fr24,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr49,fr48,fr43,fr50,fr51],[4,11912,3124,988,424,26012,18084,18084,6328,155516,89512,21840,41592,256,8331,1052]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr52,fr23,fr24,fr46,fr3,fr47,fr5,fr6,fr7,fr8,fr9,fr53,fr54,fr55,fr56,fr51,fr57],[1,781,247,5566,3110,6201,2454,2454,1582,52607,22378,13728,2978,11255,64,263,8331]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr54,fr55,fr56,fr61,fr17,fr57],[4,3124,988,22264,4172,18084,18084,6328,177356,89512,21840,11912,61556,256,2067,1052,41592]⟩,⟨[fr52,fr23,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr54,fr55,fr27,fr36,fr13,fr17,fr57],[4,3124,22264,4172,18084,18084,6328,177356,89512,21840,11912,61556,(-1299),256,988,1052,41592]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr68,fr27,fr36,fr69,fr70,fr17],[4,3124,988,22264,45764,18084,18084,6328,177356,89512,21840,41592,(-1299),256,19964,(-11912),1052]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr68,fr27,fr36,fr71,fr72,fr17],[12,9372,2964,66792,137292,54252,54252,18984,532068,268536,65520,124776,(-3897),768,(-47980),11912,3156]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr27,fr36,fr73,fr74,fr57,fr17],[4,3124,988,22264,4172,18084,18084,6328,177356,89512,21840,(-1299),256,49644,11912,41592,1052]⟩,⟨[fr52,fr24,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr54,fr55,fr76,fr77,fr12,fr17,fr57],[4,988,22264,4172,18084,18084,6328,177356,89512,21840,11912,61556,2067,256,3124,1052,41592]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr7,fr8,fr9,fr53,fr54,fr68,fr79,fr80,fr77,fr35,fr17],[4,3124,988,20384,100016,6328,249692,89512,94176,11912,21628,1880,54252,256,11109,1052]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr7,fr8,fr9,fr53,fr54,fr68,fr79,fr80,fr82,fr28,fr17],[4,3124,988,20384,100016,6328,249692,89512,94176,11912,21628,1880,54252,10341,256,1052]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr7,fr8,fr9,fr53,fr54,fr68,fr79,fr80,fr84,fr36,fr17],[4,3124,988,20384,100016,6328,249692,89512,94176,11912,21628,1880,54252,10341,256,1052]⟩,⟨[fr52,fr1,fr3,fr7,fr8,fr9,fr53,fr116,fr85,fr117,fr90,fr92,fr102,fr93,fr118,fr119],[1,2978,38878,1582,48549,22378,9670,13874,(-10341),8385,781,247,64,263,19440,13563]⟩,⟨[fr52,fr1,fr25,fr7,fr8,fr9,fr116,fr85,fr120,fr117,fr90,fr92,fr102,fr93,fr118,fr121],[2,5956,80109,3164,77758,44756,25937,(-69501),25315,16770,1562,494,128,526,37069,48819]⟩,⟨[fr52,fr1,fr2,fr3,fr7,fr8,fr9,fr85,fr117,fr90,fr92,fr102,fr93,fr118,fr122,fr123],[1,2978,311,25004,1582,38879,22378,3222,8385,781,247,64,263,5877,23544,13563]⟩,⟨[fr52,fr1,fr46,fr107,fr5,fr6,fr7,fr124,fr85,fr117,fr90,fr92,fr102,fr93,fr125,fr126,fr127],[1,2978,5566,4156,9720,9720,1582,22378,9099,8385,781,247,64,263,15597,(-19492),5877]⟩,⟨[fr52,fr1,fr3,fr4,fr5,fr6,fr7,fr133,fr8,fr9,fr85,fr134,fr117,fr94,fr95,fr102,fr96],[5,14890,57205,2102,18401,18401,7910,27830,194395,111890,(-6495),22058,41925,3905,1235,320,1315]⟩,⟨[fr52,fr1,fr24,fr46,fr25,fr5,fr6,fr7,fr8,fr9,fr157,fr117,fr32,fr12,fr158,fr17,fr159],[12,35736,2964,66792,117536,100016,100016,18984,466548,268536,137292,100620,18985,9372,768,3156,170540]⟩,⟨[fr52,fr1,fr23,fr46,fr107,fr7,fr8,fr9,fr117,fr13,fr179,fr180,fr89,fr181,fr182,fr183],[4,11912,3124,22264,94176,6328,155516,89512,33540,988,256,(-10341),1052,77760,54252,194192]⟩,⟨[fr52,fr1,fr23,fr25,fr5,fr6,fr7,fr8,fr9,fr116,fr117,fr180,fr13,fr179,fr89,fr186,fr187],[8,23824,6248,320436,101260,101260,12656,311032,179024,103748,67080,(-18871),1976,512,2104,148276,195276]⟩,⟨[fr52,fr1,fr23,fr2,fr3,fr7,fr8,fr9,fr117,fr180,fr13,fr179,fr89,fr186,fr122,fr188],[2,5956,1562,622,50008,3164,77758,44756,16770,1611,494,128,526,11754,47088,27126]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr52,fr23,fr24,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr54,fr55,fr59,fr56,fr51,fr60],[20,15620,4940,111320,104044,57168,124776,132012,132012,31640,777580,447560,59560,141412,10461,1280,5260,124776]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr54,fr55,fr59,fr56,fr17,fr60],[20,15620,4940,111320,104044,57168,124776,132012,132012,31640,777580,447560,59560,141412,10461,1280,5260,124776]⟩,⟨[fr52,fr23,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr63,fr54,fr55,fr27,fr36,fr13,fr17,fr60,fr64],[4,3124,22264,75392,8208,8208,6328,339548,89512,61344,11912,101060,(-6237),256,988,1052,61344,90972]⟩,⟨[fr52,fr23,fr46,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr54,fr55,fr27,fr36,fr13,fr17,fr60,fr65],[12,9372,66792,117536,33248,100016,100016,18984,466548,268536,35736,1612,18985,768,2964,3156,33248,104044]⟩,⟨[fr52,fr23,fr24,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr27,fr36,fr73,fr74,fr60,fr17],[20,15620,4940,111320,104044,57168,124776,132012,132012,31640,777580,447560,14301,1280,81852,59560,124776,5260]⟩,⟨[fr52,fr24,fr3,fr5,fr6,fr7,fr8,fr9,fr63,fr54,fr55,fr78,fr79,fr76,fr77,fr12,fr17,fr60],[4,988,28948,19340,6292,6328,205964,89512,16816,11912,12004,13048,9216,1439,256,3124,1052,16816]⟩,⟨[fr52,fr1,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr55,fr85,fr12,fr44,fr97,fr86,fr98,fr89],[1,2978,5566,1043,4521,4521,1582,44339,22378,5460,12411,(-1299),781,247,5199,64,5199,263]⟩,⟨[fr52,fr1,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr55,fr85,fr12,fr44,fr86,fr98,fr97,fr89],[1,2978,5566,1043,4521,4521,1582,44339,22378,5460,12411,(-1299),781,247,64,5199,5199,263]⟩,⟨[fr52,fr1,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr55,fr85,fr101,fr90,fr13,fr99,fr98,fr91],[1,2978,5566,1043,4521,4521,1582,44339,22378,5460,12411,(-1299),5199,781,247,64,5199,263]⟩,⟨[fr52,fr1,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr53,fr55,fr85,fr90,fr13,fr99,fr98,fr101,fr91],[1,2978,5566,1043,4521,4521,1582,44339,22378,5460,12411,(-1299),781,247,64,5199,5199,263]⟩,⟨[fr52,fr1,fr46,fr107,fr7,fr8,fr9,fr55,fr85,fr90,fr92,fr102,fr98,fr108,fr93,fr109,fr110],[1,2978,34674,23544,1582,38879,22378,88711,(-10341),781,247,64,24274,24274,263,29108,13563]⟩,⟨[fr52,fr1,fr23,fr24,fr46,fr25,fr5,fr6,fr7,fr8,fr9,fr55,fr116,fr164,fr165,fr166,fr167,fr91],[20,59560,15620,4940,7276,77900,256788,7236,31640,777580,447560,81852,20732,124776,(-124776),14301,1280,5260]⟩,⟨[fr52,fr1,fr46,fr25,fr5,fr6,fr7,fr8,fr9,fr55,fr116,fr164,fr165,fr168,fr12,fr44,fr169,fr93],[20,59560,7276,77900,256788,7236,31640,777580,447560,81852,20732,124776,(-124776),14301,15620,4940,1280,5260]⟩,⟨[fr52,fr1,fr23,fr3,fr7,fr124,fr116,fr165,fr117,fr180,fr13,fr179,fr89,fr186,fr126,fr189,fr127],[4,11912,3124,209764,6328,89512,109748,54252,142044,(-10341),988,256,1052,132012,(-15572),54252,23508]⟩,⟨[fr52,fr1,fr24,fr46,fr3,fr58,fr7,fr63,fr190,fr165,fr117,fr191,fr12,fr28,fr17,fr122,fr192],[4,11912,988,262,34010,3918,6328,7836,22002,54252,54036,(-10341),3124,256,1052,86340,89512]⟩,⟨[fr52,fr1,fr24,fr7,fr124,fr9,fr165,fr117,fr191,fr12,fr28,fr17,fr122,fr198,fr199,fr200,fr181],[2,5956,494,3164,38879,5877,63880,144530,(-30329),1562,128,526,22084,38876,25004,100634,75634]⟩,⟨[fr52,fr1,fr24,fr46,fr3,fr58,fr7,fr124,fr9,fr165,fr117,fr191,fr12,fr28,fr17,fr122,fr201],[8,23824,1976,44528,200032,23508,12656,155516,23508,(-23508),20064,12321,6248,512,2104,188352,132012]⟩,⟨[fr52,fr1,fr24,fr2,fr7,fr124,fr9,fr116,fr190,fr165,fr117,fr191,fr12,fr28,fr17,fr122,fr210],[4,11912,988,33748,6328,77758,11754,1252,33756,77760,54036,(-10341),3124,256,1052,92924,23508]⟩,⟨[fr52,fr1,fr24,fr46,fr3,fr7,fr124,fr165,fr211,fr117,fr191,fr12,fr28,fr17,fr126,fr189,fr127],[4,11912,988,22264,56012,6328,89512,10248,44004,54036,(-10341),3124,256,1052,(-81840),10248,23508]⟩,⟨[fr52,fr1,fr23,fr24,fr46,fr3,fr7,fr8,fr9,fr190,fr165,fr211,fr212,fr117,fr84,fr33,fr17],[4,11912,3124,988,12016,45764,6328,155516,89512,10176,30528,23544,36,54036,10341,256,1052]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr52,fr1,fr23,fr24,fr46,fr3,fr7,fr8,fr9,fr190,fr165,fr211,fr212,fr117,fr36,fr214,fr17],[4,11912,3124,988,12016,45764,6328,155516,89512,10176,30528,23544,36,54036,256,10341,1052]⟩,⟨[fr52,fr23,fr24,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr190,fr164,fr165,fr211,fr215,fr70,fr169,fr29],[2,1562,494,3086,3472,20239,443,3164,77758,44756,1234,9898,(-6196),2299,(-6514),(-5956),128,526]⟩,⟨[fr52,fr23,fr24,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr190,fr164,fr165,fr211,fr71,fr72,fr169,fr29],[6,4686,1482,9258,10416,60717,1329,9492,233274,134268,3702,29694,(-18588),6897,(-13586),5956,384,1578]⟩,⟨[fr52,fr23,fr24,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr190,fr164,fr165,fr211,fr73,fr74,fr169,fr29],[2,1562,494,868,2218,20673,9,3164,77758,44756,1668,10332,(-5328),1431,558,5956,128,526]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr52,fr1,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr55,fr85,fr12,fr44,fr86,fr87,fr88,fr89],[10,29780,55660,52022,28584,62388,66006,66006,15820,388790,223780,40926,28602,7810,2470,640,15597,15597,2630]⟩,⟨[fr52,fr1,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr55,fr85,fr90,fr13,fr99,fr87,fr100,fr91],[10,29780,55660,52022,28584,62388,66006,66006,15820,388790,223780,40926,28602,7810,2470,640,15597,15597,2630]⟩,⟨[fr52,fr1,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr55,fr85,fr90,fr92,fr102,fr87,fr103,fr93],[10,29780,55660,52022,28584,62388,66006,66006,15820,388790,223780,40926,28602,7810,2470,640,15597,15597,2630]⟩,⟨[fr52,fr1,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr55,fr85,fr103,fr90,fr92,fr102,fr87,fr93],[10,29780,55660,52022,28584,62388,66006,66006,15820,388790,223780,40926,28602,15597,7810,2470,640,15597,2630]⟩,⟨[fr52,fr1,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr128,fr85,fr104,fr129,fr117,fr102,fr87,fr96],[3,8934,6064,11353,68,12336,17675,17675,4746,127271,67134,10634,4327,2343,741,483,192,3084,789]⟩,⟨[fr52,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr128,fr85,fr134,fr138,fr139,fr69,fr140,fr141,fr98,fr131,fr70],[1,1390,3773,4521,4521,1582,43055,22378,4176,(-1299),2730,781,247,1577,263,64,1554,192,(-2978)]⟩,⟨[fr52,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr85,fr138,fr139,fr140,fr141,fr98,fr131,fr71,fr72,fr122,fr142],[3,16698,3129,13563,13563,4746,116637,67134,(-3897),2343,741,789,192,15021,576,(-1753),2978,16380,10359]⟩,⟨[fr52,fr3,fr31,fr4,fr7,fr8,fr9,fr128,fr85,fr139,fr140,fr141,fr131,fr71,fr72,fr122,fr143,fr144],[6,32946,13125,13563,9492,266670,134268,33396,(-7794),1482,1578,384,1152,(-3506),5956,141264,4686,4638]⟩,⟨[fr52,fr46,fr3,fr5,fr6,fr7,fr124,fr85,fr138,fr139,fr140,fr141,fr98,fr131,fr71,fr72,fr126,fr127,fr142],[3,16698,3129,13563,13563,4746,67134,(-3897),2343,741,789,192,15021,576,(-1753),2978,16380,17631,10359]⟩,⟨[fr52,fr46,fr3,fr5,fr6,fr7,fr124,fr85,fr139,fr140,fr141,fr131,fr71,fr72,fr126,fr127,fr145,fr143,fr144],[3,16698,33171,13563,13563,4746,67134,(-3897),741,789,192,576,(-1753),2978,16380,17631,30042,2343,2319]⟩,⟨[fr52,fr46,fr3,fr5,fr6,fr7,fr8,fr9,fr128,fr54,fr85,fr134,fr138,fr139,fr140,fr141,fr98,fr131,fr74],[1,1390,3773,4521,4521,1582,43055,22378,4176,1401,(-1299),2730,781,247,263,64,1554,192,1577]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr52,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr54,fr85,fr44,fr104,fr129,fr69,fr135,fr136,fr87,fr132],[10,55660,52022,28584,62388,66006,66006,15820,388790,223780,29780,28602,1863,7810,607,70706,2630,640,13677,1920]⟩,⟨[fr52,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr8,fr9,fr54,fr85,fr104,fr129,fr137,fr69,fr135,fr136,fr87,fr106],[7,38962,34925,17028,41436,45459,45459,11074,272153,156646,20846,18531,5467,1210,519,52475,1841,448,10359,1863]⟩,⟨[fr52,fr46,fr3,fr25,fr58,fr5,fr6,fr7,fr133,fr8,fr9,fr54,fr85,fr130,fr137,fr69,fr135,fr136,fr131,fr132],[3,13060,16527,3140,14640,18443,18443,4746,3638,116637,67134,8934,5863,2343,741,19371,789,192,1578,3660]⟩]
private theorem frk14:FQ.allOk 19 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsEarlyAux64

section ProofsLedger65_s4_joint_01
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 112854 (.v 1))) (.mul (-105947) (.v 2))) (.mul 36667 (.v 3))) (.mul 50895 (.sub (.v 4) (.v 5)))) (.mul (-87551) (.v 6))) (.mul (-26021) (.sub (.v 7) (.v 5)))) (.mul 5902 (.v 8))) (.mul 99984 (.v 9))) (.mul 4 (.v 10))) (.mul 3129 (.v 11))) (.mul 1507 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr15:FQ.R:=.le (.k 16) (.v 10)
private noncomputable def Bfr16:FQ.R:=.le (.mul 0 (.k 16)) (.v 13)





private noncomputable def Bfr22:FQ.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def Bfr23:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr24:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr25:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def Bfr26:FQ.R:=.le (.mul (-4) (.k 16)) (.v 12)
private noncomputable def Bfr27:FQ.R:=.le (.mul (-3) (.k 16)) (.v 13)

private noncomputable def Bfr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def Bfr30:FQ.R:=.le (.mul (-8) (.k 16)) (.v 12)
private noncomputable def Bfr31:FQ.R:=.le (.mul (-6) (.k 16)) (.v 13)

private noncomputable def Bfr33:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr34:FQ.R:=.le (.mul (-12) (.k 16)) (.v 12)

private noncomputable def Bfr36:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr37:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr38:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def Bfr39:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr41:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr42:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def Bfr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def Bfr44:FQ.R:=.le (.mul (-2) (.k 16)) (.v 13)
private noncomputable def Bfr45:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr46:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def Bfr48:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def Bfr49:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 112854 (.v 1))) (.mul (-105947) (.v 2))) (.mul 36667 (.v 3))) (.mul 50895 (.sub (.v 4) (.v 5)))) (.mul (-87551) (.v 6))) (.mul (-26021) (.sub (.v 7) (.v 5)))) (.mul 5902 (.v 8))) (.mul 75113 (.v 6))) (.mul 99984 (.v 9))) (.mul (-26088) (.v 14))) (.mul 4 (.v 10))) (.mul 3129 (.v 11))) (.mul 1507 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def Bfr50:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr51:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr52:FQ.R:=.le (.sub (.v 14) (.k 16)) (.v 8)
private noncomputable def Bfr53:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def Bfr54:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def Bfr55:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def Bfr56:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr57:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr58:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def Bfr59:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr60:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def Bfr62:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def Bfr63:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def Bfr64:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def Bfr65:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def Bfr66:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def Bfr67:FQ.R:=.eq (.v 14) (.mul 3 (.k 16))
private noncomputable def Bfr68:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def Bfr69:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr70:FQ.R:=.le (.mul 4 (.k 16)) (.v 14)
private noncomputable def Bfr71:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)

private noncomputable def Bfr73:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def Bfr74:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr75:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 12)
private noncomputable def Bfr76:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def Bfr78:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def Bfr80:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr81:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr82:FQ.R:=.le (.mul (-5) (.k 16)) (.v 12)
private noncomputable def Bfr83:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def Bfr84:FQ.R:=.le (.v 16) (.k 16)
private noncomputable def Bfr85:FQ.R:=.le (.mul (-4) (.k 16)) (.v 13)
private noncomputable def Bfr86:FQ.R:=.le (.mul 2 (.k 16)) (.v 11)
private noncomputable def Bfr87:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def Bfr88:FQ.R:=.le (.mul 6 (.k 16)) (.v 13)
private noncomputable def Bfr89:FQ.R:=.le (.v 15) (.k 16)
private noncomputable def Bfr90:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def Bfr91:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def Bfr92:FQ.R:=.le (.v 16) (.mul 2 (.k 16))
private noncomputable def Bfr93:FQ.R:=.le (.v 15) (.mul 2 (.k 16))
private noncomputable def Bfr94:FQ.R:=.le (.mul 9 (.k 16)) (.v 12)
private noncomputable def Bfr95:FQ.R:=.le (.v 16) (.mul 3 (.k 16))
private noncomputable def Bfr96:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def Bfr97:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 11)

private noncomputable def Bfr99:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr100:FQ.R:=.le (.v 15) (.mul 3 (.k 16))
private noncomputable def Bfr101:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr102:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr103:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr104:FQ.R:=.eq (.v 14) (.k 16)
private noncomputable def Bfr105:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 11)
private noncomputable def Bfr106:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr107:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr108:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr109:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def Bfr110:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 17))) (.v 12)
private noncomputable def Bfr111:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 11)
private noncomputable def Bfr112:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def Bfr113:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 16))) (.v 12)
private noncomputable def Bfr114:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr115:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr116:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def Bfr117:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr118:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def Bfr119:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def Bfr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def Bfr123:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def Bfr124:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 15)) (.v 4))
private noncomputable def Bfr125:FQ.R:=.le (.mul (-9) (.k 16)) (.v 12)
private noncomputable def Bfr126:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))



private noncomputable def Bfr130:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr131:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr132:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def Bfr133:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def Bfr134:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def Bfr135:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def Bfr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def Bfr137:FQ.R:=.le (.mul (-6) (.k 16)) (.v 12)
private noncomputable def Bfr138:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr139:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def Bfr140:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def Bfr141:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def Bfr142:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 0)
private noncomputable def Bfr143:FQ.R:=.le (.v 1) (.k 14)
private noncomputable def Bfr144:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def Bfr145:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr146:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def Bfr147:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr148:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr149:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def Bfr150:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr151:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def Bfr152:FQ.R:=.le (.mul (-3) (.k 16)) (.v 12)
private noncomputable def Bfr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def Bfr154:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def Bfr155:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def Bfr157:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def Bfr158:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr159:FQ.R:=.le (.mul 0 (.k 16)) (.v 12)
private noncomputable def Bfr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def Bfr161:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def Bfr162:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def Bfr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr164:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def Bfr165:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr166:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def Bfr167:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr168:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def Bfr169:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def Bfr170:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def Bfr172:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def Bfr173:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr174:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def Bfr175:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3))
private noncomputable def Bfr176:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def Bfr177:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def Bfr178:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def Bfr179:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def Bfr180:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def Bfr181:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def Bfr182:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def Bfr183:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def Bfr184:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def Bfr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def Bfr186:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr187:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4))
private noncomputable def Bfr188:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def Bfr189:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def Bfr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def Bfr191:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr192:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr193:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def Bfr194:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def Bfr195:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr196:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def Bfr197:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 0))
private noncomputable def Bfr198:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def Bfr199:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr200:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr201:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def Bfr202:FQ.R:=.le (.v 9) (.k 71)
private noncomputable def Bfr203:FQ.R:=.le (.v 5) (.k 22)
private noncomputable def Bfr204:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
private noncomputable def Bfr205:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def Bfr206:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def Bfr207:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 4)) (.k 0)
private noncomputable def Bfr208:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr209:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def Bfr210:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def Bfr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def Bfr212:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def Bfr213:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr214:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def Bfr215:FQ.R:=.le (.v 9) (.k 231)

private noncomputable def Bfr217:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr218:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr219:FQ.R:=.eq (.v 14) (.mul 2 (.k 16))
private noncomputable def Bfr220:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 16))
private noncomputable def Bfr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 16))
private noncomputable def Bfr222:FQ.R:=.le (.mul 11 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr223:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def Bfr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def Bfr225:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr62,Bfr63],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr23,Bfr140,Bfr141,Bfr126,Bfr142,Bfr143],[4,8,(-4),1,4,8]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr4,Bfr36,Bfr37,Bfr38,Bfr39],[4,4,4,1,4]⟩,⟨[Bfr4,Bfr205,Bfr140,Bfr206,Bfr207,Bfr208,Bfr209],[1,1,4,(-2),1,1,3]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr130,Bfr3,Bfr59,Bfr4,Bfr131,Bfr156,Bfr157,Bfr164],[4,14,6,2,2,1,4,6]⟩,⟨[Bfr4,Bfr173,Bfr167,Bfr174,Bfr175,Bfr176,Bfr177,Bfr178],[3,3,5,6,1,(-1),1,9]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr3,Bfr59,Bfr114,Bfr4,Bfr115,Bfr116,Bfr117,Bfr118,Bfr119],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr3,Bfr59,Bfr114,Bfr4,Bfr115,Bfr116,Bfr117,Bfr118,Bfr120],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr3,Bfr59,Bfr114,Bfr4,Bfr115,Bfr116,Bfr118,Bfr153,Bfr154],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr186,Bfr187,Bfr188,Bfr189,Bfr190,Bfr191,Bfr192,Bfr193],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr4,Bfr194,Bfr195,Bfr175,Bfr176,Bfr196,Bfr197],[3,1,3,1,2,2,1]⟩,⟨[Bfr186,Bfr187,Bfr188,Bfr189,Bfr213,Bfr191,Bfr192,Bfr214],[14,4,12,8,3,6,6,12]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr130,Bfr3,Bfr59,Bfr1,Bfr4,Bfr131,Bfr132,Bfr133,Bfr134,Bfr135],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr130,Bfr3,Bfr1,Bfr4,Bfr132,Bfr155,Bfr133,Bfr156,Bfr157,Bfr158],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr23,Bfr4,Bfr198,Bfr116,Bfr199,Bfr188,Bfr190,Bfr200,Bfr201,Bfr202,Bfr203],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[Bfr23,Bfr4,Bfr198,Bfr116,Bfr199,Bfr188,Bfr213,Bfr200,Bfr201,Bfr215,Bfr203],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Bfrk9:FQ.allOk 10 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14],[2,11804,74632,138354,25711,11,8,449706,199968,49759,125343,(-73312),6258,3014,4]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr15,Bfr16],[2,11804,74632,138354,25711,11,449706,199968,49759,125343,(-73312),6258,3014,8,4]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr23,Bfr4,Bfr6,Bfr24,Bfr7,Bfr8,Bfr10,Bfr25,Bfr26,Bfr27],[4,23608,12516,149264,77716,44,51400,16,99452,700376,399936,250752,(-36667),6028,8]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr23,Bfr4,Bfr24,Bfr7,Bfr8,Bfr10,Bfr25,Bfr26,Bfr15,Bfr16],[4,23608,12516,149264,77716,44,51400,99452,700376,399936,250752,(-36667),6028,16,8]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr23,Bfr4,Bfr6,Bfr24,Bfr7,Bfr8,Bfr10,Bfr29,Bfr30,Bfr31],[4,23608,12516,149264,77716,44,51400,16,99452,700376,399936,250752,(-36667),6028,8]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr23,Bfr4,Bfr6,Bfr24,Bfr7,Bfr8,Bfr10,Bfr33,Bfr34,Bfr31],[4,23608,12516,149264,77716,44,51400,16,99452,700376,399936,250752,36667,6028,8]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr41,Bfr42,Bfr43,Bfr44,Bfr45],[4,23608,12516,77672,238716,134984,83584,16,700376,399936,89452,6028,(-12959),8,183080]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr7,Bfr8,Bfr41,Bfr42,Bfr43,Bfr15,Bfr16,Bfr45],[4,23608,12516,77672,238716,134984,83584,700376,399936,89452,6028,(-12959),16,8,183080]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr41,Bfr46,Bfr42,Bfr47,Bfr48],[4,23608,12516,260752,55636,134984,83584,16,700376,399936,89452,183080,6028,32803,8]⟩]
private theorem Bfrk10:FQ.allOk 14 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr50,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr53,Bfr54,Bfr48,Bfr55],[1,3129,12438,4513,38901,20779,7929,4,249325,99984,74231,5902,45420,1507,2,32803]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr59,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr53,Bfr54,Bfr60,Bfr31,Bfr55],[4,12516,49752,33816,134984,83584,16,756012,399936,55636,23608,285416,6028,12959,8,183080]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr59,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr53,Bfr25,Bfr34,Bfr31,Bfr55],[4,12516,49752,33816,134984,83584,16,756012,399936,55636,23608,285416,5125,6028,8,183080]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr64,Bfr25,Bfr34,Bfr65,Bfr66,Bfr31],[4,12516,49752,149264,134984,83584,16,789828,399936,89452,183080,5125,6028,102336,(-23608),8]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr64,Bfr25,Bfr34,Bfr67,Bfr68,Bfr31],[12,37548,149256,447792,404952,250752,48,2369484,1199808,268356,549240,15375,18084,(-283400),23608,24]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr69,Bfr25,Bfr34,Bfr70,Bfr71,Bfr55,Bfr31],[4,12516,83568,134984,83584,16,756012,399936,55636,33816,5125,6028,261808,23608,183080,8]⟩,⟨[Bfr49,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr69,Bfr64,Bfr73,Bfr74,Bfr75,Bfr12,Bfr31],[4,201848,134984,83584,16,737244,399936,36868,23608,52584,80744,102336,12959,6028,12516,8]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr64,Bfr73,Bfr76,Bfr75,Bfr33,Bfr31],[4,12516,31000,400016,51400,16,1124164,399936,423788,23608,80744,18752,250752,6028,54751,8]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr64,Bfr73,Bfr76,Bfr78,Bfr26,Bfr31],[4,12516,31000,400016,51400,16,1124164,399936,423788,23608,80744,18752,250752,36667,6028,8]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr51,Bfr52,Bfr64,Bfr73,Bfr76,Bfr80,Bfr34,Bfr31],[4,12516,31000,400016,51400,16,1124164,399936,423788,23608,80744,18752,250752,36667,6028,8]⟩,⟨[Bfr49,Bfr1,Bfr2,Bfr101,Bfr4,Bfr5,Bfr6,Bfr24,Bfr7,Bfr8,Bfr81,Bfr103,Bfr104,Bfr87,Bfr94,Bfr88],[10,59020,373160,44301,248858,120358,40,124380,1750940,999840,51250,289019,260880,31290,15070,20]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr69,Bfr104,Bfr136,Bfr137,Bfr85,Bfr138,Bfr139],[4,23608,12516,750356,276280,224880,16,700376,399936,274624,104352,(-30199),6028,8,324376,423888]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr104,Bfr136,Bfr137,Bfr85,Bfr144,Bfr145,Bfr146],[4,23608,12516,49752,400016,51400,16,700376,399936,104352,26021,6028,8,250752,423788,99496]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr40,Bfr59,Bfr4,Bfr6,Bfr7,Bfr8,Bfr104,Bfr159,Bfr160,Bfr16,Bfr161,Bfr162,Bfr163],[4,23608,12516,49752,423788,51400,16,700376,399936,104352,6028,(-36667),8,350248,250752,823804]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr69,Bfr104,Bfr160,Bfr159,Bfr16,Bfr165,Bfr166],[4,23608,12516,750356,276280,224880,16,700376,399936,274624,104352,(-30199),6028,8,324376,423888]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr167,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr104,Bfr160,Bfr159,Bfr16,Bfr165,Bfr168,Bfr145],[4,23608,12516,49744,400016,51400,16,700376,399936,104352,26021,6028,8,99496,250752,423788]⟩]
private theorem Bfrk11:FQ.allOk 15 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr52,Bfr53,Bfr57,Bfr54,Bfr48,Bfr58],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23608,138952,5341,6028,8,109848]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr52,Bfr53,Bfr57,Bfr54,Bfr31,Bfr58],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23608,138952,5349,6028,8,109848]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr52,Bfr53,Bfr25,Bfr34,Bfr31,Bfr58],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23608,138952,23433,6028,8,109848]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr25,Bfr34,Bfr70,Bfr71,Bfr58,Bfr31],[4,12516,49752,39416,57012,109848,171600,120200,16,700376,399936,23433,6028,115344,23608,109848,8]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr59,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr53,Bfr81,Bfr12,Bfr89,Bfr82,Bfr90,Bfr85],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,3129,22885,1507,22885,2]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr59,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr53,Bfr81,Bfr12,Bfr82,Bfr90,Bfr89,Bfr85],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,3129,1507,22885,22885,2]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr59,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr53,Bfr81,Bfr93,Bfr86,Bfr91,Bfr90,Bfr16],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,22885,3129,1507,22885,2]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr59,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr53,Bfr81,Bfr86,Bfr91,Bfr90,Bfr93,Bfr16],[1,5902,12438,8454,33746,20896,4,189003,99984,13909,65452,5125,3129,1507,22885,22885,2]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr53,Bfr69,Bfr81,Bfr86,Bfr91,Bfr90,Bfr93,Bfr16],[1,5902,20892,33746,20896,4,189003,99984,13909,65452,8454,5125,3129,1507,22885,22885,2]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr51,Bfr53,Bfr69,Bfr81,Bfr86,Bfr94,Bfr90,Bfr100,Bfr16],[1,5902,20892,33746,20896,4,189003,99984,13909,65452,8454,5125,3129,1507,22885,22885,2]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr53,Bfr69,Bfr123,Bfr124,Bfr29,Bfr12,Bfr125,Bfr31],[4,23608,10336,127444,281448,10352,16,700376,399936,115344,70432,109848,(-109848),23433,12516,6028,8]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr6,Bfr147,Bfr53,Bfr124,Bfr136,Bfr137,Bfr85,Bfr148,Bfr149,Bfr150],[4,23608,12516,49752,39416,171600,120200,16,399936,115344,(-109848),23433,6028,8,(-57012),(-109848),99496]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr53,Bfr69,Bfr123,Bfr124,Bfr151,Bfr12,Bfr152,Bfr44],[4,23608,10336,127444,281448,10352,16,700376,399936,115344,70432,109848,(-109848),23433,12516,6028,8]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr2,Bfr4,Bfr6,Bfr147,Bfr69,Bfr124,Bfr104,Bfr160,Bfr159,Bfr16,Bfr165,Bfr148,Bfr149,Bfr150],[4,23608,12516,951264,51400,16,399936,551248,250752,605856,(-36667),6028,8,601000,(-127460),250752,99496]⟩,⟨[Bfr49,Bfr1,Bfr167,Bfr2,Bfr4,Bfr6,Bfr96,Bfr169,Bfr124,Bfr170,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr145,Bfr172],[12,70824,101496,348296,154200,48,99496,250752,652760,99496,615568,(-110001),37548,18084,24,773884,1199808]⟩,⟨[Bfr49,Bfr1,Bfr4,Bfr6,Bfr147,Bfr8,Bfr124,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr145,Bfr179,Bfr180,Bfr181,Bfr161],[4,23608,51400,16,350188,49748,200008,504368,(-73983),12516,6028,8,223780,200008,350264,149264,649768]⟩,⟨[Bfr49,Bfr1,Bfr167,Bfr2,Bfr4,Bfr6,Bfr147,Bfr8,Bfr124,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr145,Bfr185,Bfr165],[4,23608,49744,400016,51400,16,350188,49748,125376,355104,(-36667),12516,6028,8,423788,125376,224872]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr56,Bfr4,Bfr6,Bfr147,Bfr8,Bfr124,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr145,Bfr184],[2,11804,24876,200008,24874,25700,8,175094,24874,(-24874),2428,19229,6258,3014,4,211894,150250]⟩]
private theorem Bfrk12:FQ.allOk 16 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr49,Bfr1,Bfr167,Bfr2,Bfr4,Bfr6,Bfr147,Bfr8,Bfr169,Bfr124,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr145,Bfr204],[12,70824,200992,149304,154200,48,1050564,149244,350248,1050744,1013552,(-110001),37548,18084,24,1271364,298488]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr4,Bfr6,Bfr147,Bfr124,Bfr170,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr148,Bfr149,Bfr150],[12,70824,149256,599048,154200,48,1199808,151256,601000,615568,(-110001),37548,18084,24,(-1132636),151256,298488]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr167,Bfr2,Bfr4,Bfr6,Bfr96,Bfr169,Bfr124,Bfr170,Bfr104,Bfr80,Bfr30,Bfr31,Bfr145,Bfr172],[12,70824,37548,101496,348296,154200,48,99496,250752,652760,99496,615568,110001,18084,24,773884,1199808]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr4,Bfr6,Bfr147,Bfr8,Bfr124,Bfr104,Bfr80,Bfr30,Bfr31,Bfr145,Bfr179,Bfr180,Bfr210,Bfr161],[4,23608,12516,51400,16,350188,49748,200008,504368,73983,6028,8,223780,200008,350264,149264,649768]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr167,Bfr2,Bfr4,Bfr6,Bfr147,Bfr8,Bfr124,Bfr104,Bfr80,Bfr30,Bfr31,Bfr145,Bfr185,Bfr165],[4,23608,12516,49744,400016,51400,16,350188,49748,125376,355104,36667,6028,8,423788,125376,224872]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr40,Bfr2,Bfr56,Bfr4,Bfr6,Bfr147,Bfr8,Bfr124,Bfr104,Bfr211,Bfr30,Bfr31,Bfr145,Bfr212],[2,11804,6258,24876,200008,24874,25700,8,175094,24874,(-24874),2428,19229,3014,4,211894,150250]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr167,Bfr2,Bfr4,Bfr6,Bfr147,Bfr8,Bfr169,Bfr124,Bfr104,Bfr80,Bfr30,Bfr31,Bfr145,Bfr204],[12,70824,37548,200992,149304,154200,48,1050564,149244,350248,1050744,1013552,110001,18084,24,1271364,298488]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr6,Bfr147,Bfr124,Bfr170,Bfr104,Bfr80,Bfr30,Bfr31,Bfr148,Bfr149,Bfr150],[12,70824,37548,149256,599048,154200,48,1199808,151256,601000,615568,110001,18084,24,(-1132636),151256,298488]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr69,Bfr169,Bfr124,Bfr170,Bfr217,Bfr104,Bfr34,Bfr218,Bfr31],[12,70824,37548,449792,154200,48,2101128,1199808,2000,113550,340650,317341,18853,615568,18084,110001,24]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr69,Bfr123,Bfr124,Bfr219,Bfr66,Bfr152,Bfr44,Bfr220],[4,12516,10336,127444,281448,10352,16,700376,399936,70432,109848,(-109848),(-138952),(-23608),6028,8,23433]⟩,⟨[Bfr49,Bfr40,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr69,Bfr123,Bfr124,Bfr219,Bfr66,Bfr152,Bfr44,Bfr221,Bfr12],[4,10336,127444,281448,10352,16,700376,399936,70432,109848,(-109848),(-138952),(-23608),6028,8,23433,12516]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr169,Bfr124,Bfr170,Bfr219,Bfr66,Bfr152,Bfr44,Bfr222],[16,50064,14536,597056,218502,12902,64,2801504,1599744,184472,553416,410886,691920,(-94432),24112,32,140217]⟩,⟨[Bfr49,Bfr22,Bfr40,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr69,Bfr123,Bfr124,Bfr67,Bfr68,Bfr152,Bfr44,Bfr223],[12,37548,31008,382332,844344,31056,48,2101128,1199808,211296,329544,(-329544),(-393248),23608,18084,24,70299]⟩,⟨[Bfr49,Bfr167,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr169,Bfr123,Bfr170,Bfr67,Bfr68,Bfr152,Bfr44,Bfr224,Bfr12],[48,509808,130920,2315754,38706,192,8404512,4799232,276708,830124,402534,(-43472),94432,72336,96,(-5589),150192]⟩,⟨[Bfr49,Bfr22,Bfr2,Bfr4,Bfr6,Bfr7,Bfr8,Bfr69,Bfr169,Bfr124,Bfr170,Bfr217,Bfr67,Bfr68,Bfr152,Bfr44,Bfr225],[12,37548,449792,154200,48,2101128,1199808,2000,113550,340650,317341,18853,568352,23608,18084,24,110001]⟩,⟨[Bfr49,Bfr22,Bfr167,Bfr2,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr52,Bfr69,Bfr169,Bfr123,Bfr170,Bfr71,Bfr152,Bfr44],[2,6258,18758,7318,97887,1147,8,350188,199968,4816,3726,11840,35520,15375,6988,3014,4]⟩]
private theorem Bfrk13:FQ.allOk 16 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr53,Bfr81,Bfr12,Bfr82,Bfr83,Bfr84,Bfr85],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,6258,3014,13731,13731,4]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr53,Bfr81,Bfr86,Bfr91,Bfr83,Bfr92,Bfr16],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,6258,3014,13731,13731,4]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr53,Bfr81,Bfr86,Bfr94,Bfr83,Bfr95,Bfr16],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,6258,3014,13731,13731,4]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr53,Bfr81,Bfr95,Bfr86,Bfr94,Bfr83,Bfr16],[2,11804,24876,19708,28506,54924,85800,60100,8,350188,199968,57672,46866,13731,6258,3014,13731,4]⟩,⟨[Bfr49,Bfr1,Bfr2,Bfr56,Bfr101,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr102,Bfr81,Bfr103,Bfr97,Bfr104,Bfr94,Bfr83,Bfr88],[10,59020,123620,125160,19269,340642,212142,40,1875320,999840,124380,134690,105451,31290,10560,15070,31290,20]⟩,⟨[Bfr49,Bfr2,Bfr101,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr102,Bfr52,Bfr108,Bfr103,Bfr111,Bfr65,Bfr112,Bfr113,Bfr90,Bfr106],[2,19140,2737,56893,31193,8,375064,199968,24876,11804,5125,33311,6258,20860,4,3014,6266,9042]⟩,⟨[Bfr49,Bfr1,Bfr40,Bfr2,Bfr4,Bfr6,Bfr147,Bfr8,Bfr182,Bfr183,Bfr124,Bfr104,Bfr171,Bfr12,Bfr26,Bfr27,Bfr145,Bfr184],[2,11804,24876,200008,25700,8,175094,24874,24874,24874,(-24874),2428,19229,6258,3014,4,211894,150250]⟩,⟨[Bfr49,Bfr1,Bfr22,Bfr40,Bfr2,Bfr4,Bfr6,Bfr147,Bfr8,Bfr182,Bfr183,Bfr124,Bfr104,Bfr211,Bfr30,Bfr31,Bfr145,Bfr212],[2,11804,6258,24876,200008,25700,8,175094,24874,24874,24874,(-24874),2428,19229,3014,4,211894,150250]⟩]
private theorem Bfrk14:FQ.allOk 17 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr49,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr52,Bfr108,Bfr12,Bfr97,Bfr65,Bfr109,Bfr110,Bfr83,Bfr107],[2,24876,19708,28506,54924,62367,36667,8,350188,199968,11804,23433,1577,4681,69476,4,3014,4689,9042]⟩,⟨[Bfr49,Bfr2,Bfr23,Bfr56,Bfr4,Bfr5,Bfr6,Bfr24,Bfr7,Bfr8,Bfr52,Bfr81,Bfr103,Bfr97,Bfr65,Bfr109,Bfr110,Bfr83,Bfr99],[6,94452,3459,75192,227540,150440,24,74628,1050564,599904,35412,80878,16961,18774,137772,12,9042,18798,27126]⟩,⟨[Bfr49,Bfr40,Bfr2,Bfr3,Bfr56,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr52,Bfr108,Bfr97,Bfr105,Bfr65,Bfr109,Bfr110,Bfr106,Bfr107],[14,174132,125340,174310,365544,436569,256669,56,2451316,1399776,82628,157723,15714,28092,511564,28,21098,15770,91386]⟩]
private theorem Bfrk15:FQ.allOk 18 Bfrc15=true:=by decide +kernel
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so un ut ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 2 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 re un ut erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re un ut erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ez z0x1 d0x0 d0x2 d1x0
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so un ut ez z0x1 d0x0 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk10 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ez kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.cz un ut uv cm hg z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 1 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x1 d0x0 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 2 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv cm hg z0x0 z0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 5 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 6 ζ h.q.hi h.b0 h.so h.cz un ut uv cm ie gr her z0x0 z0x2 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut uv cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz un ut uv hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv hg ie hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 9 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv hg ie hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut ue hk rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut ue hk rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.hi h.q.ha h.q.hs h.b0 h.so h.cz un ut ue hk rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 10 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz re un ut hk rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk15 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk15 1 ζ h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz re un ut cm hk rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk15 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 5 ζ h.q.hi h.q.hs h.b0 h.so h.cz un ut ue cm hs rv lmu2 g0x0 y2 y d0x0 d1x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut hg ie la high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 11 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ie g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.ha hg high.eq wax0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hg high.eq wax0 wax1 d0x1 d3x0 d3x1 d3x5
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut hg ie la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
     ·rcases step53 w (21) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz un ut g0x0 wax2 d0x0 d0x2 d1x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d3x0
     ·rcases step53 k (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 14 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ie g0x0 wax0 wax2 d0x2 d2x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz un ut g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d4x0 d4x1 d4x5
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 k (13) with d4x0|d4x0
       ·rcases step53 r (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 15 ζ h.q.hc h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut yn ya high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 16 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 r (10) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 3 ζ h.q.hc h.q.hL h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 y7 d0x1 d1x0 d2x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 ut yn ya high.eq g0x0 eq7 y7 d0x1 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 wax0 y7 d0x1 d1x0 d2x1 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 ut high.eq g0x0 eq7 y7 d0x1 d1x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 y7 d0x1 d1x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x5
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz un ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 9 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 11 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 12 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 14 ζ h.q.hL h.q.hi h.b0 h.cz un ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk13 15 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut cm ie lm la high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_joint_01
