import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsStationaryP64Fit65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7575410 (.v 3))) (.mul 7741595 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-5080118) (.sub (.v 7) (.v 5)))) (.mul 616732 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 828468 (.v 10))) (.mul 103768 (.v 11))) (.mul 176691 (.v 12))) (.mul 426684 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr5:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr19:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr20:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr22:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr24:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr25:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr26:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr27:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr28:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def fr29:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr32:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr33:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr34:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr35:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr36:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr37:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr38:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr39:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def fr40:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr41:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def fr42:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def fr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr44:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr45:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr46:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr47:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr49:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr50:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr51:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr53:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr55:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 64))
private noncomputable def fr56:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr57:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr58:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 3)))
private noncomputable def fr59:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr60:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr61:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr62:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr63:FQ.R:=.le (.mul 64 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr64:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr65:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr66:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr67:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr68:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 5)
private noncomputable def fr69:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr70:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr71:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr73:FQ.R:=.le (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul (-2) (.k 64))
private noncomputable def fr74:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr75:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def fr76:FQ.R:=.le (.v 0) (.add (.v 1) (.v 4))
private noncomputable def fr77:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 16))
private noncomputable def fr78:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr79:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr80:FQ.R:=.le (.mul 2 (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr81:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7575410 (.v 3))) (.mul 7741595 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-5080118) (.sub (.v 7) (.v 5)))) (.mul 616732 (.v 8))) (.mul 11450859 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3505199) (.v 14))) (.mul 828468 (.v 10))) (.mul 103768 (.v 11))) (.mul 176691 (.v 12))) (.mul 426684 (.v 13))) (.k 0)
private noncomputable def fr82:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 14) (.k 64)) (.v 8)
private noncomputable def fr84:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def fr85:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr86:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35266273 (.sub (.v 0) (.v 1))) (.mul 2633261 (.v 1))) (.mul (-30632811) (.v 2))) (.mul 7575410 (.v 3))) (.mul 7741595 (.sub (.v 4) (.v 5)))) (.mul (-15316406) (.v 6))) (.mul (-5080118) (.sub (.v 7) (.v 5)))) (.mul 616732 (.v 8))) (.mul 11450859 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-3505199) (.v 15))) (.mul 828468 (.v 10))) (.mul 103768 (.v 11))) (.mul 176691 (.v 12))) (.mul 426684 (.v 13))) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def fr89:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr90:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr93:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr94:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr95:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr98:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr99:FQ.R:=.eq (.v 15) (.mul 2 (.k 64))
private noncomputable def fr100:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr101:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr103:FQ.R:=.le (.mul 4 (.k 64)) (.v 15)
private noncomputable def fr104:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr105:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def fr106:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr107:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr108:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr109:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr110:FQ.R:=.le (.v 1) (.k 65)
private noncomputable def fr111:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr112:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def fr113:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr115:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr116:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr117:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr118:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr119:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr120:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr121:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr122:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def fr123:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def fr126:FQ.R:=.le (.mul 1 (.k 64)) (.v 13)
private noncomputable def fr127:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def fr128:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def fr129:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr130:FQ.R:=.le (.mul 6 (.k 64)) (.v 13)
private noncomputable def fr131:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def fr132:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr133:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr134:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr135:FQ.R:=.eq (.v 2) (.sub (.v 3) (.v 5))
private noncomputable def fr136:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr137:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr138:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr139:FQ.R:=.le (.mul 3 (.k 64)) (.v 12)
private noncomputable def fr140:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr141:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr142:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr144:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 11)
private noncomputable def fr145:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr147:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 13)
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr149:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 11)
private noncomputable def fr150:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 64))) (.v 12)
private noncomputable def fr151:FQ.R:=.le (.mul 2 (.k 64)) (.v 14)
private noncomputable def fr152:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr153:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr154:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr155:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr157:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr158:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr159:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr160:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr161:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr162:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def fr163:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 64))
private noncomputable def fr165:FQ.R:=.le (.v 1) (.k 52)
private noncomputable def fr166:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr168:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def fr169:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 7)
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr171:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr172:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr174:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr175:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr177:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr178:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr179:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr181:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr184:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr185:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr186:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr188:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr189:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr190:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr191:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr192:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr193:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr194:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr195:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr196:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr197:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr198:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr199:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr200:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr201:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr202:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr203:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr204:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr205:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr206:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr207:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr208:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr209:FQ.R:=.le (.v 2) (.k 68)
private noncomputable def fr210:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def fr211:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr213:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def fr214:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr215:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def fr216:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def fr217:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr218:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def fr219:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr220:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def fr221:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr222:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr223:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr224:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr225:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def fr226:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr228:FQ.R:=.eq (.v 14) (.mul 3 (.k 64))
private noncomputable def fr229:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
private noncomputable def fr230:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 (.sub (.v 0) (.v 1))) (.mul 88108458 (.v 1))) (.mul (-134840195) (.v 2))) (.mul 32258905 (.v 3))) (.mul 35161792 (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-23000984) (.sub (.v 7) (.v 5)))) (.mul 3691220 (.v 8))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 10))) (.mul 328127 (.v 11))) (.mul 1588746 (.v 12))) (.mul 1519686 (.v 13))) (.k 0)
private noncomputable def fr232:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 (.sub (.v 0) (.v 1))) (.mul 88108458 (.v 1))) (.mul (-134840195) (.v 2))) (.mul 32258905 (.v 3))) (.mul 35161792 (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-23000984) (.sub (.v 7) (.v 5)))) (.mul 3691220 (.v 8))) (.mul 32970528 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-15196810) (.v 14))) (.mul 20 (.v 10))) (.mul 328127 (.v 11))) (.mul 1588746 (.v 12))) (.mul 1519686 (.v 13))) (.k 0)
private noncomputable def fr233:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 (.sub (.v 0) (.v 1))) (.mul 88108458 (.v 1))) (.mul (-134840195) (.v 2))) (.mul 32258905 (.v 3))) (.mul 35161792 (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-23000984) (.sub (.v 7) (.v 5)))) (.mul 3691220 (.v 8))) (.mul 32970528 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-15196810) (.v 15))) (.mul 20 (.v 10))) (.mul 328127 (.v 11))) (.mul 1588746 (.v 12))) (.mul 1519686 (.v 13))) (.k 0)
private noncomputable def fr234:FQ.R:=.le (.v 4) (.k 65)
private noncomputable def fr235:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 4)
private noncomputable def fr236:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def fr237:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr238:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr239:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr240:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr241:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def fr242:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr243:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr245:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr246:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr248:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr249:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr250:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 276216666 (.sub (.v 0) (.v 1))) (.mul 88108458 (.v 1))) (.mul (-134840195) (.v 2))) (.mul 32258905 (.v 3))) (.mul 35161792 (.sub (.v 4) (.v 5)))) (.mul (-67420097) (.v 6))) (.mul (-23000984) (.sub (.v 7) (.v 5)))) (.mul 3691220 (.v 8))) (.mul 32970528 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-15196810) (.v 16))) (.mul 20 (.v 10))) (.mul 328127 (.v 11))) (.mul 1588746 (.v 12))) (.mul 1519686 (.v 13))) (.k 0)
private noncomputable def fr251:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr252:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def fr253:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 14)) (.v 4))
private noncomputable def fr254:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def fr255:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr256:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr257:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr258:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr259:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr260:FQ.R:=.le (.v 2) (.k 69)
private noncomputable def fr261:FQ.R:=.eq (.v 14) (.mul 2 (.k 64))
private noncomputable def fr262:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr263:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def fr264:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr265:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr266:FQ.R:=.le (.k 2) (.v 14)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr111,fr112,fr113],[1,1,1]⟩,⟨[fr111,fr141,fr142],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr175,fr2,fr193,fr27,fr194],[3,2,1,1,2]⟩]
private theorem frk1:FQ.allOk 4 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr73,fr74,fr75,fr76,fr77],[1,(-4),4,4,4]⟩,⟨[fr105,fr106,fr107,fr108,fr109,fr110],[12,1,6,(-6),2,10]⟩,⟨[fr105,fr163,fr164,fr108,fr109,fr165],[12,(-6),1,(-6),2,10]⟩,⟨[fr180,fr105,fr181,fr182,fr183,fr184],[2,2,(-1),1,1,4]⟩,⟨[fr105,fr163,fr164,fr165,fr108,fr109],[12,(-6),1,10,(-6),2]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr52,fr53,fr54,fr55,fr56],[4,4,4,1,4]⟩,⟨[fr16,fr52,fr66,fr67,fr68,fr69,fr26],[7,1,1,3,1,2,3]⟩,⟨[fr52,fr132,fr133,fr134,fr135,fr136,fr137],[6,1,6,6,(-7),5,11]⟩,⟨[fr175,fr52,fr176,fr17,fr177,fr178,fr179],[5,3,3,3,4,1,6]⟩,⟨[fr175,fr21,fr195,fr196,fr197,fr198],[2,1,1,1,(-3),1]⟩,⟨[fr200,fr195,fr203,fr197,fr198],[1,1,1,(-5),1]⟩,⟨[fr175,fr52,fr176,fr17,fr178,fr221,fr222],[5,3,3,3,1,(-4),6]⟩,⟨[fr21,fr134,fr135,fr197,fr236,fr237,fr238],[1,1,(-1),(-1),1,1,3]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr175,fr176,fr224,fr195,fr225,fr197,fr198,fr226],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr52,fr176,fr6,fr245,fr246,fr224,fr247,fr248],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr175,fr176,fr245,fr224,fr195,fr197,fr198,fr256],[3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr52,fr200,fr246,fr224,fr136,fr203],[3,3,1,2,1,2]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr16,fr29,fr15,fr52,fr66,fr153,fr154,fr155,fr156],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr16,fr29,fr15,fr52,fr66,fr153,fr154,fr155,fr157],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr52,fr199,fr200,fr201,fr202,fr203,fr204],[3,1,3,1,2,2,1]⟩,⟨[fr52,fr176,fr134,fr205,fr206,fr207,fr208,fr209],[12,8,4,4,12,8,3,12]⟩,⟨[fr258,fr205,fr206,fr207,fr208,fr259,fr192,fr260],[14,4,12,8,3,6,6,12]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[3,1850196,87876170,10022866,2485404,10023766,7982631,20043935,7983531,7897986,(-2680498),311304,530073,1280052,15000000000]⟩,⟨[fr0,fr1,fr15,fr16,fr17,fr3,fr4,fr18,fr19,fr7,fr10,fr11,fr12,fr13,fr20],[2,1233464,94632714,325064000,70588978,65266024,1656936,9997338523,2661477,125265526,(-55105788),207536,353382,853368,170487016]⟩,⟨[fr0,fr1,fr21,fr2,fr4,fr18,fr5,fr6,fr8,fr10,fr11,fr12,fr13,fr22,fr23],[2,1233464,5266522,65266024,1656936,10000000000,1,55942668,30632811,10160236,207536,353382,853368,25309858,25311056]⟩,⟨[fr0,fr1,fr29,fr2,fr3,fr4,fr18,fr19,fr10,fr11,fr12,fr13,fr26,fr27,fr30],[6,3700392,34822546,170487016,25311056,4970808,29992015569,7984431,5169652,622608,1060146,2560104,41279918,47730096,91898436]⟩,⟨[fr0,fr1,fr16,fr2,fr4,fr18,fr19,fr7,fr9,fr10,fr11,fr12,fr13,fr26,fr31],[2,1233464,9401024,65266024,1656936,9997338523,2661477,20044534,25311056,(-15150820),207536,353382,853368,5322954,14722778]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr19,fr7,fr8,fr9,fr10,fr11,fr12,fr39,fr40],[3,1850196,87876170,10022866,10023766,30007982631,15000000000,20043935,7983531,7897986,(-2680498),311304,530073,2485404,1280052]⟩,⟨[fr0,fr1,fr41,fr42,fr16,fr29,fr17,fr2,fr4,fr6,fr19,fr7,fr9,fr43,fr44],[2,1233464,207536,353382,9401024,14722778,5322954,65266024,1656936,19994677046,10000000000,5321756,25311056,(-3787705),853368]⟩,⟨[fr0,fr1,fr41,fr42,fr16,fr29,fr17,fr2,fr6,fr19,fr7,fr9,fr43,fr39,fr40],[2,1233464,207536,353382,9401024,14722778,5322954,65266024,19994677046,10000000000,5321756,25311056,(-3787705),1656936,853368]⟩,⟨[fr0,fr1,fr41,fr42,fr16,fr29,fr17,fr2,fr4,fr6,fr19,fr7,fr9,fr45,fr46],[2,1233464,207536,353382,9401024,14722778,5322954,65266024,1656936,19994677046,10000000000,5321756,25311056,3787705,853368]⟩,⟨[fr0,fr1,fr41,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr7,fr48,fr49,fr50,fr51],[12,7400784,1245216,18691588,12900356,340974032,50622112,9941616,119968062276,60000000000,165105284,82559836,23224785,2120292,5120208]⟩,⟨[fr0,fr1,fr41,fr42,fr47,fr21,fr2,fr3,fr6,fr19,fr7,fr48,fr49,fr39,fr40],[12,7400784,1245216,2120292,18691588,12900356,340974032,50622112,119968062276,60000000000,165105284,82559836,23224785,9941616,5120208]⟩,⟨[fr0,fr1,fr41,fr42,fr47,fr2,fr3,fr4,fr6,fr19,fr7,fr48,fr57,fr27,fr58],[12,7400784,1245216,2120292,31591944,340974032,50622112,9941616,119968062276,60000000000,152204928,82559836,5120208,12900356,18104577]⟩,⟨[fr0,fr1,fr41,fr42,fr47,fr2,fr3,fr4,fr59,fr7,fr60,fr57,fr61,fr27,fr14],[12,7400784,1245216,2120292,31591944,351619940,39976204,9941616,31937724,80291000,126095,5120208,71913928,127397916,60000000000]⟩,⟨[fr0,fr1,fr41,fr42,fr21,fr62,fr2,fr4,fr18,fr19,fr57,fr61,fr27,fr63,fr64],[4,2466928,415072,706764,10530648,2396,130532048,3313872,19994677046,5322954,1706736,61265624,122531244,9281547,50619716]⟩,⟨[fr0,fr1,fr41,fr42,fr21,fr2,fr4,fr18,fr19,fr48,fr57,fr61,fr27,fr63,fr64],[4,2466928,415072,706764,10530648,130532048,3313872,19994677046,5322954,2396,1706736,61265624,122531244,9281547,50622112]⟩,⟨[fr0,fr1,fr41,fr42,fr16,fr29,fr3,fr4,fr18,fr19,fr57,fr61,fr65,fr30,fr20],[2,1233464,207536,353382,325064000,125265526,65266024,1656936,9997338523,2661477,853368,12069718,58519260,18563094,111967756]⟩,⟨[fr0,fr1,fr41,fr42,fr2,fr3,fr4,fr18,fr19,fr60,fr57,fr27,fr65,fr30,fr23],[4,2466928,415072,706764,125265526,5266522,3313872,19994677046,5322954,6034859,1706736,101465156,15912430,61265624,50734976]⟩,⟨[fr0,fr1,fr41,fr42,fr47,fr21,fr2,fr4,fr18,fr19,fr60,fr57,fr27,fr65,fr70],[4,2466928,415072,706764,61265624,10533044,130532048,3313872,19994677046,5322954,6034859,1706736,122531244,10645908,61268020]⟩,⟨[fr0,fr1,fr41,fr42,fr21,fr2,fr4,fr18,fr60,fr57,fr32,fr71,fr34,fr35,fr72],[4,2466928,415072,706764,10533044,130532048,3313872,20000000000,6034859,1706736,122531244,30634010,10645908,61265624,41279918]⟩,⟨[fr0,fr1,fr41,fr42,fr29,fr2,fr4,fr18,fr78,fr57,fr32,fr34,fr35,fr79,fr80],[1,616732,103768,176691,6648885,32633012,828468,5000000000,9282146,426684,5419634,2661477,9281547,3373382,6034859]⟩,⟨[fr231,fr1,fr21,fr16,fr2,fr4,fr6,fr19,fr8,fr9,fr78,fr10,fr11,fr12,fr13],[1,3691220,32848569,1199,188108208,20,10012160808,5000000000,12160808,55259289,600,(-32258305),328127,1588746,1519686]⟩,⟨[fr231,fr1,fr21,fr16,fr2,fr6,fr19,fr8,fr9,fr78,fr10,fr11,fr12,fr39,fr40],[1,3691220,32848569,1199,188108208,10012160808,5000000000,12160808,55259289,600,(-32258305),328127,1588746,20,1519686]⟩,⟨[fr231,fr1,fr41,fr42,fr15,fr21,fr17,fr2,fr4,fr6,fr19,fr8,fr9,fr43,fr44],[4,14764880,1312508,6354984,2,131394276,2398,752432832,80,40048638436,20000000000,48640834,221039556,(-32258905),6078744]⟩,⟨[fr231,fr1,fr41,fr42,fr15,fr21,fr17,fr2,fr6,fr19,fr8,fr9,fr43,fr39,fr40],[4,14764880,1312508,6354984,2,131394276,2398,752432832,40048638436,20000000000,48640834,221039556,(-32258905),80,6078744]⟩,⟨[fr231,fr1,fr41,fr42,fr15,fr21,fr17,fr2,fr4,fr6,fr19,fr8,fr9,fr45,fr46],[4,14764880,1312508,6354984,2,131394276,2398,752432832,80,40048638436,20000000000,48640834,221039556,32258905,6078744]⟩,⟨[fr231,fr1,fr41,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr7,fr48,fr49,fr50,fr51],[1,3691220,328127,6259754,81848104,169688245,18419963,20,9987839192,5000000000,61160343,30580771,8790448,1588746,1519686]⟩,⟨[fr231,fr1,fr41,fr42,fr47,fr21,fr2,fr3,fr6,fr19,fr7,fr48,fr49,fr39,fr40],[1,3691220,328127,1588746,6259754,81848104,169688245,18419963,9987839192,5000000000,61160343,30580771,8790448,20,1519686]⟩,⟨[fr231,fr1,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr7,fr48,fr60,fr57],[1,3691220,328127,1588746,6259754,81848104,169688245,18419963,20,9987839192,5000000000,61160343,30580771,7270762,1519686]⟩]
private theorem frk6:FQ.allOk 14 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr21,fr2,fr4,fr18,fr10,fr11,fr12,fr13,fr25,fr32,fr33,fr34,fr35,fr36],[1,616732,2633261,32633012,828468,5000000000,(-20230938),103768,176691,426684,12655528,30632811,12655528,2661477,15316406,27972533]⟩,⟨[fr0,fr1,fr15,fr2,fr3,fr4,fr18,fr19,fr7,fr9,fr10,fr11,fr12,fr13,fr37,fr38],[6,3700392,6564238,186397048,9401024,4970808,29992015569,7984431,50732578,47730096,24089360,622608,1060146,2560104,50739772,25369886]⟩,⟨[fr0,fr1,fr41,fr42,fr47,fr2,fr3,fr4,fr18,fr19,fr7,fr60,fr57,fr27,fr37,fr38],[6,3700392,622608,1060146,57075890,170487016,25311056,4970808,29992015569,7984431,34822546,19372268,2560104,47730096,82559836,41279918]⟩,⟨[fr81,fr41,fr42,fr47,fr29,fr62,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr84,fr57,fr85],[1,103768,176691,3865547,12683744,2535382,29259630,3373382,828468,10001794062,5000000000,4455539,616732,9181251,426684,6034859]⟩,⟨[fr81,fr41,fr42,fr47,fr29,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr84,fr92,fr46,fr85],[6,622608,1060146,23193282,76102464,170487016,25311056,4970808,59990481316,30000000000,6450178,3700392,65229034,1292413,2560104,41279918]⟩,⟨[fr81,fr42,fr47,fr29,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr84,fr93,fr11,fr46,fr85],[6,1060146,23193282,76102464,170487016,25311056,4970808,59990481316,30000000000,6450178,3700392,65229034,1292413,622608,2560104,41279918]⟩,⟨[fr81,fr1,fr42,fr2,fr4,fr6,fr19,fr94,fr95,fr96,fr97,fr93,fr11,fr46,fr27,fr98],[1,616732,176691,31203821,828468,9997338523,5000000000,1654312,1429191,4090668,6938764,(-1179257),103768,426684,23261735,3505199]⟩,⟨[fr81,fr1,fr42,fr29,fr2,fr3,fr4,fr18,fr94,fr93,fr11,fr46,fr32,fr34,fr98,fr114],[6,3700392,1060146,16735910,170487016,25311056,4970808,30000000000,18086636,1292413,622608,2560104,47730096,15968862,21031194,41279918]⟩,⟨[fr81,fr41,fr42,fr47,fr21,fr2,fr4,fr6,fr19,fr82,fr83,fr95,fr115,fr97,fr116,fr46],[2,207536,353382,7277114,3904582,64812044,1656936,20054126748,10000000000,59449702,1233464,453980,5776934,23495136,3560715,853368]⟩,⟨[fr81,fr1,fr2,fr3,fr4,fr5,fr6,fr19,fr117,fr121,fr98,fr138,fr139,fr130,fr27,fr23],[1,616732,31654063,978949,828468,3865547,9997338523,5000000000,3425806,225121,3505199,103768,176691,426684,25816531,9043318]⟩,⟨[fr81,fr1,fr47,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr117,fr98,fr138,fr139,fr130,fr140],[2,1233464,7731094,25369886,25367488,49949019,15317005,1656936,19994677046,10000000000,15483190,7010398,207536,353382,853368,20639959]⟩,⟨[fr81,fr1,fr29,fr2,fr3,fr4,fr18,fr94,fr117,fr98,fr138,fr139,fr130,fr32,fr34,fr143],[3,1850196,8367955,85243508,12655528,2485404,15000000000,9043318,2584826,10515597,311304,530073,1280052,23865048,7984431,20639959]⟩,⟨[fr81,fr1,fr47,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr98,fr167,fr11,fr50,fr51,fr169],[4,2466928,15462188,50739772,50734976,99898038,30634010,3313872,39989354092,20000000000,14020796,7741595,415072,706764,1706736,41279918]⟩,⟨[fr81,fr1,fr42,fr47,fr29,fr2,fr4,fr6,fr19,fr82,fr171,fr172,fr98,fr173,fr11,fr40],[6,3700392,1060146,3205180,60133602,195798072,4970808,60003842750,30000000000,19811612,25962913,9994051,61007398,(-11363115),622608,2560104]⟩,⟨[fr81,fr1,fr41,fr42,fr47,fr21,fr29,fr2,fr4,fr82,fr171,fr172,fr98,fr174,fr46,fr14],[6,3700392,622608,1060146,3205180,3842750,63976352,195798072,4970808,15968862,25962913,9994051,61007398,11363115,2560104,30000000000]⟩,⟨[fr81,fr1,fr41,fr42,fr47,fr29,fr2,fr4,fr6,fr19,fr82,fr171,fr172,fr98,fr46,fr214],[6,3700392,622608,1060146,3205180,60133602,195798072,4970808,60003842750,30000000000,19811612,25962913,9994051,61007398,2560104,11363115]⟩,⟨[fr81,fr41,fr42,fr47,fr29,fr2,fr4,fr6,fr19,fr82,fr171,fr172,fr228,fr229,fr51,fr230],[6,622608,1060146,3205180,60133602,195798072,4970808,60003842750,30000000000,19811612,25962913,9994051,58540470,1233464,2560104,11363115]⟩,⟨[fr232,fr41,fr42,fr47,fr21,fr62,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr84,fr57,fr85],[1,328127,1588746,34449569,20687761,4493169,171185968,16922240,20,10054990427,5000000000,67151235,3691220,46660506,1519686,29083048]⟩,⟨[fr232,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr115,fr96,fr92,fr46],[4,1312508,6354984,61497552,205074128,678752980,73679852,80,40195998140,20000000000,244641372,14764880,46022360,76300724,4581021,6078744]⟩,⟨[fr232,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr84,fr93,fr11,fr46,fr85],[4,6354984,137798276,82751044,678752980,73679852,80,40195998140,20000000000,244641372,14764880,198623808,4581021,1312508,6078744,122323084]⟩,⟨[fr232,fr41,fr42,fr47,fr21,fr2,fr4,fr6,fr19,fr82,fr83,fr115,fr96,fr97,fr116,fr46],[4,1312508,6354984,135177404,352433832,752432832,80,40490717548,20000000000,539360780,14764880,46022360,2620872,221039556,32258905,6078744]⟩,⟨[fr232,fr1,fr21,fr17,fr2,fr4,fr5,fr6,fr19,fr117,fr98,fr138,fr139,fr130,fr27,fr64],[1,3691220,88108458,32971128,188108208,20,34449569,9987839192,5000000000,(-32258905),15196810,328127,1588746,1519686,134840195,55259889]⟩,⟨[fr232,fr1,fr47,fr16,fr52,fr2,fr3,fr4,fr6,fr19,fr121,fr98,fr138,fr139,fr130,fr65],[2,7382440,68899138,2398,6213730,350171241,32258905,40,19975678384,10000000000,35161792,30393620,656254,3177492,3039372,91742313]⟩,⟨[fr232,fr1,fr47,fr21,fr2,fr4,fr18,fr117,fr98,fr138,fr139,fr130,fr32,fr34,fr143,fr239],[1,3691220,22288761,88108458,188108208,20,5000000000,23000984,15196810,328127,1588746,1519686,134840195,12160808,12160808,55259889]⟩,⟨[fr232,fr1,fr21,fr2,fr3,fr4,fr6,fr19,fr98,fr167,fr11,fr50,fr51,fr241,fr27,fr242],[4,14764880,205074128,678752980,73679852,80,39951356768,20000000000,60787240,4581021,1312508,6354984,6078744,15475192,244641372,137798276]⟩,⟨[fr232,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr98,fr167,fr11,fr50,fr51,fr168,fr27],[4,14764880,137798276,205074128,678752980,73679852,80,39951356768,20000000000,60787240,4581021,1312508,6354984,6078744,122323084,244641372]⟩,⟨[fr232,fr1,fr41,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr98,fr170,fr12,fr40,fr244,fr27],[4,14764880,1312508,15475192,205074128,678752980,73679852,80,39951356768,20000000000,60787240,4581021,6354984,6078744,122323084,244641372]⟩,⟨[fr232,fr1,fr41,fr42,fr47,fr21,fr29,fr2,fr4,fr82,fr171,fr172,fr98,fr174,fr46,fr14],[12,44294640,3937524,19064952,240998504,937824040,543641212,2257298496,240,145929696,232127858,86198162,527154368,96776715,18236232,60000000000]⟩,⟨[fr232,fr1,fr41,fr42,fr47,fr21,fr2,fr4,fr6,fr19,fr82,fr171,fr172,fr98,fr46,fr214],[12,44294640,3937524,19064952,240998504,394182828,2257298496,240,120543641212,60000000000,689570908,232127858,86198162,527154368,18236232,96776715]⟩,⟨[fr232,fr41,fr42,fr47,fr21,fr2,fr4,fr6,fr19,fr82,fr171,fr172,fr261,fr262,fr51,fr217],[12,3937524,19064952,240998504,394182828,2257298496,240,120543641212,60000000000,689570908,232127858,86198162,482859728,(-44294640),18236232,96776715]⟩,⟨[fr232,fr21,fr16,fr2,fr4,fr18,fr19,fr171,fr228,fr229,fr51,fr220,fr11,fr50,fr223,fr264],[12,394182828,1034392332,2257298496,240,59927035152,72964848,663118668,152831960,14764880,18236232,(-96776715),3937524,19064952,413394828,930583800]⟩,⟨[fr232,fr41,fr42,fr47,fr21,fr2,fr4,fr6,fr19,fr82,fr171,fr172,fr228,fr229,fr51,fr230],[12,3937524,19064952,240998504,394182828,2257298496,240,120543641212,60000000000,689570908,232127858,86198162,497624608,14764880,18236232,96776715]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr4,fr18,fr19,fr24,fr7,fr9,fr10,fr11,fr12,fr13,fr25,fr26,fr27,fr28],[2,1233464,65266024,1656936,9997338523,2661477,7361389,12683145,17949667,(-22512209),207536,353382,853368,7361389,20045732,12683143,7361389]⟩,⟨[fr0,fr1,fr41,fr42,fr16,fr29,fr3,fr4,fr18,fr19,fr24,fr7,fr60,fr57,fr25,fr28,fr65],[4,2466928,415072,706764,650128000,189265428,130532048,3313872,19994677046,5322954,199796076,61265624,6034859,1706736,199796076,199796076,540770108]⟩,⟨[fr86,fr41,fr42,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr88,fr89,fr90,fr57,fr91],[5,518840,883455,19327735,1504838,42778761,20639959,135192527,27972533,4142340,49986692615,25000000000,3083660,26837583,2383584,2133420,20639959]⟩,⟨[fr86,fr41,fr42,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr88,fr89,fr92,fr46,fr91],[5,518840,883455,19327735,1504838,42778761,20639959,135192527,27972533,4142340,49986692615,25000000000,3083660,26837583,4517004,2133420,20639959]⟩,⟨[fr86,fr42,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr93,fr11,fr46,fr91,fr99,fr100],[5,883455,19327735,1504838,42778761,20639959,135192527,27972533,4142340,49986692615,25000000000,4517004,518840,2133420,20639959,(-26837583),(-3083660)]⟩,⟨[fr86,fr42,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr93,fr11,fr46,fr91,fr101,fr102],[15,2650365,57983205,4514514,128336283,61919877,405577581,83917599,12427020,149960077845,75000000000,13551012,1556520,6400260,61919877,(-77429089),3083660]⟩,⟨[fr86,fr42,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr93,fr11,fr46,fr91,fr103,fr104],[5,883455,19327735,1504838,42778761,20639959,135192527,27972533,4142340,49986692615,25000000000,4517004,518840,2133420,20639959,23753923,3083660]⟩,⟨[fr86,fr42,fr47,fr29,fr2,fr3,fr4,fr18,fr93,fr11,fr46,fr91,fr32,fr33,fr34,fr99,fr100],[5,883455,19327735,42778761,135192527,27972533,4142340,25000000000,4517004,518840,2133420,20639959,(-1504838),(-20639959),13307385,(-26837583),(-3083660)]⟩,⟨[fr86,fr42,fr47,fr29,fr2,fr3,fr4,fr18,fr93,fr11,fr46,fr91,fr32,fr33,fr34,fr101,fr102],[15,2650365,57983205,128336283,405577581,83917599,12427020,75000000000,13551012,1556520,6400260,61919877,(-4514514),(-61919877),39922155,(-77429089),3083660]⟩,⟨[fr86,fr42,fr47,fr29,fr2,fr3,fr4,fr18,fr93,fr11,fr46,fr91,fr32,fr33,fr34,fr103,fr104],[5,883455,19327735,42778761,135192527,27972533,4142340,25000000000,4517004,518840,2133420,20639959,(-1504838),(-20639959),13307385,23753923,3083660]⟩,⟨[fr81,fr1,fr47,fr29,fr2,fr3,fr4,fr6,fr19,fr82,fr84,fr121,fr11,fr50,fr122,fr119,fr123],[6,3700392,23193282,78687290,173071842,22726230,4970808,59987896490,30000000000,3865352,61528642,2584826,622608,1060146,20639959,2560104,20639959]⟩,⟨[fr81,fr1,fr47,fr29,fr2,fr3,fr4,fr6,fr19,fr82,fr84,fr121,fr127,fr125,fr12,fr126,fr123],[6,3700392,23193282,78687290,173071842,22726230,4970808,59987896490,30000000000,3865352,61528642,2584826,20639959,622608,1060146,2560104,20639959]⟩,⟨[fr81,fr1,fr47,fr29,fr2,fr3,fr4,fr6,fr19,fr82,fr84,fr121,fr131,fr125,fr129,fr130,fr123],[6,3700392,23193282,78687290,173071842,22726230,4970808,59987896490,30000000000,3865352,61528642,2584826,20639959,622608,1060146,2560104,20639959]⟩,⟨[fr81,fr47,fr29,fr2,fr3,fr4,fr5,fr6,fr19,fr83,fr117,fr148,fr149,fr150,fr151,fr152,fr123],[3,6290687,24214235,85243508,12655528,2485404,5305954,29992015569,15000000000,1850196,2584826,8531043,311304,530073,4940523,1280052,3401481]⟩,⟨[fr86,fr1,fr42,fr16,fr29,fr3,fr4,fr6,fr19,fr89,fr94,fr158,fr159,fr160,fr93,fr11,fr46],[3,1850196,530073,275829066,93611463,27310058,2485404,29992015569,15000000000,60073381,23697848,35294489,114552568,(-35294489),25620716,311304,1280052]⟩,⟨[fr86,fr1,fr41,fr42,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr89,fr94,fr158,fr160,fr161,fr44],[5,3083660,518840,883455,1504838,41466537,114552568,7332574,4142340,49986692615,25000000000,23753923,1312224,20639959,(-20639959),4517004,2133420]⟩,⟨[fr86,fr1,fr47,fr29,fr87,fr2,fr4,fr6,fr19,fr89,fr158,fr160,fr11,fr50,fr51,fr162,fr27],[1,616732,77842,4942149,3953890,25057602,828468,9997338523,5000000000,11977991,3787705,(-7741595),103768,176691,426684,9034008,10539842]⟩,⟨[fr86,fr1,fr47,fr21,fr2,fr4,fr18,fr160,fr166,fr167,fr11,fr50,fr51,fr32,fr33,fr34,fr168],[2,1233464,7731094,5266522,65266024,1656936,10000000000,25311056,57632510,(-3787705),207536,353382,853368,61265622,25311056,5322954,55945066]⟩,⟨[fr86,fr1,fr41,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr89,fr94,fr158,fr160,fr170,fr12,fr40],[5,3083660,518840,1504838,41466537,114552568,7332574,4142340,49986692615,25000000000,23753923,1312224,20639959,(-20639959),4517004,883455,2133420]⟩,⟨[fr86,fr1,fr41,fr42,fr47,fr21,fr2,fr4,fr18,fr19,fr160,fr166,fr174,fr46,fr27,fr185,fr186],[2,1233464,207536,353382,7731094,5266522,65266024,1656936,9997338523,2661477,25311056,57632510,3787705,853368,61265622,25311056,55945066]⟩,⟨[fr86,fr1,fr41,fr42,fr47,fr2,fr4,fr18,fr19,fr160,fr166,fr174,fr46,fr187,fr188,fr27,fr189],[6,3700392,622608,1060146,55438999,195798072,4970808,29992015569,7984431,19988102,61007398,11363115,2560104,48045283,7899783,175897083,35956964]⟩,⟨[fr86,fr1,fr41,fr42,fr47,fr29,fr2,fr4,fr18,fr160,fr171,fr166,fr174,fr46,fr32,fr33,fr34],[6,3700392,622608,1060146,23193282,40145500,195798072,4970808,30000000000,19988102,55945066,61007398,11363115,2560104,(-80128898),19988102,15968862]⟩,⟨[fr86,fr1,fr41,fr42,fr21,fr87,fr4,fr18,fr19,fr190,fr160,fr166,fr174,fr46,fr191,fr27,fr192],[18,11101176,1867824,3180438,392598619,23953293,14912424,89976046707,23953293,83917599,227799504,183022194,34089345,7680312,4779251,556169849,587394216]⟩,⟨[fr86,fr1,fr41,fr42,fr2,fr4,fr18,fr19,fr89,fr190,fr160,fr46,fr210,fr211,fr212,fr213,fr27],[28,17268496,2905504,4947348,913724336,23197104,139962739322,37260678,6963996,21966572,(-8621640),11947152,56346575,74521356,3915796,437497780,853802912]⟩,⟨[fr86,fr41,fr42,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr94,fr158,fr160,fr99,fr100,fr51,fr215],[5,518840,883455,1504838,41466537,114552568,7332574,4142340,49986692615,25000000000,1312224,20639959,(-20639959),(-26837583),(-3083660),2133420,4517004]⟩,⟨[fr86,fr42,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr94,fr158,fr160,fr99,fr100,fr51,fr216,fr11],[5,883455,1504838,41466537,114552568,7332574,4142340,49986692615,25000000000,1312224,20639959,(-20639959),(-26837583),(-3083660),2133420,4517004,518840]⟩,⟨[fr86,fr41,fr42,fr47,fr29,fr2,fr4,fr6,fr19,fr190,fr160,fr171,fr99,fr100,fr51,fr27,fr217],[6,622608,1060146,3205180,60133602,195798072,4970808,59984031138,30000000000,19988102,59964306,15968862,57307006,(-3700392),2560104,59787816,11363115]⟩,⟨[fr86,fr41,fr42,fr47,fr29,fr2,fr3,fr4,fr18,fr160,fr99,fr100,fr51,fr32,fr33,fr34,fr215],[5,518840,883455,19327735,42778761,135192527,27972533,4142340,25000000000,(-20639959),(-26837583),(-3083660),2133420,(-1504838),(-20639959),13307385,4517004]⟩,⟨[fr86,fr42,fr47,fr29,fr2,fr3,fr4,fr18,fr160,fr99,fr100,fr51,fr32,fr33,fr34,fr216,fr11],[5,883455,19327735,42778761,135192527,27972533,4142340,25000000000,(-20639959),(-26837583),(-3083660),2133420,(-1504838),(-20639959),13307385,4517004,518840]⟩,⟨[fr86,fr41,fr42,fr47,fr29,fr2,fr4,fr18,fr160,fr171,fr99,fr100,fr51,fr32,fr33,fr34,fr217],[6,622608,1060146,23193282,40145500,195798072,4970808,30000000000,19988102,55945066,57307006,(-3700392),2560104,(-80128898),19988102,15968862,11363115]⟩,⟨[fr86,fr41,fr42,fr16,fr29,fr2,fr3,fr4,fr6,fr19,fr94,fr158,fr160,fr101,fr102,fr51,fr218],[15,1556520,2650365,4514514,124399611,343657704,21997722,12427020,149960077845,75000000000,3936672,61919877,(-61919877),(-77429089),3083660,6400260,13551012]⟩,⟨[fr86,fr47,fr16,fr29,fr2,fr3,fr4,fr219,fr158,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr14],[15,9370713,17821899,128336283,356965089,35305107,12427020,13307385,48612492,(-61919877),(-77429089),3083660,6400260,13551012,1556520,2650365,75000000000]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr86,fr2,fr3,fr4,fr18,fr19,fr158,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr187,fr27,fr223],[12,374445852,14448840,9941616,59984031138,15968862,1350726,51558456,140245444,2466928,5120208,(-14826447),1245216,2120292,52909182,304395468,97945020]⟩,⟨[fr86,fr21,fr2,fr4,fr18,fr94,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr32,fr33,fr34,fr227],[6,160441482,195798072,4970808,30000000000,144641916,75933168,170430602,1233464,2560104,(-11363115),622608,1060146,39154950,75933168,15968862,167835198]⟩,⟨[fr86,fr21,fr4,fr18,fr19,fr190,fr158,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr191,fr27,fr192],[18,326061694,14912424,89976046707,23953293,43995444,47906586,84079746,47870514,3700392,7680312,(-10136052),1867824,3180438,7440728,367204982,491581044]⟩,⟨[fr86,fr16,fr29,fr2,fr3,fr4,fr18,fr19,fr94,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr211],[6,447628920,99295746,87927180,107870892,4970808,29992015569,7984431,100646472,(-123839754),(-229115242),1233464,2560104,42572331,622608,1060146,123839754]⟩,⟨[fr86,fr41,fr42,fr47,fr29,fr2,fr3,fr4,fr6,fr19,fr88,fr190,fr158,fr160,fr171,fr104,fr51],[7,726376,1236837,5992692,60191233,185367850,9964636,5799276,69981369661,35000000000,471471,4516838,16549299,(-2998785),12045676,3845653,2986788]⟩,⟨[fr233,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr88,fr89,fr90,fr57,fr91],[20,6562540,31774920,688991380,780724472,3271441816,490722344,400,201224636868,100000000000,366945272,366969252,73824400,503826704,53672927,30393720,366969252]⟩,⟨[fr233,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr219,fr88,fr89,fr93,fr11,fr46,fr91,fr234],[28,44484888,964587932,946236152,4506629488,760400336,560,281861269724,140000000000,733924116,103354160,1145691712,154387833,9187556,42551208,733924116,366945272]⟩,⟨[fr233,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr88,fr93,fr11,fr46,fr91,fr235],[12,19064952,413394828,569200024,2013247760,244050736,240,120634016780,60000000000,572845856,69033540,44294640,25248653,3937524,18236232,69033540,251913352]⟩,⟨[fr232,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr84,fr121,fr11,fr50,fr122,fr119,fr123],[2,7382440,68899138,36794501,343957511,32258905,40,20097999070,10000000000,122320686,91929464,4581021,656254,3177492,30580771,3039372,30580771]⟩,⟨[fr232,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr84,fr121,fr127,fr125,fr12,fr126,fr123],[2,7382440,68899138,36794501,343957511,32258905,40,20097999070,10000000000,122320686,91929464,4581021,30580771,656254,3177492,3039372,30580771]⟩,⟨[fr232,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr84,fr121,fr131,fr125,fr129,fr130,fr123],[2,7382440,68899138,36794501,343957511,32258905,40,20097999070,10000000000,122320686,91929464,4581021,30580771,656254,3177492,3039372,30580771]⟩,⟨[fr232,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr83,fr117,fr148,fr149,fr150,fr151,fr152,fr123],[1,34449569,41356042,169688245,18419963,20,10007662973,5000000000,19823781,3691220,4581021,20668281,328127,1588746,8319390,1519686,4956245]⟩,⟨[fr233,fr1,fr42,fr16,fr29,fr3,fr4,fr6,fr19,fr89,fr94,fr158,fr159,fr160,fr93,fr11,fr46],[12,44294640,19064952,6061950756,1467462132,655146368,240,119854070304,60000000000,1419790408,387681236,801076064,2904472564,(-801076064),631334501,3937524,18236232]⟩,⟨[fr233,fr1,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr89,fr160,fr161,fr44],[20,73824400,6562540,31774920,688991380,780724472,3271441816,490722344,400,201224636868,100000000000,366945272,366969252,430002304,(-366969252),84066647,30393720]⟩,⟨[fr233,fr1,fr47,fr16,fr87,fr2,fr4,fr6,fr19,fr89,fr158,fr160,fr167,fr11,fr50,fr51,fr240],[4,14764880,351943596,165506884,131394276,399999000,80,39951356768,20000000000,554435144,176216916,(-307611192),55849553,1312508,6354984,6078744,390362236]⟩,⟨[fr233,fr1,fr47,fr21,fr2,fr4,fr18,fr160,fr166,fr167,fr11,fr50,fr51,fr168,fr32,fr33,fr34],[4,14764880,137798276,352433832,752432832,80,20000000000,221039556,502866352,(-32258905),1312508,6354984,6078744,490722344,539360780,221039556,48643232]⟩,⟨[fr233,fr1,fr41,fr47,fr21,fr2,fr4,fr6,fr19,fr219,fr89,fr158,fr160,fr170,fr12,fr40,fr243],[12,44294640,3937524,462028468,296901160,1496898160,240,120145915308,60000000000,97281668,772601952,380200168,(-477481836),93323369,19064952,18236232,428833808]⟩,⟨[fr233,fr1,fr41,fr21,fr2,fr4,fr18,fr94,fr160,fr166,fr170,fr12,fr40,fr244,fr32,fr33,fr34],[4,14764880,1312508,705357900,752432832,80,20000000000,352924068,221039556,502866352,(-32258905),6354984,6078744,490722344,186436712,221039556,48643232]⟩,⟨[fr233,fr1,fr42,fr47,fr21,fr87,fr2,fr4,fr6,fr19,fr190,fr160,fr166,fr173,fr11,fr40,fr27],[12,44294640,19064952,168033656,321217980,72964848,2257298496,240,119854070304,60000000000,245361172,663118668,527154368,(-96776715),3937524,18236232,1618082340]⟩,⟨[fr233,fr1,fr42,fr47,fr21,fr2,fr4,fr18,fr160,fr171,fr166,fr173,fr11,fr40,fr32,fr33,fr34],[12,44294640,19064952,413394828,566579152,2257298496,240,60000000000,172396324,490722344,527154368,(-96776715),3937524,18236232,(-344807036),172396324,145929696]⟩,⟨[fr233,fr1,fr41,fr42,fr2,fr4,fr18,fr19,fr160,fr166,fr174,fr46,fr187,fr188,fr27,fr249,fr186],[1,3691220,328127,1588746,188108208,20,4993919596,6080404,97713118,210623046,43106313,1519686,53658889,44054229,90785966,140166347,109873926]⟩,⟨[fr233,fr1,fr41,fr42,fr21,fr2,fr4,fr18,fr94,fr160,fr166,fr174,fr46,fr32,fr33,fr34,fr257],[4,14764880,1312508,6354984,705357900,752432832,80,20000000000,352924068,221039556,502866352,32258905,6078744,186436712,221039556,48643232,490722344]⟩,⟨[fr233,fr1,fr41,fr42,fr47,fr21,fr87,fr2,fr4,fr18,fr19,fr160,fr166,fr46,fr210,fr27,fr255],[1,3691220,328127,1588746,34449569,88108458,6080404,188108208,20,4993919596,6080404,(-6080404),3036002,1519686,7270347,134840195,61340293]⟩,⟨[fr233,fr1,fr41,fr42,fr15,fr21,fr2,fr4,fr18,fr19,fr190,fr160,fr166,fr174,fr46,fr211,fr27],[12,44294640,3937524,19064952,50860888,102323436,2257298496,240,59927035152,72964848,318326020,809048364,527154368,96776715,18236232,145929696,1618082340]⟩,⟨[fr233,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr160,fr99,fr100,fr51,fr215],[20,6562540,31774920,688991380,780724472,3271441816,490722344,400,201224636868,100000000000,366945272,366969252,(-366969252),(-503826704),(-73824400),30393720,84066647]⟩,⟨[fr233,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr160,fr99,fr100,fr51,fr216,fr11],[20,31774920,688991380,780724472,3271441816,490722344,400,201224636868,100000000000,366945272,366969252,(-366969252),(-503826704),(-73824400),30393720,84066647,6562540]⟩,⟨[fr233,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr160,fr101,fr102,fr51,fr218],[60,19687620,95324760,2066974140,2342173416,9814325448,1472167032,1200,603673910604,300000000000,1100835816,1100907756,(-1100907756),(-1437655712),73824400,91181160,252199941]⟩,⟨[fr233,fr47,fr21,fr2,fr3,fr4,fr219,fr190,fr101,fr102,fr51,fr220,fr11,fr50,fr27,fr223,fr14],[36,382492888,1699737456,6108776820,663118668,720,145929696,48643232,263922952,44294640,54708696,41229189,11812572,57194856,2055842652,809048364,180000000000]⟩,⟨[fr233,fr21,fr2,fr3,fr4,fr219,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr27,fr223,fr263,fr14],[60,3168963072,10227720276,1058772204,1200,243216160,139276728,1042713256,73824400,91181160,45502527,19687620,95324760,3612106724,2066974140,382492888,300000000000]⟩,⟨[fr233,fr47,fr21,fr2,fr4,fr18,fr19,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr27,fr263,fr265],[12,413394828,1057301496,2257298496,240,59927035152,72964848,663118668,1479069296,14764880,18236232,(-96776715),3937524,19064952,1618082340,663118668,1472167032]⟩,⟨[fr233,fr21,fr2,fr4,fr18,fr19,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr27,fr223,fr263,fr191],[12,1763149632,2257298496,240,59927035152,72964848,663118668,1479069296,14764880,18236232,(-96776715),3937524,19064952,1971006408,1472167032,663118668,352924068]⟩,⟨[fr233,fr21,fr2,fr3,fr4,fr18,fr19,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr27,fr266,fr188],[6,151538376,1043441769,85207479,120,29963517576,36482424,(-27411810),21592360,7382440,9118116,(-5784618),1968762,9532476,364862547,130760517,103348707]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr233,fr47,fr21,fr2,fr3,fr4,fr18,fr19,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr27,fr266],[60,2066974140,2342173416,9814325448,1472167032,1200,299635175760,364824240,(-1100907756),(-1437655712),73824400,91181160,252199941,19687620,95324760,2201743572,1100907756]⟩,⟨[fr233,fr21,fr2,fr4,fr18,fr94,fr160,fr101,fr102,fr51,fr220,fr11,fr50,fr32,fr33,fr34,fr227],[12,2116073700,2257298496,240,60000000000,1058772204,663118668,1479069296,14764880,18236232,(-96776715),3937524,19064952,559310136,663118668,145929696,1472167032]⟩,⟨[fr233,fr41,fr42,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr88,fr158,fr160,fr171,fr104,fr51],[6,1968762,9532476,163859956,251030671,989035075,53939257,120,60012702874,30000000000,85667722,5505944,42837458,(-42837458),84066647,16641376,9118116]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr86,fr1,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr89,fr117,fr11,fr50,fr118,fr119,fr120],[20,12334640,77310940,6019352,171115044,82559836,540770108,111890132,16569360,199946770460,100000000000,95015692,72272064,2075360,3533820,20639959,8533680,20639959]⟩,⟨[fr86,fr1,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr89,fr117,fr124,fr125,fr12,fr126,fr120],[20,12334640,77310940,6019352,171115044,82559836,540770108,111890132,16569360,199946770460,100000000000,95015692,72272064,20639959,2075360,3533820,8533680,20639959]⟩,⟨[fr86,fr1,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr89,fr117,fr128,fr125,fr129,fr130,fr120],[20,12334640,77310940,6019352,171115044,82559836,540770108,111890132,16569360,199946770460,100000000000,95015692,72272064,20639959,2075360,3533820,8533680,20639959]⟩,⟨[fr86,fr47,fr16,fr29,fr87,fr2,fr3,fr4,fr6,fr19,fr88,fr117,fr50,fr144,fr145,fr146,fr147,fr120],[20,77310940,6019352,171115044,82559836,540770108,111890132,16569360,199946770460,100000000000,12334640,72272064,2036581,2075360,1497239,107350332,8533680,20639959]⟩,⟨[fr233,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr89,fr121,fr11,fr50,fr118,fr119,fr120],[20,73824400,688991380,612591178,3439575110,322589050,400,201224636868,100000000000,366945272,366969252,430002304,168133294,6562540,31774920,91742313,30393720,91742313]⟩,⟨[fr233,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr89,fr121,fr124,fr125,fr12,fr126,fr120],[20,73824400,688991380,612591178,3439575110,322589050,400,201224636868,100000000000,366945272,366969252,430002304,168133294,91742313,6562540,31774920,30393720,91742313]⟩,⟨[fr233,fr1,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr89,fr121,fr128,fr125,fr129,fr130,fr120],[20,73824400,688991380,612591178,3439575110,322589050,400,201224636868,100000000000,366945272,366969252,430002304,168133294,91742313,6562540,31774920,30393720,91742313]⟩,⟨[fr233,fr47,fr21,fr2,fr3,fr4,fr6,fr19,fr82,fr219,fr88,fr117,fr11,fr50,fr145,fr146,fr147,fr120],[20,688991380,780724472,3271441816,490722344,400,201224636868,100000000000,366945272,366969252,73824400,336266588,6562540,820047,30954873,503826704,30393720,91742313]⟩,⟨[fr250,fr1,fr41,fr42,fr47,fr21,fr2,fr4,fr18,fr19,fr251,fr252,fr253,fr254,fr46,fr210,fr27,fr255],[1,3691220,328127,1588746,34449569,88108458,188108208,20,4993919596,6080404,6080404,6080404,(-6080404),3036002,1519686,7270347,134840195,61340293]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem capP64variationx65:Rules53 .p 64 ⟨276216666,88108458,-134840195,32258905,35161792,-67420097,-23000984,0,3691220,32970528,0,5000000000,-15196810,20,328127,1588746,1519686⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 20 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz kz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 21 ζ h.q.hc h.q.hi h.q.hv.1 h.bi un ut ezr erz kz z0x0 z0x1 z0x2 z0x3 z0x4
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so un ut ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 19 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases step53 r (65) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg z0x0 z0x1 z0x2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 7 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm z0x0 z0x1 z0x2 d0x0 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 21 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz re un ut hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 22 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.cz un ut hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 h.q.he.2 vr d1x0
     ·rcases step53 k (2) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 7 h.q.hi ie hk d0x0 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0 d2x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av cm hk hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 11 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hk rv lmu xmu g0x0 y d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg high.eq wax0 wax1
   ·rcases step53 r (52) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 24 ζ h.q.hc h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 4 hg high.eq wax0 d0x0 d1x1 d1x3
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d1x1 d1x5
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz un ut lm high.eq g0x0 wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz uv high.w2 high.w5 g0x0 wax0 wax1 d0x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 20 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut yn ya high.eq g0x0 wax1 eq7 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax1 eq7 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 ie high.w2 d0x1 d1x0 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 d0x1 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 ie high.w2 d0x1 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 25 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 26 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av high.eq g0x0 g0x1 y d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 27 ζ h.q.he.2 h.q.hi h.bi h.so h.cz av lm g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0
      ·rcases h.mains60 high with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 28 ζ h.q.hi h.bi h.so h.cz av high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 r (128) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 30 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 29 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 30 ζ h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ie lm high.eq d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 ie lm high.eq d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 31 ζ h.q.hi h.bi h.so h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ζ h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv high.w2 high.w5 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStationaryP64Fit65

section ProofsBranchE32Cert2x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 338353210 (.v 1))) (.mul (-413396877) (.v 2))) (.mul 170975940 (.v 3))) (.mul 117119327 (.sub (.v 4) (.v 5)))) (.mul (-243099613) (.v 6))) (.mul (-166231801) (.sub (.v 7) (.v 5)))) (.mul 13307648 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 44368934 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr8:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr14:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr16:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr17:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr18:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr20:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr21:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr22:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr24:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr25:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr26:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr27:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def Bfr28:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr29:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr30:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def Bfr31:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr32:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr33:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr34:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr35:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr36:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr37:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 338353210 (.v 1))) (.mul (-413396877) (.v 2))) (.mul 170975940 (.v 3))) (.mul 117119327 (.sub (.v 4) (.v 5)))) (.mul (-243099613) (.v 6))) (.mul (-166231801) (.sub (.v 7) (.v 5)))) (.mul 13307648 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 44368934 (.v 11))) (.mul 220602186 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr38:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr39:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr40:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def Bfr41:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr42:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr43:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def Bfr44:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr45:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def Bfr46:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr47:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr48:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def Bfr49:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr50:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr51:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr52:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr53:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr54:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def Bfr55:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr56:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def Bfr57:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def Bfr58:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr59:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def Bfr60:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr61:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr62:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def Bfr63:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr64:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def Bfr65:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr66:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def Bfr67:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr68:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr69:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 1))
private noncomputable def Bfr70:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def Bfr71:FQ.R:=.le (.mul 32 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr72:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def Bfr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr75:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def Bfr76:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr77:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 6)
private noncomputable def Bfr78:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr79:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr80:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr81:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr82:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr83:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def Bfr84:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def Bfr85:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr86:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def Bfr87:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def Bfr88:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr89:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr90:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr91:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr92:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr93:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def Bfr94:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def Bfr95:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr96:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr97:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr98:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr99:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def Bfr100:FQ.R:=.le (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6))
private noncomputable def Bfr101:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def Bfr102:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def Bfr103:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def Bfr104:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr105:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr106:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def Bfr107:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def Bfr108:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 7)
private noncomputable def Bfr109:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr110:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr111:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr112:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def Bfr113:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr114:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def Bfr115:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def Bfr116:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr117:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def Bfr118:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr119:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr120:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def Bfr121:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 11))
private noncomputable def Bfr122:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr123:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr124:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def Bfr125:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr126:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr127:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def Bfr128:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr129:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def Bfr130:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr131:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr132:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr133:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr134:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr135:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr136:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr137:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr138:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def Bfr139:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr140:FQ.R:=.le (.v 7) (.k 45)
private noncomputable def Bfr141:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr142:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 7)
private noncomputable def Bfr143:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr144:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr145:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def Bfr146:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def Bfr147:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def Bfr148:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def Bfr149:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def Bfr150:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 391308685 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 193693297 (.v 3))) (.mul 154320520 (.sub (.v 4) (.v 5)))) (.mul (-348013218) (.v 6))) (.mul (-195069341) (.sub (.v 7) (.v 5)))) (.mul 20374585 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 36911204 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr151:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr152:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr153:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def Bfr154:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def Bfr155:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def Bfr156:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr157:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 391308685 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 193693297 (.v 3))) (.mul 154320520 (.sub (.v 4) (.v 5)))) (.mul (-348013218) (.v 6))) (.mul (-195069341) (.sub (.v 7) (.v 5)))) (.mul 20374585 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 36911204 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 3476224 (.v 12))) (.k 0)
private noncomputable def Bfr158:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr159:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 1)))
private noncomputable def Bfr160:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr161:FQ.R:=.le (.mul 32 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr162:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr164:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 0))
private noncomputable def Bfr165:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr166:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def Bfr167:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def Bfr168:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def Bfr169:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def Bfr170:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def Bfr171:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def Bfr172:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr173:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr174:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr175:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr176:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr177:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 32 (.k 0))
private noncomputable def Bfr178:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr179:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr180:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def Bfr181:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def Bfr182:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def Bfr183:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def Bfr184:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def Bfr185:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr186:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr187:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def Bfr188:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def Bfr189:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def Bfr190:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr191:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr192:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr193:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr194:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def Bfr195:FQ.R:=.le (.v 2) (.k 64)
private noncomputable def Bfr196:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr197:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr198:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def Bfr199:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 7))
private noncomputable def Bfr200:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr201:FQ.R:=.eq (.v 8) (.mul 3 (.k 32))
private noncomputable def Bfr202:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def Bfr203:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 32))
private noncomputable def Bfr204:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 7))
private noncomputable def Bfr205:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def Bfr206:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def Bfr207:FQ.R:=.le (.v 2) (.k 63)
private noncomputable def Bfr208:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 32))
private noncomputable def Bfr210:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def Bfr211:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr212:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr213:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def Bfr214:FQ.R:=.le (.v 6) (.k 129)
private noncomputable def Bfr215:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 1)
private noncomputable def Bfr216:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def Bfr217:FQ.R:=.le (.v 0) (.k 63)
private noncomputable def Bfr218:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr219:FQ.R:=.le (.v 7) (.k 129)
private noncomputable def Bfr220:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def Bfr221:FQ.R:=.le (.v 2) (.k 65)
private noncomputable def Bfr222:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr223:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 0)
private noncomputable def Bfr224:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 32))
private noncomputable def Bfr225:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr226:FQ.R:=.le (.v 7) (.k 130)
private noncomputable def Bfr227:FQ.R:=.le (.add (.k 130) (.k 1)) (.v 7)
private noncomputable def Bfr228:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr229:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def Bfr230:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 285267800 (.sub (.v 0) (.v 1))) (.mul 132620323 (.v 1))) (.mul (-143324356) (.v 2))) (.mul 72449621 (.v 3))) (.mul 46318817 (.sub (.v 4) (.v 5)))) (.mul (-117511566) (.v 6))) (.mul (-69160102) (.sub (.v 7) (.v 5)))) (.mul 11106749 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 19552365 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr231:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def Bfr232:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 285267800 (.sub (.v 0) (.v 1))) (.mul 132620323 (.v 1))) (.mul (-143324356) (.v 2))) (.mul 72449621 (.v 3))) (.mul 46318817 (.sub (.v 4) (.v 5)))) (.mul (-117511566) (.v 6))) (.mul (-69160102) (.sub (.v 7) (.v 5)))) (.mul 11106749 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 19552365 (.v 11))) (.mul 116883530 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr233:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr234:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def Bfr235:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr236:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def Bfr237:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr238:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def Bfr239:FQ.R:=.le (.v 4) (.k 26)
private noncomputable def Bfr240:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 4)
private noncomputable def Bfr241:FQ.R:=.eq (.v 0) (.k 1)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr95,Bfr89],[1,1]⟩,⟨[Bfr89,Bfr241],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr88,Bfr89,Bfr90],[1,1,1]⟩,⟨[Bfr88,Bfr114,Bfr115],[1,1,1]⟩,⟨[Bfr222,Bfr223,Bfr224],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr2,Bfr110,Bfr111,Bfr42],[2,1,1,3]⟩,⟨[Bfr215,Bfr216,Bfr217,Bfr218],[2,2,2,1]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr151,Bfr176,Bfr177,Bfr165,Bfr155],[2,1,1,3,2]⟩,⟨[Bfr2,Bfr110,Bfr195,Bfr119,Bfr196],[2,1,3,1,3]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr23,Bfr102,Bfr103,Bfr104,Bfr105,Bfr106],[1,4,(-2),1,1,3]⟩,⟨[Bfr151,Bfr152,Bfr153,Bfr154,Bfr155],[1,2,2,1,1]⟩,⟨[Bfr23,Bfr136,Bfr166,Bfr42,Bfr167],[2,2,2,2,1]⟩,⟨[Bfr23,Bfr136,Bfr166,Bfr168,Bfr167],[2,2,2,2,1]⟩,⟨[Bfr136,Bfr166,Bfr168,Bfr178,Bfr167],[2,2,2,(-2),1]⟩,⟨[Bfr136,Bfr166,Bfr180,Bfr178,Bfr167],[2,2,2,(-2),1]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr116,Bfr117,Bfr118,Bfr110,Bfr119,Bfr120,Bfr121],[19,8,2,3,3,6,12]⟩,⟨[Bfr116,Bfr23,Bfr136,Bfr38,Bfr118,Bfr188,Bfr189],[5,3,3,3,1,(-4),6]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr23,Bfr136,Bfr79,Bfr137,Bfr138,Bfr85,Bfr139,Bfr101],[10,4,6,2,8,5,2,10]⟩,⟨[Bfr116,Bfr6,Bfr191,Bfr192,Bfr193,Bfr194,Bfr119,Bfr189],[80,24,7,(-3),3,(-34),12,51]⟩,⟨[Bfr23,Bfr136,Bfr131,Bfr191,Bfr192,Bfr194,Bfr195,Bfr197],[6,1,5,2,3,(-2),3,3]⟩,⟨[Bfr23,Bfr136,Bfr131,Bfr191,Bfr192,Bfr194,Bfr220,Bfr221],[3,2,1,1,3,2,3,3]⟩,⟨[Bfr116,Bfr136,Bfr192,Bfr193,Bfr178,Bfr228,Bfr194,Bfr229],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr23,Bfr79,Bfr80,Bfr81,Bfr82,Bfr83,Bfr21,Bfr84,Bfr85],[5,5,1,1,3,6,1,6,3]⟩,⟨[Bfr23,Bfr79,Bfr80,Bfr83,Bfr99,Bfr100,Bfr85,Bfr101],[12,8,2,4,2,4,3,6]⟩,⟨[Bfr2,Bfr130,Bfr131,Bfr132,Bfr83,Bfr133,Bfr134,Bfr135],[3,2,1,1,2,1,2,3]⟩,⟨[Bfr23,Bfr79,Bfr80,Bfr205,Bfr206,Bfr100,Bfr207,Bfr208],[3,2,1,2,1,1,2,1]⟩,⟨[Bfr3,Bfr51,Bfr23,Bfr235,Bfr236,Bfr237,Bfr99,Bfr238,Bfr239],[7,3,1,1,6,(-3),3,1,5]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr50,Bfr3,Bfr51,Bfr52,Bfr23,Bfr53,Bfr54,Bfr55,Bfr56,Bfr57],[5,7,3,3,1,1,6,(-3),5,1]⟩,⟨[Bfr3,Bfr23,Bfr53,Bfr74,Bfr55,Bfr75,Bfr76,Bfr57,Bfr77,Bfr78],[7,1,1,3,5,10,5,1,8,3]⟩,⟨[Bfr23,Bfr124,Bfr79,Bfr125,Bfr126,Bfr82,Bfr75,Bfr85,Bfr127,Bfr101],[3,1,3,1,4,2,4,2,1,4]⟩,⟨[Bfr50,Bfr3,Bfr51,Bfr23,Bfr53,Bfr55,Bfr201,Bfr202,Bfr203,Bfr204],[5,7,3,1,1,(-3),(-6),3,5,1]⟩,⟨[Bfr50,Bfr3,Bfr23,Bfr53,Bfr55,Bfr201,Bfr202,Bfr212,Bfr213,Bfr95],[2,11,3,3,(-2),(-4),1,1,6,7]⟩,⟨[Bfr50,Bfr3,Bfr23,Bfr53,Bfr55,Bfr201,Bfr212,Bfr163,Bfr214,Bfr204],[4,2,1,1,(-2),(-4),2,1,1,1]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12],[2,88737868,47286592,325587314,278298826,44995654,44994356,649,26614647,486199226,26614647,(-251960572),10053230592]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr13,Bfr6,Bfr7,Bfr14,Bfr15,Bfr11,Bfr16],[1,44368934,293357556,72802349,161647240,5026615296,508696404,13307648,243099613,44995654,(-125980286),337207741]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr5,Bfr13,Bfr6,Bfr8,Bfr17,Bfr9,Bfr11,Bfr18,Bfr19,Bfr20],[1,44368934,1058283077,161647240,5026615296,22497178,13307648,264991178,280049908,139010892,13307648,441091535,301941473]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr2,Bfr3,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr11,Bfr18,Bfr22],[3,133106802,472890280,367259444,55409741,161041627,323900093,15079845888,67491534,39922944,94949422,39922944,256408559]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr23,Bfr5,Bfr13,Bfr6,Bfr8,Bfr17,Bfr11,Bfr24,Bfr25,Bfr26],[1,44368934,820502820,86052781,247700021,5026615296,22497178,13307648,243099613,342322170,437098038,225202843,419199970]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr8,Bfr17,Bfr9,Bfr11,Bfr25,Bfr27,Bfr28],[1,44368934,240858295,161647240,5026615296,22497178,13307648,72802349,170297264,(-17373111),6653824,29151002,153602829]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr17,Bfr10,Bfr11,Bfr29,Bfr30],[2,88737868,573638796,238145848,85148632,10053230592,44994356,209484793,486199226,209484793,(-171654616),182869497,405893270]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr2,Bfr3,Bfr4,Bfr5,Bfr13,Bfr6,Bfr31,Bfr11,Bfr24,Bfr32],[5,221844670,1215498065,441160034,434227647,182933192,625303008,25133076480,112485890,189870319,585596635,189870319,256408559]⟩,⟨[Bfr0,Bfr1,Bfr33,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr8,Bfr9,Bfr10,Bfr35],[1,44368934,1298,23642647,162793657,139150062,22497178,10075727770,5026615296,13307648,243100911,13307648,62990792]⟩,⟨[Bfr0,Bfr1,Bfr21,Bfr3,Bfr23,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr15,Bfr36],[6,266213604,1458597678,217280666,301547658,597015616,674415482,60454366620,30159691776,79845888,379740638,351357981]⟩,⟨[Bfr150,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr8,Bfr14,Bfr9,Bfr10,Bfr11,Bfr12],[2,73822408,5092693,392055468,217382931,599,474,40748696,349,696026087,40748696,(-387385396),10081498340]⟩,⟨[Bfr150,Bfr1,Bfr2,Bfr3,Bfr4,Bfr13,Bfr6,Bfr7,Bfr14,Bfr15,Bfr11,Bfr16],[1,36911204,391308086,196026536,108691765,5040749170,696026087,20374585,348013218,599,(-193692698),388762638]⟩,⟨[Bfr150,Bfr1,Bfr3,Bfr5,Bfr13,Bfr34,Bfr8,Bfr17,Bfr9,Bfr11,Bfr18,Bfr19,Bfr20],[2,73822408,1747285016,217383530,10081497991,349,40749170,394016692,741867002,6631296,40749170,657241486,439857258]⟩,⟨[Bfr150,Bfr1,Bfr21,Bfr2,Bfr23,Bfr5,Bfr13,Bfr34,Bfr8,Bfr17,Bfr11,Bfr18,Bfr22],[6,221467224,1298406132,842569358,84625516,736776106,30244493973,1047,122247510,52894976,189144920,122247510,736778200]⟩,⟨[Bfr150,Bfr1,Bfr2,Bfr4,Bfr5,Bfr13,Bfr34,Bfr8,Bfr17,Bfr10,Bfr11,Bfr22,Bfr29],[4,147644816,1010182790,101433394,333333666,20162995982,698,277524777,666664936,277524777,(-108105856),725387936,196026437]⟩,⟨[Bfr150,Bfr1,Bfr21,Bfr2,Bfr3,Bfr23,Bfr5,Bfr13,Bfr34,Bfr11,Bfr22,Bfr32],[2,73822408,518348986,222475624,36700568,41791562,259175092,10081497991,349,130963590,177677450,40749170]⟩,⟨[Bfr150,Bfr1,Bfr33,Bfr2,Bfr3,Bfr4,Bfr6,Bfr34,Bfr7,Bfr8,Bfr9,Bfr10,Bfr35],[2,73822408,1198,5092094,392055468,217383530,20162995982,10081498340,349,40748821,696027634,40748821,193693297]⟩,⟨[Bfr150,Bfr1,Bfr21,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr156,Bfr36],[1,36911204,348013218,43294868,196027734,67942944,40748821,10081497991,5040749170,20374585,266516175,77160260]⟩,⟨[Bfr230,Bfr1,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr17,Bfr9,Bfr10,Bfr11,Bfr12],[2,39104730,199572992,298464106,6830848,1255574,2787637,19425861,11147952,223875180,19425861,(-131237546),10044426996]⟩,⟨[Bfr230,Bfr1,Bfr2,Bfr3,Bfr4,Bfr13,Bfr6,Bfr7,Bfr14,Bfr15,Bfr11,Bfr16],[1,19552365,131363451,91698776,152647477,5022213498,235650919,11106749,117511566,1256872,(-71192749),141609723]⟩,⟨[Bfr230,Bfr1,Bfr3,Bfr5,Bfr13,Bfr6,Bfr8,Bfr17,Bfr9,Bfr11,Bfr18,Bfr19,Bfr20],[1,19552365,1000710289,152647477,5022213498,627787,11106749,292931333,120256702,221738584,11106749,447696159,295676469]⟩,⟨[Bfr230,Bfr1,Bfr21,Bfr3,Bfr23,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr11,Bfr18,Bfr22],[3,58657095,223915085,92038828,136855021,464294478,130502974,15066640494,1883361,33320247,10336838,33320247,128619613]⟩,⟨[Bfr230,Bfr1,Bfr23,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr17,Bfr11,Bfr25,Bfr76,Bfr22],[4,78209460,503240306,1013740479,100089735,20088853992,2511148,44426996,172938484,(-89619014),22213498,221742691,297107780]⟩,⟨[Bfr230,Bfr1,Bfr3,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr17,Bfr11,Bfr25,Bfr231,Bfr29],[2,39104730,948901976,55163065,250131889,10044426996,1255574,525453804,235023132,355364536,262726902,992630025,503240306]⟩,⟨[Bfr230,Bfr1,Bfr21,Bfr3,Bfr23,Bfr4,Bfr5,Bfr13,Bfr6,Bfr11,Bfr231,Bfr32],[1,19552365,117511566,94212520,13851885,107115143,59384219,5022213498,627787,46318817,36542934,11106749]⟩,⟨[Bfr230,Bfr1,Bfr33,Bfr3,Bfr51,Bfr4,Bfr5,Bfr6,Bfr34,Bfr8,Bfr9,Bfr10,Bfr35],[2,39104730,2596,205148266,16723226,304039380,1255574,20090109566,10044426996,22213498,235025728,22213498,71194047]⟩,⟨[Bfr230,Bfr1,Bfr21,Bfr3,Bfr23,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr15,Bfr36],[2,39104730,235023132,90977216,27703770,238592242,94406482,20090109566,10044426996,22213498,48723912,46318817]⟩]
private theorem Bfrk9:FQ.allOk 12 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr37,Bfr1,Bfr2,Bfr38,Bfr4,Bfr5,Bfr39,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41,Bfr42],[1,44368934,86633439,13878069,76159270,85487970,22497427,10075727770,5026615296,13307648,50,80743831,71444997]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr6,Bfr7,Bfr40,Bfr43,Bfr44,Bfr45,Bfr46],[1,44368934,22497427,338353210,161647240,5026615296,22497178,13307648,50,161487662,413396877,117119327,166231801]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr41,Bfr48,Bfr20],[1,44368934,71609901,172121409,161647240,10489124647,5026615296,413396877,13307648,50,166231801,170975940,49112474]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr49,Bfr41,Bfr22],[1,44368934,100511508,76159270,85487970,10133294698,5026615296,57566928,13307648,50,13878069,80743831,36375496]⟩,⟨[Bfr37,Bfr21,Bfr3,Bfr58,Bfr4,Bfr6,Bfr34,Bfr7,Bfr59,Bfr40,Bfr60,Bfr61,Bfr62,Bfr63],[1,410726757,935434087,1145469,161647240,10075727770,5026615296,13307648,44368934,45896276,381823,337207741,388611153,85487970]⟩,⟨[Bfr37,Bfr1,Bfr33,Bfr2,Bfr4,Bfr5,Bfr6,Bfr8,Bfr60,Bfr64,Bfr65,Bfr66,Bfr42,Bfr12],[3,133106802,188916278,299823261,228477810,256463910,67491534,39922944,67436183,242231493,188972376,214718104,214334991,15079845888]⟩,⟨[Bfr37,Bfr1,Bfr3,Bfr58,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr67,Bfr68,Bfr64,Bfr69],[6,266213604,1339642922,195181039,120107168,820021484,60454366620,30159691776,79845888,660331502,134984562,511606091,(-330165601),442078226]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr58,Bfr4,Bfr6,Bfr34,Bfr7,Bfr40,Bfr64,Bfr42,Bfr70,Bfr71],[1,44368934,22497427,338353210,288095267,161647240,10075727770,5026615296,13307648,576190584,(-288095267),413396877,625303008,85487970]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr3,Bfr51,Bfr23,Bfr6,Bfr34,Bfr7,Bfr40,Bfr67,Bfr64,Bfr72,Bfr73],[2,88737868,143219802,870867274,348830064,351121002,20151455540,10053230592,26615296,674415582,337207741,(-337207741),166231801,435432689]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr64,Bfr66,Bfr42,Bfr86,Bfr87,Bfr72],[1,44368934,22497427,338353210,161647240,10075727770,5026615296,13307648,24556237,49112424,413396877,24556237,312651504,70837782]⟩,⟨[Bfr37,Bfr1,Bfr33,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr64,Bfr65,Bfr66,Bfr42,Bfr86,Bfr63],[1,44368934,602805581,338353210,161647240,10075727770,5026615296,13307648,337207741,625303008,674415432,413396877,337207741,85487970]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr3,Bfr23,Bfr5,Bfr13,Bfr6,Bfr40,Bfr64,Bfr91,Bfr92,Bfr72,Bfr93],[6,266213604,134984562,1519622338,30117460,1000000900,30159691776,134983068,705326356,(-352663028),352663028,79845888,175026467,624093226]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr64,Bfr66,Bfr42,Bfr72,Bfr94],[2,88737868,44994854,586717708,278300124,44994356,10053230592,44994356,26615296,26615296,53230492,646816330,130426975,512817118]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr64,Bfr66,Bfr42,Bfr91,Bfr96,Bfr92,Bfr63,Bfr97],[3,133106802,553196104,484941720,15079845888,67491534,386320215,772640280,1009258868,238982793,230931763,39922944,256463910,394371245]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr64,Bfr66,Bfr42,Bfr91,Bfr96,Bfr92,Bfr63,Bfr98],[3,133106802,553196104,484941720,15079845888,67491534,386320215,772640280,1009258868,238982793,625303008,39922944,256463910,394371245]⟩,⟨[Bfr37,Bfr1,Bfr33,Bfr2,Bfr4,Bfr13,Bfr6,Bfr64,Bfr66,Bfr42,Bfr96,Bfr92,Bfr107,Bfr108],[1,44368934,211741227,104114556,161647240,5026615296,22497178,117119327,234238604,296277550,117119327,13307648,170975940,68006853]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr3,Bfr23,Bfr5,Bfr13,Bfr6,Bfr8,Bfr40,Bfr64,Bfr109,Bfr72],[1,44368934,535314545,176100357,445817512,117258497,278905737,5026615296,22497178,13307648,486201872,(-243100911),256408559,193417767]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr64,Bfr66,Bfr42,Bfr91,Bfr92,Bfr63,Bfr97,Bfr96],[3,133106802,553196104,484941720,15079845888,67491534,386320215,772640280,1009258868,238982793,39922944,256463910,394371245,230931763]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr64,Bfr65,Bfr66,Bfr42,Bfr92,Bfr63,Bfr112,Bfr113],[1,44368934,338353210,161647240,5026615296,22497178,337207741,625303008,674415432,413396877,13307648,85487970,337207741,602805581]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr8,Bfr64,Bfr122,Bfr66,Bfr42,Bfr63,Bfr98,Bfr123],[15,665534010,1710251263,2424708600,75399229440,337457670,199614720,199614720,971700279,4286029806,6947680409,1282319550,746727254,634242609]⟩,⟨[Bfr37,Bfr1,Bfr4,Bfr13,Bfr6,Bfr60,Bfr64,Bfr66,Bfr42,Bfr91,Bfr92,Bfr128,Bfr129,Bfr107],[12,532427208,1939766880,60319383552,269966136,1353412840,2903986559,394321158,4960762524,247047014,159691776,909204947,1992648663,2051711280]⟩,⟨[Bfr37,Bfr1,Bfr4,Bfr13,Bfr6,Bfr31,Bfr49,Bfr64,Bfr122,Bfr66,Bfr42,Bfr63,Bfr32,Bfr129],[4,177475736,646588960,20106461184,89988712,219767021,215185145,(-219767021),313719597,815344146,1438402363,341951880,272997613,322264341]⟩,⟨[Bfr37,Bfr1,Bfr33,Bfr2,Bfr4,Bfr13,Bfr6,Bfr40,Bfr42,Bfr32,Bfr123,Bfr107,Bfr140],[1,44368934,94621900,338353210,161647240,5026615296,22497178,50,413396877,13307648,117119327,170975940,166231801]⟩,⟨[Bfr37,Bfr1,Bfr4,Bfr13,Bfr6,Bfr8,Bfr64,Bfr122,Bfr66,Bfr42,Bfr141,Bfr107,Bfr142,Bfr73],[19,843009746,3071297560,95505690624,427446382,252845312,252845312,1230918726,5429364578,7717481983,137058680,3248542860,3249034723,2445562379]⟩,⟨[Bfr37,Bfr1,Bfr33,Bfr2,Bfr4,Bfr13,Bfr6,Bfr8,Bfr64,Bfr122,Bfr66,Bfr42,Bfr63,Bfr143],[5,221844670,746727254,72265585,808236200,25133076480,112485890,66538240,66538240,323900093,1428676602,2066984385,427439850,211414203]⟩,⟨[Bfr37,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr6,Bfr7,Bfr40,Bfr64,Bfr44,Bfr144,Bfr72],[5,221844670,112487135,441160034,182933192,625303008,25133076480,112485890,66538240,379740888,(-189870319),(-434227647),(-189870319),197863158]⟩,⟨[Bfr37,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr7,Bfr49,Bfr64,Bfr65,Bfr66,Bfr44,Bfr144,Bfr63],[1,44368934,941158791,161647240,5026615296,22497178,13307648,602805581,337207741,625303008,674415432,(-189408704),337207741,85487970]⟩,⟨[Bfr37,Bfr33,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr31,Bfr60,Bfr64,Bfr61,Bfr145,Bfr146],[8,12393131,619010525,609274160,683903760,80605822160,40212922368,180518171,74056987,192372547,503060654,142889994,(-118320752),(-354951472)]⟩,⟨[Bfr37,Bfr33,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr31,Bfr60,Bfr64,Bfr61,Bfr147,Bfr148],[24,37179393,1857031575,1827822480,2051711280,241817466480,120638767104,541554513,222170961,577117641,1509181962,428669982,(-10784),354951472]⟩,⟨[Bfr37,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr59,Bfr60,Bfr67,Bfr64,Bfr61,Bfr149],[1,82779448,43225059,72305279,81633979,10075727770,5026615296,13307648,29578840,18643436,3853991,52076317,28667514,14790094]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr158,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr42,Bfr159],[1,36911204,348013168,43294868,266516175,67942944,40748821,10081497991,5040749170,20374585,3476224,337004616,77160260]⟩,⟨[Bfr157,Bfr1,Bfr3,Bfr23,Bfr5,Bfr6,Bfr34,Bfr160,Bfr7,Bfr40,Bfr26,Bfr95,Bfr161],[1,36911204,1055048056,280070224,388761989,10429511159,5040749170,348013168,20374585,3476224,777523329,1014298685,96846324]⟩]
private theorem Bfrk10:FQ.allOk 13 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr157,Bfr1,Bfr21,Bfr3,Bfr51,Bfr23,Bfr5,Bfr39,Bfr6,Bfr34,Bfr7,Bfr40,Bfr162],[1,36911204,193692648,365485037,85207573,86377576,195069341,154320520,10081497991,5040749170,20374585,3476224,196445385]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr42,Bfr163,Bfr164,Bfr165],[1,36911204,348013168,67942944,40748821,10081497991,5040749170,20374585,3476224,337004616,309811043,77160260,266516175]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr40,Bfr42,Bfr28,Bfr20,Bfr164],[2,73822408,777523978,782617370,217383530,20162995982,10081498340,40749170,6952448,999999800,777525276,81497642,195069341]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr3,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr22,Bfr116,Bfr169],[3,110733612,581077944,500002100,173925155,500000450,30244493973,15122247510,61123755,10428672,462961560,418921009,85207573]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41,Bfr42,Bfr116,Bfr170],[3,110733612,1044039504,19604635,345679930,30244493973,15122247510,61123755,10428672,462961560,117279980,110279969,223433467]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41,Bfr42,Bfr171,Bfr172],[1,36911204,388761989,196239344,108691765,10081497991,5040749170,20374585,3476224,195069341,499999900,193693297,40748821]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr3,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41,Bfr43,Bfr173],[2,73822408,472592869,219724636,87547579,304931109,20162995982,10081498340,40749170,6952448,85207573,222475624,223433467]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr7,Bfr40,Bfr44,Bfr45,Bfr46,Bfr174,Bfr116],[1,36911204,348013168,391308685,108691765,5040749170,20374585,3476224,499999900,154320520,195069341,349,196445385]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr7,Bfr40,Bfr44,Bfr45,Bfr174,Bfr175,Bfr171],[1,36911204,348013168,391308685,108691765,5040749170,20374585,3476224,499999900,154320520,349,195069341,193693297]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr51,Bfr23,Bfr5,Bfr13,Bfr7,Bfr40,Bfr43,Bfr44,Bfr174,Bfr22],[1,36911204,193692648,85207573,86377576,195069341,5040749170,20374585,3476224,196445385,(-365485037),349,154320520]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr48,Bfr20,Bfr164],[2,73822408,777523978,782617370,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,195069341]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr41,Bfr20,Bfr179],[2,73822408,777523978,5092094,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,193693297]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41,Bfr48,Bfr42],[1,36911204,348013168,155490523,67942944,40748821,10081497991,5040749170,20374585,3476224,154320520,112195655,337004616]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr7,Bfr40,Bfr48,Bfr44,Bfr46,Bfr174,Bfr164],[1,36911204,348013168,391308685,108691765,5040749170,20374585,3476224,266516175,499999900,40748821,349,77160260]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr181,Bfr172,Bfr164],[2,73822408,777523978,782617370,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,195069341]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr41,Bfr172,Bfr179],[2,73822408,777523978,5092094,217383530,21162995782,10081498340,999999800,40749170,6952448,777525276,81497642,193693297]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41,Bfr181,Bfr42],[1,36911204,348013168,155490523,67942944,40748821,10081497991,5040749170,20374585,3476224,154320520,112195655,337004616]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr7,Bfr40,Bfr173,Bfr182,Bfr44,Bfr46,Bfr174],[1,36911204,193692648,391308685,108691765,5040749170,20374585,3476224,154320520,196445385,499999900,195069341,349]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr41,Bfr183,Bfr184],[1,36911204,388761989,196239344,108691765,10581497891,5040749170,499999900,20374585,3476224,195069341,193693297,40748821]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr47,Bfr7,Bfr40,Bfr41,Bfr185],[2,73822408,583830681,198785391,23690233,193693297,20388222594,10081498340,225226612,40749170,6952448,196445385,112195655]⟩,⟨[Bfr157,Bfr21,Bfr3,Bfr58,Bfr4,Bfr6,Bfr34,Bfr7,Bfr59,Bfr40,Bfr60,Bfr61,Bfr62,Bfr63],[6,4690608232,6330303912,15276282,652150590,60488987946,30244495020,122247510,221467224,262692944,5092094,2332575828,2607621318,581079891]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr3,Bfr58,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr64,Bfr72,Bfr73],[6,221467224,2667424778,1000004200,667426872,347850310,1000000900,60488987946,30244495020,122247510,1355711088,(-667426872),418921009,579345770]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr23,Bfr5,Bfr6,Bfr34,Bfr8,Bfr64,Bfr42,Bfr66,Bfr72,Bfr143],[6,221467224,1351300808,789674382,84625516,736776106,60488987946,30244495020,122247510,122247510,52894976,223637676,155696215,736778200]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr8,Bfr64,Bfr122,Bfr42,Bfr65,Bfr66,Bfr63],[10,369112040,1269799872,229206320,1086917650,100814979910,50407491700,203745850,203745850,736776106,4999999000,736779596,3319833884,968466485]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr60,Bfr67,Bfr64,Bfr42,Bfr145,Bfr146],[12,3334484626,661679814,194445567,825572817,120977975892,60488990040,244495020,505086425,336586965,1178672310,1351359672,(-147650216),(-442934448)]⟩,⟨[Bfr157,Bfr21,Bfr23,Bfr5,Bfr186,Bfr7,Bfr60,Bfr67,Bfr64,Bfr42,Bfr147,Bfr148,Bfr187,Bfr12],[18,4340047823,787927164,742100412,2094,366742530,923049940,1001139261,1768008465,2027037414,(-661689310),221467224,992521815,90733485060]⟩,⟨[Bfr157,Bfr3,Bfr23,Bfr13,Bfr34,Bfr7,Bfr49,Bfr60,Bfr67,Bfr61,Bfr147,Bfr148,Bfr187,Bfr190],[6,2176397694,510009192,30244493973,1047,122247510,494732910,193693297,581079891,589336155,(-943275348),73822408,3222947702,1808038730]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr5,Bfr186,Bfr8,Bfr60,Bfr64,Bfr42,Bfr147,Bfr148,Bfr198,Bfr12],[18,5797147681,2155808955,213212097,1743239673,2094,366742530,467089343,1768008465,2027037414,1162153078,221467224,1743241767,90733485060]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr3,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr67,Bfr64,Bfr147,Bfr148,Bfr199],[6,1768259598,27788052,536527584,551800566,564312336,60488987946,30244495020,122247510,319819410,(-319819410),(-808140980),73822408,303051855]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr64,Bfr42,Bfr147,Bfr148,Bfr198,Bfr86,Bfr200],[6,2088079008,2347852110,652150590,60488987946,30244495020,122247510,2332575828,2999999400,4496649496,73822408,4420658730,2332575828,581079891]⟩,⟨[Bfr157,Bfr21,Bfr4,Bfr13,Bfr34,Bfr64,Bfr42,Bfr147,Bfr148,Bfr91,Bfr96,Bfr92,Bfr209,Bfr210],[6,1165665897,652150590,30244493973,1047,(-3510009),1826073345,(-175522178),73822408,1177436064,1173926055,122247510,1425438999,1162159782]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr34,Bfr8,Bfr64,Bfr42,Bfr147,Bfr148,Bfr96,Bfr211],[12,1612728111,1437207366,142141398,1162159782,60488987946,2094,244495020,711583665,884271027,1086163010,147644816,467088645,1629252615]⟩]
private theorem Bfrk11:FQ.allOk 13 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr157,Bfr21,Bfr4,Bfr13,Bfr34,Bfr42,Bfr147,Bfr148,Bfr198,Bfr92,Bfr163,Bfr219,Bfr210],[6,2088079008,652150590,30244493973,1047,2999999400,(-168502160),73822408,925923120,122247510,2347852110,1170416046,1162159782]⟩,⟨[Bfr157,Bfr21,Bfr3,Bfr51,Bfr23,Bfr5,Bfr13,Bfr34,Bfr8,Bfr64,Bfr147,Bfr148,Bfr213,Bfr211],[6,1039908378,1337177652,144502908,396017946,1048168536,30244493973,1047,122247510,122247510,75992860,73822408,934177290,1048170630]⟩,⟨[Bfr157,Bfr21,Bfr13,Bfr34,Bfr60,Bfr64,Bfr42,Bfr147,Bfr148,Bfr91,Bfr92,Bfr206,Bfr209,Bfr110],[6,4991744342,30244493973,1047,1000000900,1170416046,2999999400,(-1827673668),73822408,1829586654,122247510,1162159782,3903666234,652150590]⟩,⟨[Bfr157,Bfr21,Bfr4,Bfr13,Bfr34,Bfr60,Bfr64,Bfr42,Bfr147,Bfr148,Bfr92,Bfr206,Bfr209,Bfr225],[6,1942433252,1829586654,30244493973,1047,390138682,1170416046,2999999400,611775204,73822408,122247510,1162159782,244492926,1177436064]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr13,Bfr34,Bfr8,Bfr64,Bfr42,Bfr147,Bfr148,Bfr206,Bfr211,Bfr226],[6,1039908378,2347852110,652150590,30244493973,1047,122247510,122247510,2999999400,75992860,73822408,1162159782,1048170630,1048168536]⟩,⟨[Bfr157,Bfr21,Bfr4,Bfr5,Bfr13,Bfr34,Bfr8,Bfr64,Bfr122,Bfr42,Bfr147,Bfr148,Bfr206,Bfr227],[24,6255974772,533324715,2075277645,120977975892,4188,488990040,488990040,1048170630,3698887020,4496653960,295289632,498083838,3123456651]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr23,Bfr5,Bfr6,Bfr34,Bfr7,Bfr59,Bfr60,Bfr67,Bfr64,Bfr42,Bfr149],[12,3334484626,661679814,194445567,825572817,120977975892,60488990040,244495020,295284232,505086425,336586965,1178672310,1351359672,147650216]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr23,Bfr5,Bfr13,Bfr7,Bfr59,Bfr40,Bfr64,Bfr44,Bfr144,Bfr174,Bfr72],[2,696026336,115869154,77327052,294710582,10081498340,40749170,73822408,293987796,(-106606470),(-178842528),(-106606470),698,101017285]⟩,⟨[Bfr157,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr7,Bfr64,Bfr61,Bfr44,Bfr144,Bfr174,Bfr63,Bfr66],[6,221467224,2088079008,874299200,652150590,30244495020,122247510,859022918,1473552910,(-2894212240),859022918,2094,581079891,1697188492]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr7,Bfr64,Bfr61,Bfr44,Bfr144,Bfr174,Bfr145,Bfr146],[6,2088079008,680605903,71070699,581079891,30244495020,122247510,84249730,505086425,(-1344665864),84249730,2094,(-73825108),(-221467224)]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr7,Bfr64,Bfr44,Bfr144,Bfr174,Bfr147,Bfr148,Bfr211],[6,572819733,1185692328,71070699,581079891,30244495020,122247510,589336155,675679836,589336155,2094,1010170150,73822408,1515259275]⟩,⟨[Bfr157,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr7,Bfr59,Bfr64,Bfr61,Bfr44,Bfr144,Bfr174,Bfr149],[6,2088079008,680605903,71070699,581079891,30244495020,122247510,147642116,84249730,505086425,(-1344665864),84249730,2094,73825108]⟩,⟨[Bfr232,Bfr1,Bfr38,Bfr233,Bfr23,Bfr4,Bfr5,Bfr39,Bfr6,Bfr34,Bfr7,Bfr40,Bfr41],[4,78209460,50234515,787443,107366756,574632308,143324356,2512144,40180219132,20088853992,44426996,200,131741166]⟩,⟨[Bfr232,Bfr21,Bfr3,Bfr51,Bfr4,Bfr6,Bfr34,Bfr7,Bfr59,Bfr60,Bfr64,Bfr61,Bfr62,Bfr63],[2,251948428,629578892,17978800,305294954,20090109566,10044426996,22213498,39104730,19552415,58657245,224562201,270244771,72449621]⟩,⟨[Bfr232,Bfr1,Bfr33,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr8,Bfr60,Bfr64,Bfr65,Bfr66,Bfr12],[6,117314190,253471010,230052957,9449316,698535999,217348863,3766722,66640494,43657085,197611749,213582141,220594858,30133280988]⟩,⟨[Bfr232,Bfr1,Bfr3,Bfr51,Bfr5,Bfr6,Bfr34,Bfr7,Bfr40,Bfr49,Bfr67,Bfr68,Bfr64,Bfr69],[6,117314190,2281966794,260978850,396660094,60270328698,30133280988,66640494,519225068,255844168,259612384,859546712,(-259612384),438923615]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr6,Bfr34,Bfr186,Bfr7,Bfr40,Bfr64,Bfr70,Bfr71],[2,39104730,1256072,216128810,280739036,24555918,20655384686,10044426996,188425040,22213498,376850180,(-188425040),397976732,47893703]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr3,Bfr51,Bfr6,Bfr34,Bfr7,Bfr40,Bfr67,Bfr64,Bfr72,Bfr234,Bfr73],[2,39104730,69014150,363995504,40054308,20090109566,10044426996,22213498,305295054,152647477,(-152647477),80197856,22075508,220405555]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr64,Bfr66,Bfr86,Bfr87,Bfr42,Bfr72],[4,78209460,2512144,530481292,610589908,40180219132,20088853992,44426996,45682570,91364940,45682570,520756322,573297424,115478919]⟩,⟨[Bfr232,Bfr1,Bfr33,Bfr2,Bfr4,Bfr6,Bfr34,Bfr7,Bfr64,Bfr65,Bfr66,Bfr86,Bfr42,Bfr63],[2,39104730,519500250,265240646,305294954,20090109566,10044426996,22213498,283219446,520756322,566438792,283219446,286648712,72449621]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr2,Bfr4,Bfr13,Bfr6,Bfr7,Bfr64,Bfr66,Bfr86,Bfr87,Bfr44,Bfr72],[4,78209460,2512144,530481292,610589908,20088853992,2511148,44426996,45682570,91364940,45682570,520756322,573297424,115478919]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr7,Bfr49,Bfr64,Bfr65,Bfr66,Bfr86,Bfr44,Bfr63],[2,39104730,784740896,305294954,10044426996,1255574,22213498,519500250,283219446,520756322,566438792,283219446,(-232851538),72449621]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr3,Bfr4,Bfr5,Bfr13,Bfr6,Bfr40,Bfr92,Bfr72,Bfr93,Bfr240],[4,78209460,2512144,487665160,345349262,265240646,20088853992,2511148,200,44426996,5699881,229283046,173875506]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr2,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr64,Bfr66,Bfr72,Bfr94,Bfr42],[1,19552365,628036,131364749,152019690,627787,5022213498,627787,11106749,11106749,22213448,28712783,128619613,140813208]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr31,Bfr64,Bfr66,Bfr96,Bfr92,Bfr63,Bfr97,Bfr42],[18,351942570,1338116738,2747654586,90399842964,11300166,575562918,986706048,1973411196,524524538,775484400,652046589,1037744428,2055313870]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr31,Bfr49,Bfr64,Bfr66,Bfr96,Bfr92,Bfr63,Bfr98],[12,234628380,1234630137,1831769724,60266561976,7533444,383708612,1027656935,657804032,1315607464,1041512644,516989600,434697726,349277307]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr8,Bfr49,Bfr64,Bfr66,Bfr96,Bfr92,Bfr107,Bfr108],[3,58657095,395976861,457942431,15066640494,1883361,4995941,286020676,148948333,297896516,143952392,28324306,217348863,85420419]⟩,⟨[Bfr232,Bfr1,Bfr21,Bfr3,Bfr23,Bfr4,Bfr5,Bfr13,Bfr6,Bfr8,Bfr40,Bfr64,Bfr109,Bfr72],[2,39104730,515734524,490091262,262729498,309529652,258494800,10044426996,1255574,22213498,470051556,(-235025728),257239226,186045179]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr31,Bfr64,Bfr66,Bfr92,Bfr63,Bfr42,Bfr97,Bfr96],[18,351942570,1338116738,2747654586,90399842964,11300166,575562918,986706048,1973411196,775484400,652046589,2055313870,1037744428,524524538]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr64,Bfr65,Bfr66,Bfr92,Bfr63,Bfr42,Bfr112,Bfr113],[2,39104730,265240646,305294954,10044426996,1255574,283219446,520756322,566438792,22213498,72449621,286648712,283219446,519500250]⟩,⟨[Bfr232,Bfr1,Bfr2,Bfr4,Bfr13,Bfr6,Bfr31,Bfr64,Bfr122,Bfr66,Bfr63,Bfr42,Bfr98,Bfr32],[54,1055827710,1410568604,8242963758,271199528892,33900498,164419788,(-164419788),1562268966,5920233588,1956139767,8769723220,1030207996,764184234]⟩,⟨[Bfr232,Bfr1,Bfr4,Bfr13,Bfr6,Bfr60,Bfr64,Bfr66,Bfr91,Bfr92,Bfr42,Bfr128,Bfr129,Bfr107],[6,117314190,915884862,30133280988,3766722,265240646,574235095,87507306,62212360,66640494,859946136,159274483,420746913,434697726]⟩]
private theorem Bfrk12:FQ.allOk 13 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr232,Bfr1,Bfr4,Bfr13,Bfr6,Bfr31,Bfr49,Bfr60,Bfr64,Bfr66,Bfr63,Bfr42,Bfr32,Bfr129],[2,39104730,305294954,10044426996,1255574,11058390,29037190,98092612,283219446,174068344,72449621,257611522,33271888,67799350]⟩,⟨[Bfr232,Bfr1,Bfr33,Bfr2,Bfr4,Bfr13,Bfr6,Bfr40,Bfr42,Bfr32,Bfr123,Bfr107,Bfr140],[1,19552365,45690781,132620323,152647477,5022213498,627787,50,143324356,11106749,46318817,72449621,69160102]⟩,⟨[Bfr232,Bfr1,Bfr4,Bfr13,Bfr6,Bfr8,Bfr49,Bfr64,Bfr122,Bfr66,Bfr42,Bfr107,Bfr142,Bfr73],[7,136866555,1068532339,35155494486,4394509,77747243,18747004,77747243,189417853,913165548,984523488,507147347,540715794,355692450]⟩,⟨[Bfr232,Bfr1,Bfr33,Bfr2,Bfr4,Bfr13,Bfr6,Bfr8,Bfr64,Bfr122,Bfr66,Bfr63,Bfr42,Bfr143],[10,195523650,770459614,21173490,1526474770,50222134980,6277870,111067490,111067490,261005948,1266158272,362248105,1433243560,254728078]⟩,⟨[Bfr232,Bfr33,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr60,Bfr64,Bfr61,Bfr145,Bfr146],[6,35335316,163412463,330653928,698535999,217348863,60270328698,30133280988,66640494,39103532,117310596,80301153,(-39107426),(-117314190)]⟩,⟨[Bfr232,Bfr33,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr60,Bfr64,Bfr61,Bfr147,Bfr148],[6,35335316,163412463,330653928,698535999,217348863,60270328698,30133280988,66640494,39103532,117310596,80301153,(-2696),39104730]⟩,⟨[Bfr232,Bfr33,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr7,Bfr59,Bfr60,Bfr64,Bfr61,Bfr149],[6,35335316,163412463,330653928,698535999,217348863,60270328698,30133280988,66640494,78206764,39103532,117310596,80301153,39107426]⟩]
private theorem Bfrk13:FQ.allOk 13 Bfrc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE32spread0x66:EvenRules53 32 ⟨500000450,338353210,-413396877,170975940,117119327,-243099613,-166231801,13307648,44368934,220602186,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ay d0x0 d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases step53 k (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez erz d0x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 0 ζ h.q.hc h.q.hi h.q.hr h.bi h.so re un ut yn hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hg d0x0 d1x0 d1x2 d1x3
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 3 ζ h.q.hc h.q.hi h.bi h.so un ut uv yn hg ie hw d1x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d0x0 d1x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ay lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 w (38) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 6 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so un ut yn hg la hw high.eq d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi un ut yn hg high.eq d2x0 d6x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (12) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 un ut yn hg la high.eq d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 h.b0 h.so ie high.eq d1x0 d3x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 ie high.eq high.w5 d0x0 d1x0 d3x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ut yn high.eq d0x0 d1x0 d2x0 d3x0 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·rcases step53 k (19) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 un hg high.eq d3x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ay high.eq d1x0 d2x0 d5x0 d6x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d3x2 d4x0 d5x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d3x2 d4x0 d5x0 d6x1
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 ie high.eq d1x0 d3x1 d3x2 d5x0 d7x0
         ·rcases step53 w (43) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 hg high.eq d3x1 d6x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x2 d4x0 d7x0 d8x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 ie high.eq d1x0 d3x1 d3x2 d5x0 d7x0
         ·rcases step53 w (43) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 hg high.eq d3x1 d6x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x2 d4x0 d7x0 d8x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay hg high.eq d3x2 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x0 d3x1 d4x0 d5x0 d6x1 d6x2
        ·rcases step53 a (3) with d7x0|d7x0
         ·rcases step53 p (58) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d7x0 d9x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d7x0 d9x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 ay d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (11) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.he.2 hg lm d2x0 d6x1 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d5x0 d6x1 d9x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d5x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 20 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d4x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hi ay ie high.eq d1x0 d3x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d5x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 23 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d6x2 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d5x0 d11x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d5x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 20 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d4x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hi ay ie high.eq d1x0 d3x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d5x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 22 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 23 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d6x2 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 24 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d5x0 d11x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn hg high.eq d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d2x0 d2x1 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 27 ζ h.q.he.1 h.q.hi h.bi h.so un ut yn ya lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 28 ζ h.q.he.1 h.q.hi h.bi h.so un ut yn ya lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 29 ζ h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm la high.eq high.w2 d1x1
theorem planE32spread2x66:EvenRules53 32 ⟨500000450,391308685,-499999900,193693297,154320520,-348013218,-195069341,20374585,36911204,50,0,5000000000,3476224,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 10 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 11 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 12 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 16 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut yn hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 31 ζ h.q.hc h.q.hv.1 h.b0 h.so un ut ue yn hg d2x0 d3x0 d4x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·rcases step53 k (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so re un ut yn hg d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 1 ζ h.q.hc h.q.he.2 h.bi h.so un ut yn hg d1x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.hv.1 h.q.hv.2 hw d2x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 3 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hg d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.q.he.2 h.b0 h.so un ut yn hg hw d1x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pole.1 yn hg d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 4 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 5 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d5x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 20 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (12) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn hg high.eq d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut ay high.eq d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 r (64) with d3x0|d3x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 25 ζ h.q.he.2 h.b0 h.so av yn lm la high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 26 ζ h.q.hv.1 h.b0 h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (31) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.he.2 h.q.ha lm high.eq high.w2 d2x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.hi d0x0 d3x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x0 d4x1
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 27 ζ h.q.he.2 h.q.hi h.bi h.so av ay lm high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 28 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 29 ζ h.q.he.2 h.q.hi h.bi un ut yn high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d4x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (32) with d6x0|d6x0
        ·rcases step53 k (63) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d2x0 d4x1 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.hv.1 ie high.eq d2x0 d3x0 d4x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 30 ζ h.q.he.2 h.bi h.pay.pole.1 ut high.eq d0x0 d2x0 d2x1 d4x1 d4x2 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 31 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut ay high.eq d0x0 d2x0 d2x1 d4x2 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d4x1 d5x0
       ·rcases step53 k (64) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 4 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x1 d4x2 d6x0 d7x0
         ·rcases step53 w (129) with d8x0|d8x0
          ·rcases step53 k (63) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 5 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d2x0 d4x2 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 d3x0 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 0 ζ h.q.he.2 h.bi h.pay.pole.1 ut d0x0 d2x0 d2x1 d3x0 d5x0 d7x0 d8x0 d9x0
          ·rcases step53 r (65) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (32) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 1 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay high.eq d2x0 d2x1 d6x0 d10x0
        ·rcases splitGap53 h.q.hp (by decide) (32) with d7x0|d7x0
         ·rcases step53 b (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 2 ζ h.q.he.2 h.pay.pole.1 ut lm high.eq d0x0 d2x0 d2x1 d4x1 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 3 ζ h.q.he.2 h.bi h.pay.pole.1 ut lm high.eq d0x0 d2x0 d2x1 d5x0 d6x0 d7x0 d8x0
         ·rcases step53 w (130) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 4 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d2x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 5 ζ h.q.he.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d2x1 d6x0 d8x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 6 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 10 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 11 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
theorem planE32volume0x66:EvenRules53 32 ⟨285267800,132620323,-143324356,72449621,46318817,-117511566,-69160102,11106749,19552365,116883530,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 18 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ay ez erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 19 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 20 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay d0x0 d1x1 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases step53 w (1) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 22 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 23 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 25 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 12 ζ h.q.hc h.q.hr h.q.hs h.b0 h.bi h.so re un ut yn hg hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 13 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut yn cm lm high.eq high.w2 d0x0 d1x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ay lm high.eq d0x0 d1x0 d2x0
    ·rcases step53 k (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (38) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 15 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so un ut yn hg ie la hw high.eq d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut av yn hg high.eq d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 un ut yn hg la high.eq d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 h.b0 h.so ie high.eq d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ut yn high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 21 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d2x1 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·rcases step53 r (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x1 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 22 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un hg d3x0 d4x0 d5x0 d6x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ay high.eq d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d2x1 d6x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d1x0 d2x2 d3x0 d4x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d2x1 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya ie high.eq d1x0 d2x2 d3x0 d4x0 d5x1
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 ie high.eq d1x0 d2x1 d2x2 d4x0 d6x0
        ·rcases step53 w (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 hg high.eq d2x1 d5x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ie high.eq d1x0 d2x2 d3x0 d6x0 d7x0
       ·rcases step53 k (26) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 ie high.eq d1x0 d2x1 d2x2 d4x0 d6x0
        ·rcases step53 w (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 hg high.eq d2x1 d5x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ie high.eq d1x0 d2x2 d3x0 d6x0 d7x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d2x1 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 27 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay hg high.eq d2x2 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 28 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d1x0 d3x0 d4x0 d5x0 d6x1 d6x2
        ·rcases step53 a (3) with d7x0|d7x0
         ·rcases step53 p (58) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d5x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d3x0 d4x0 d5x0 d7x0 d9x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d5x0 d6x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d3x0 d4x0 d5x0 d7x0 d9x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 ay d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d4x0 d5x0 d6x1 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d4x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 31 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x1 d3x0 d5x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hi ay ie high.eq d1x0 d2x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 0 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq d1x0 d4x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d5x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 2 ζ h.q.hc h.bi h.pay.pole.1 un ay ie high.eq high.w5 d1x0 d5x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d4x0 d5x0 d11x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ay ie lm high.eq d0x0 d1x0 d4x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 31 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq d1x0 d2x1 d3x0 d5x0 d6x1 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hi ay ie high.eq d1x0 d2x2 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 0 ζ h.q.hc h.bi h.pay.pole.1 un ya ie lm high.eq d1x0 d4x0 d5x0 d7x0 d8x0
          ·rcases step53 k (26) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d8x0 d9x0
           ·rcases step53 w (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un hg d5x0 d7x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 2 ζ h.q.hc h.bi h.pay.pole.1 un ay ie high.eq high.w5 d1x0 d5x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d4x0 d5x0 d11x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d2x1 d5x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 4 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 5 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE32Cert2x66
