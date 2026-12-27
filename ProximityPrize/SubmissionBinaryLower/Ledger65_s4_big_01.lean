import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsLedger65_s4_big_01
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-93868) (.v 2))) (.mul 31649 (.v 3))) (.mul 45938 (.sub (.v 4) (.v 5)))) (.mul (-77576) (.v 6))) (.mul (-20232) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 994 (.v 11))) (.mul 90425 (.v 10))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 4 (.v 14))) (.mul 999 (.v 15))) (.mul 259 (.v 16))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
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
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr27:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr29:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
private noncomputable def fr30:FQ.R:=.le (.mul (-3) (.k 16)) (.v 16)

private noncomputable def fr32:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr33:FQ.R:=.le (.mul (-8) (.k 16)) (.v 15)
private noncomputable def fr34:FQ.R:=.le (.mul (-6) (.k 16)) (.v 16)

private noncomputable def fr36:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.mul (-12) (.k 16)) (.v 15)

private noncomputable def fr39:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def fr42:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr43:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr45:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr46:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr47:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def fr48:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr49:FQ.R:=.le (.neg (.k 16)) (.v 14)
private noncomputable def fr50:FQ.R:=.le (.mul (-2) (.k 16)) (.v 16)
private noncomputable def fr51:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr53:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr54:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def fr55:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr56:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-93868) (.v 2))) (.mul 31649 (.v 3))) (.mul 45938 (.sub (.v 4) (.v 5)))) (.mul (-77576) (.v 6))) (.mul (-20232) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 994 (.v 11))) (.mul 4 (.v 6))) (.mul 90425 (.v 10))) (.mul (-23071) (.v 17))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 4 (.v 14))) (.mul 999 (.v 15))) (.mul 259 (.v 16))) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr58:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 11)
private noncomputable def fr60:FQ.R:=.le (.k 16) (.v 17)
private noncomputable def fr61:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr62:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr63:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr64:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr65:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr68:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def fr69:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def fr70:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.k 16)) (.v 17)
private noncomputable def fr72:FQ.R:=.eq (.v 11) (.v 17)
private noncomputable def fr73:FQ.R:=.eq (.v 17) (.mul 3 (.k 16))
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 11))
private noncomputable def fr75:FQ.R:=.le (.mul 4 (.k 16)) (.v 17)
private noncomputable def fr76:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)

private noncomputable def fr78:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr80:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 15)
private noncomputable def fr81:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr83:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr85:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr86:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr87:FQ.R:=.le (.mul (-5) (.k 16)) (.v 15)
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr89:FQ.R:=.le (.v 18) (.k 16)
private noncomputable def fr90:FQ.R:=.le (.mul (-4) (.k 16)) (.v 16)
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def fr93:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def fr95:FQ.R:=.le (.mul 3 (.k 16)) (.v 14)
private noncomputable def fr96:FQ.R:=.le (.mul 6 (.k 16)) (.v 16)
private noncomputable def fr97:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def fr99:FQ.R:=.le (.v 18) (.mul 2 (.k 16))
private noncomputable def fr100:FQ.R:=.le (.mul 9 (.k 16)) (.v 15)
private noncomputable def fr101:FQ.R:=.le (.v 18) (.mul 3 (.k 16))
private noncomputable def fr102:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 13)

private noncomputable def fr105:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr106:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 16))) (.v 14)
private noncomputable def fr107:FQ.R:=.le (.sub (.v 19) (.k 16)) (.v 13)
private noncomputable def fr108:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr109:FQ.R:=.eq (.v 17) (.k 16)
private noncomputable def fr110:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr111:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 17)) (.k 16))
private noncomputable def fr112:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr113:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr114:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr115:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr116:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr117:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr118:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr119:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr120:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr121:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr122:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr123:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr124:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr125:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr127:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr128:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr129:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 16))) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr131:FQ.R:=.le (.mul 4 (.v 17)) (.v 13)
private noncomputable def fr132:FQ.R:=.le (.mul 4 (.v 17)) (.v 18)
private noncomputable def fr133:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr135:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr136:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr137:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr138:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr139:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr140:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr141:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def fr145:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr146:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr147:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 8)) (.v 4))
private noncomputable def fr148:FQ.R:=.le (.mul (-9) (.k 16)) (.v 15)




private noncomputable def fr153:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr154:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr155:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr156:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def fr157:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def fr159:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def fr160:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr161:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr164:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)
private noncomputable def fr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr166:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr167:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def fr169:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr171:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def fr172:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr174:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr175:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr176:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def fr177:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def fr178:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr179:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 16))
private noncomputable def fr180:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr181:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 0)
private noncomputable def fr182:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 5))
private noncomputable def fr183:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def fr184:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr186:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr187:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr188:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def fr189:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr190:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr191:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr192:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr193:FQ.R:=.eq (.v 7) (.k 16)
private noncomputable def fr194:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def fr195:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr196:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr197:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def fr198:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr199:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr200:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def fr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def fr202:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr203:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr204:FQ.R:=.le (.v 2) (.k 17)

private noncomputable def fr206:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr207:FQ.R:=.eq (.v 17) (.mul 2 (.k 16))
private noncomputable def fr208:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 16))
private noncomputable def fr209:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 16))
private noncomputable def fr210:FQ.R:=.le (.mul 11 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr211:FQ.R:=.le (.v 4) (.k 21)
private noncomputable def fr212:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr213:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def fr214:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr215:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr216:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def fr217:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def fr218:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr68,fr69],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr123,fr124,fr125],[1,1,1]⟩,⟨[fr123,fr212,fr213],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr178,fr179,fr180,fr181,fr182],[4,1,4,4,4]⟩]
private theorem frk5:FQ.allOk 4 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr3,fr4,fr113,fr114,fr115,fr116],[4,1,1,1,3,2]⟩,⟨[fr3,fr135,fr4,fr113,fr176,fr177],[7,3,1,1,1,2]⟩]
private theorem frk6:FQ.allOk 5 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr4,fr39,fr40,fr41,fr42],[4,4,4,1,4]⟩]
private theorem frk7:FQ.allOk 6 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr3,fr135,fr136,fr4,fr137,fr138,fr139,fr140,fr141],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr135,fr136,fr4,fr137,fr138,fr139,fr140,fr142],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr135,fr136,fr4,fr137,fr138,fr140,fr165,fr166],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr190,fr191,fr192,fr193,fr194,fr195,fr196,fr197],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr190,fr191,fr192,fr193,fr203,fr195,fr196,fr204],[14,4,12,8,3,6,6,12]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr153,fr3,fr135,fr154,fr4,fr155,fr156,fr157,fr158,fr159],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr153,fr3,fr154,fr4,fr156,fr167,fr157,fr168,fr115,fr169],[8,8,4,4,12,2,(-6),1,8,10]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[2,1988,96246,122612,11,11,8,413150,180866,8,51423,103729,(-63276),6258,8,1998,518]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr17,fr18],[2,1988,96246,122612,11,11,413150,180866,8,51423,103729,(-63276),6258,8,1998,8,518]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr26,fr6,fr27,fr7,fr8,fr9,fr11,fr28,fr29,fr30],[4,3976,12516,16,192492,39576,44,16,102780,620608,361732,16,207524,(-31649),3996,1036]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr26,fr27,fr7,fr8,fr9,fr11,fr28,fr29,fr17,fr18],[4,3976,12516,16,192492,39576,44,102780,620608,361732,16,207524,(-31649),3996,16,1036]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr26,fr6,fr27,fr7,fr8,fr9,fr11,fr32,fr33,fr34],[4,3976,12516,16,192492,39576,44,16,102780,620608,361732,16,207524,(-31649),3996,1036]⟩,⟨[fr0,fr1,fr24,fr25,fr2,fr3,fr26,fr6,fr27,fr7,fr8,fr9,fr11,fr36,fr37,fr34],[4,3976,12516,16,192492,39576,44,16,102780,620608,361732,16,207524,31649,3996,1036]⟩,⟨[fr0,fr1,fr24,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr44,fr45,fr46,fr47,fr48,fr49,fr50,fr51],[4,3976,12516,39468,291308,69164,69164,16,620608,361732,16,98816,16,3996,(-9055),16,1036,172020]⟩,⟨[fr0,fr1,fr24,fr25,fr43,fr2,fr4,fr5,fr7,fr8,fr9,fr45,fr52,fr53,fr47,fr17,fr18],[6,5964,18774,24,317296,178900,103762,103762,930912,542598,24,148160,257998,50925,5994,24,1554]⟩,⟨[fr0,fr1,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr9,fr45,fr52,fr47,fr54,fr55],[6,5964,18774,24,317296,178900,103762,103762,24,930912,542598,24,148160,257998,5994,49371,1554]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr56,fr24,fr25,fr43,fr2,fr57,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr59,fr60,fr61,fr55,fr62],[1,3129,4,77572,15209,30257,7208,7208,4,220188,90433,65036,4,994,43751,999,259,32914]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr59,fr60,fr64,fr61,fr55,fr65],[20,62580,80,1551440,446464,194128,515996,517872,517872,80,3103040,1808660,80,19880,590452,35571,19980,5180,515996]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr59,fr60,fr61,fr66,fr34,fr62],[12,37548,48,930864,61480,207524,207524,48,2158144,1085196,296320,48,11928,767068,11988,27149,3108,515996]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr59,fr60,fr64,fr61,fr34,fr65],[20,62580,80,1551440,446464,194128,515996,517872,517872,80,3103040,1808660,80,19880,590452,40751,19980,5180,515996]⟩,⟨[fr56,fr24,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr59,fr60,fr28,fr37,fr14,fr34,fr62],[12,37548,930864,61480,207524,207524,48,2158144,1085196,296320,48,11928,767068,8815,11988,48,3108,515996]⟩,⟨[fr56,fr24,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr59,fr60,fr28,fr37,fr14,fr34,fr65],[20,62580,1551440,446464,194128,515996,517872,517872,80,3103040,1808660,80,19880,590452,100691,19980,80,5180,515996]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr70,fr28,fr37,fr71,fr72,fr34],[12,37548,48,930864,577476,207524,207524,48,2158144,1085196,296320,48,515996,8815,11988,251072,(-11928),3108]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr70,fr28,fr37,fr73,fr74,fr34],[12,37548,48,930864,577476,207524,207524,48,2158144,1085196,296320,48,515996,8815,11988,(-247096),3976,3108]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr28,fr37,fr75,fr76,fr62,fr34],[12,37548,48,930864,61480,207524,207524,48,2158144,1085196,296320,48,8815,11988,755140,11928,515996,3108]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr28,fr37,fr75,fr76,fr65,fr34],[20,62580,80,1551440,446464,194128,515996,517872,517872,80,3103040,1808660,80,100691,19980,570572,19880,515996,5180]⟩,⟨[fr56,fr25,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr59,fr70,fr78,fr79,fr80,fr13,fr34],[12,48,679792,577476,207524,207524,48,2158144,1085196,296320,48,11928,264924,251072,27149,11988,37548,3108]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr6,fr7,fr8,fr58,fr9,fr59,fr70,fr78,fr81,fr80,fr36,fr34],[4,12516,16,295772,400016,16,996080,361732,375472,16,3976,88308,14516,207524,3996,43637,1036]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr6,fr7,fr8,fr58,fr9,fr59,fr70,fr78,fr81,fr83,fr29,fr34],[4,12516,16,295772,400016,16,996080,361732,375472,16,3976,88308,14516,207524,31649,3996,1036]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr6,fr7,fr8,fr58,fr9,fr59,fr70,fr78,fr81,fr85,fr37,fr34],[4,12516,16,295772,400016,16,996080,361732,375472,16,3976,88308,14516,207524,31649,3996,1036]⟩,⟨[fr56,fr1,fr2,fr26,fr6,fr27,fr7,fr8,fr9,fr93,fr109,fr94,fr95,fr100,fr96,fr110,fr112],[1,994,100004,15,4,77572,155152,90433,4,(-31649),23071,3129,4,999,259,93868,51881]⟩,⟨[fr56,fr1,fr43,fr2,fr6,fr7,fr8,fr9,fr93,fr109,fr94,fr95,fr100,fr96,fr110,fr117,fr118],[1,994,77572,100004,4,155152,90433,4,45938,23071,3129,4,999,259,93868,25706,77587]⟩,⟨[fr56,fr1,fr43,fr4,fr5,fr6,fr27,fr7,fr8,fr9,fr93,fr109,fr94,fr95,fr100,fr96,fr110,fr119],[3,2982,103717,51881,51881,12,128999,465456,271299,12,8815,69213,9387,12,2997,777,74080,144369]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr93,fr109,fr94,fr95,fr100,fr96,fr121,fr122,fr126],[3,2982,103717,144369,51881,51881,12,271299,12,8815,69213,9387,12,2997,777,74080,77142,128999]⟩,⟨[fr56,fr1,fr25,fr43,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr145,fr146,fr147,fr32,fr13,fr148,fr34],[20,19880,80,1104976,263660,1033868,1876,80,3103040,1808660,80,570572,69532,515996,(-515996),100691,62580,19980,5180]⟩,⟨[fr56,fr1,fr24,fr25,fr43,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr146,fr147,fr160,fr161,fr90,fr162],[6,5964,18774,24,303680,44332,296254,7516,24,930912,542598,24,150312,144369,(-144369),28469,5994,1554,17383]⟩,⟨[fr56,fr1,fr43,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr145,fr146,fr147,fr163,fr13,fr49,fr164,fr50],[20,19880,1104976,263660,1033868,1876,80,3103040,1808660,80,570572,69532,515996,(-515996),100691,62580,80,19980,5180]⟩,⟨[fr56,fr1,fr24,fr136,fr2,fr6,fr7,fr8,fr9,fr109,fr170,fr14,fr171,fr18,fr172,fr173,fr110],[4,3976,12516,60,400016,16,620608,361732,16,92284,(-31649),16,3996,1036,207524,310348,375472]⟩,⟨[fr56,fr1,fr24,fr2,fr6,fr120,fr9,fr145,fr147,fr109,fr170,fr14,fr171,fr18,fr173,fr121,fr174,fr122],[4,3976,12516,607600,16,361732,16,207584,207524,507332,(-31649),16,3996,1036,517872,167888,207524,102856]⟩,⟨[fr56,fr1,fr24,fr43,fr135,fr6,fr7,fr8,fr9,fr109,fr170,fr14,fr171,fr18,fr175,fr172,fr119],[4,3976,12516,310288,375472,16,620608,361732,16,92284,(-31649),16,3996,1036,310348,207524,775488]⟩,⟨[fr56,fr1,fr24,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr44,fr147,fr109,fr170,fr14,fr171,fr18,fr183,fr173],[4,3976,12516,187660,118412,93868,93868,16,620608,361732,16,16,92316,15285,16,3996,1036,74096,122628]⟩,⟨[fr56,fr1,fr25,fr43,fr2,fr63,fr6,fr102,fr9,fr184,fr147,fr109,fr185,fr13,fr29,fr30,fr110,fr186],[12,11928,48,671928,423240,51380,48,102856,48,258936,622572,486252,(-94947),37548,11988,3108,1023560,1085196]⟩,⟨[fr56,fr1,fr25,fr63,fr6,fr120,fr8,fr9,fr184,fr147,fr109,fr185,fr13,fr29,fr30,fr110,fr187,fr188],[2,1988,8,58884,8,155152,25714,8,22432,74768,105950,(-25165),6258,1998,518,121380,66356,37362]⟩,⟨[fr56,fr1,fr25,fr43,fr2,fr63,fr6,fr120,fr8,fr9,fr60,fr147,fr185,fr13,fr29,fr30,fr110,fr189],[4,3976,16,310288,400016,51412,16,310304,51428,16,10540,(-51412),33085,12516,3996,1036,375472,258936]⟩,⟨[fr56,fr1,fr25,fr43,fr135,fr6,fr120,fr8,fr44,fr184,fr147,fr109,fr185,fr13,fr29,fr30,fr110,fr198],[4,3976,16,69692,13204,16,310304,51428,16,137740,310380,162084,(-31649),12516,3996,1036,362268,102856]⟩,⟨[fr56,fr1,fr25,fr43,fr2,fr6,fr120,fr9,fr147,fr199,fr109,fr185,fr13,fr29,fr30,fr121,fr174,fr122],[4,3976,16,310288,227392,16,361732,16,34900,172624,162084,(-31649),12516,3996,1036,(-315024),34900,102856]⟩,⟨[fr56,fr1,fr24,fr25,fr43,fr2,fr63,fr6,fr102,fr9,fr184,fr147,fr109,fr85,fr33,fr34,fr110,fr186],[12,11928,37548,48,671928,423240,51380,48,102856,48,258936,622572,486252,94947,11988,3108,1023560,1085196]⟩,⟨[fr56,fr1,fr24,fr25,fr63,fr6,fr120,fr8,fr9,fr184,fr147,fr109,fr85,fr33,fr34,fr110,fr187,fr200],[2,1988,6258,8,58884,8,155152,25714,8,22432,74768,105950,25165,1998,518,121380,66356,37362]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr56,fr1,fr24,fr25,fr43,fr2,fr63,fr6,fr120,fr8,fr9,fr60,fr147,fr201,fr33,fr34,fr110,fr202],[4,3976,12516,16,310288,400016,51412,16,310304,51428,16,10540,(-51412),33085,3996,1036,375472,258936]⟩,⟨[fr56,fr1,fr24,fr25,fr43,fr135,fr6,fr120,fr8,fr44,fr184,fr147,fr109,fr85,fr33,fr34,fr110,fr198],[4,3976,12516,16,69692,13204,16,310304,51428,16,137740,310380,162084,31649,3996,1036,362268,102856]⟩,⟨[fr56,fr1,fr24,fr25,fr43,fr2,fr6,fr120,fr9,fr147,fr199,fr109,fr85,fr33,fr34,fr121,fr174,fr122],[4,3976,12516,16,310288,227392,16,361732,16,34900,172624,162084,31649,3996,1036,(-315024),34900,102856]⟩,⟨[fr56,fr1,fr24,fr25,fr43,fr2,fr6,fr7,fr8,fr102,fr9,fr184,fr147,fr199,fr109,fr37,fr206,fr34],[28,27832,87612,112,1891892,1311620,112,4451728,2532124,35824,112,280124,804548,648120,1134588,27972,221543,7252]⟩,⟨[fr56,fr24,fr25,fr43,fr3,fr135,fr4,fr5,fr6,fr7,fr8,fr9,fr146,fr147,fr207,fr72,fr164,fr50,fr208],[20,62580,80,1035444,263660,69532,1033868,1876,80,3103040,1808660,80,515996,(-515996),(-590452),(-19880),19980,5180,100691]⟩,⟨[fr56,fr25,fr43,fr3,fr135,fr4,fr5,fr6,fr7,fr8,fr9,fr146,fr147,fr207,fr72,fr164,fr50,fr209,fr13],[20,80,1035444,263660,69532,1033868,1876,80,3103040,1808660,80,515996,(-515996),(-590452),(-19880),19980,5180,100691,62580]⟩,⟨[fr56,fr24,fr25,fr43,fr3,fr63,fr6,fr7,fr8,fr9,fr184,fr199,fr207,fr72,fr164,fr50,fr210,fr211],[4,12516,16,246124,454624,192492,16,620608,361732,16,64164,207524,(-168348),(-3976),3996,1036,31649,489684]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr6,fr7,fr8,fr44,fr147,fr214,fr207,fr72,fr164,fr50,fr110,fr210,fr215],[20,62580,80,414636,962540,80,3103040,1808660,80,80,207508,1271732,(-19880),19980,5180,1877360,158245,721788]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr147,fr207,fr72,fr164,fr50,fr121,fr174,fr122,fr208],[20,62580,80,1551440,446464,517872,517872,80,1808660,80,(-515996),(-590452),(-19880),19980,5180,(-194128),(-515996),514280,100691]⟩,⟨[fr56,fr25,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr147,fr207,fr72,fr164,fr50,fr121,fr174,fr122,fr209,fr13],[20,80,1551440,446464,517872,517872,80,1808660,80,(-515996),(-590452),(-19880),19980,5180,(-194128),(-515996),514280,100691,62580]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr6,fr120,fr9,fr147,fr199,fr207,fr72,fr164,fr50,fr121,fr174,fr122,fr210],[4,12516,16,310288,227392,16,361732,16,34900,172624,158108,(-3976),3996,1036,(-315024),34900,102856,31649]⟩,⟨[fr56,fr24,fr25,fr43,fr3,fr135,fr4,fr5,fr6,fr7,fr8,fr9,fr146,fr147,fr73,fr74,fr164,fr50,fr216],[60,187740,240,3106332,790980,208596,3101604,5628,240,9309120,5425980,240,1547988,(-1547988),(-1751476),19880,59940,15540,302073]⟩,⟨[fr56,fr43,fr3,fr63,fr4,fr6,fr7,fr8,fr9,fr184,fr146,fr147,fr73,fr74,fr164,fr50,fr217,fr13,fr49],[36,1874704,6672,39468,1692960,144,5585472,3255588,144,71408,846480,(-671724),(-822380),11928,35964,9324,138399,112644,144]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr63,fr6,fr7,fr8,fr9,fr184,fr147,fr73,fr74,fr164,fr50,fr110,fr218],[12,37548,48,671928,423240,154236,48,1861824,1085196,48,258936,622572,478300,3976,11988,3108,1126416,94947]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr147,fr73,fr74,fr164,fr50,fr121,fr174,fr122,fr216],[60,187740,240,4654320,1339392,1553616,1553616,240,5425980,240,(-1547988),(-1751476),19880,59940,15540,(-582384),(-1547988),1542840,302073]⟩,⟨[fr56,fr43,fr2,fr6,fr120,fr9,fr147,fr199,fr73,fr74,fr164,fr50,fr121,fr174,fr122,fr217,fr13,fr49],[12,930864,682176,48,1085196,48,104700,517872,478300,3976,11988,3108,(-945072),104700,308568,(-94947),37548,48]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr6,fr120,fr9,fr147,fr199,fr73,fr74,fr164,fr50,fr121,fr174,fr122,fr218],[12,37548,48,930864,682176,48,1085196,48,104700,517872,478300,3976,11988,3108,(-945072),104700,308568,94947]⟩,⟨[fr56,fr24,fr25,fr43,fr2,fr4,fr6,fr7,fr8,fr102,fr9,fr184,fr146,fr147,fr199,fr75,fr76,fr164,fr50],[42,131418,168,2394752,638172,1329258,168,6677592,3798186,53736,168,198643,664629,(-122436),307551,70462,41748,41958,10878]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr56,fr1,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr86,fr13,fr49,fr87,fr88,fr89,fr90],[20,19880,1551440,446464,194128,515996,316490,316490,80,3103040,1808660,80,570572,201382,62580,80,19980,128999,128999,5180]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr60,fr86,fr13,fr49,fr89,fr87,fr97,fr90],[6,5964,465432,30740,94947,94947,24,1079072,542598,148160,24,377570,8815,18774,24,128999,5994,128999,1554]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr60,fr86,fr13,fr49,fr87,fr97,fr89,fr90],[6,5964,465432,30740,94947,94947,24,1079072,542598,148160,24,377570,8815,18774,24,5994,128999,128999,1554]⟩,⟨[fr56,fr1,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr86,fr91,fr14,fr98,fr88,fr99,fr18],[20,19880,1551440,446464,194128,515996,316490,316490,80,3103040,1808660,80,570572,201382,62580,80,19980,128999,128999,5180]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr60,fr86,fr99,fr91,fr14,fr98,fr97,fr18],[6,5964,465432,30740,94947,94947,24,1079072,542598,148160,24,377570,8815,128999,18774,24,5994,128999,1554]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr60,fr86,fr91,fr14,fr98,fr97,fr99,fr18],[6,5964,465432,30740,94947,94947,24,1079072,542598,148160,24,377570,8815,18774,24,5994,128999,128999,1554]⟩,⟨[fr56,fr1,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr86,fr91,fr92,fr100,fr88,fr101,fr18],[20,19880,1551440,446464,194128,515996,316490,316490,80,3103040,1808660,80,570572,201382,62580,80,19980,128999,128999,5180]⟩,⟨[fr56,fr1,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr60,fr86,fr101,fr91,fr92,fr100,fr88,fr18],[20,19880,1551440,446464,194128,515996,316490,316490,80,3103040,1808660,80,570572,201382,128999,62580,80,19980,128999,5180]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr58,fr9,fr60,fr86,fr91,fr92,fr100,fr97,fr101,fr18],[6,5964,465432,30740,94947,94947,24,1079072,542598,148160,24,377570,8815,18774,24,5994,128999,128999,1554]⟩]
private theorem frk13:FQ.allOk 19 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr56,fr1,fr43,fr2,fr63,fr4,fr5,fr6,fr27,fr7,fr8,fr102,fr9,fr60,fr93,fr103,fr106,fr100,fr88,fr96],[1,994,55459,35591,4548,21471,21471,4,22113,179104,90433,7984,4,1993,11293,3129,4,999,3133,259]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr9,fr93,fr109,fr94,fr95,fr100,fr97,fr96,fr110,fr111],[6,5964,465432,30740,103762,103762,24,930912,542598,24,17630,138426,18774,24,5994,128999,1554,148160,128999]⟩,⟨[fr56,fr1,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr93,fr109,fr94,fr95,fr100,fr97,fr96,fr121,fr122,fr111],[6,5964,465432,30740,103762,103762,24,542598,24,17630,138426,18774,24,5994,128999,1554,148160,154284,128999]⟩]
private theorem frk14:FQ.allOk 19 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr56,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr7,fr8,fr9,fr59,fr93,fr13,fr49,fr103,fr71,fr127,fr128,fr88,fr108],[20,1551440,446464,194128,515996,517872,517872,80,3103040,1808660,80,19880,402764,3881,80,58699,590452,5180,19980,69059,59940]⟩,⟨[fr56,fr43,fr2,fr63,fr4,fr5,fr6,fr27,fr7,fr8,fr102,fr9,fr59,fr93,fr103,fr106,fr71,fr127,fr128,fr88,fr105],[3,194719,82575,28148,66485,66485,12,37997,512448,271299,15664,12,2982,38023,9387,12,57357,777,2997,10953,8991]⟩,⟨[fr56,fr43,fr2,fr3,fr63,fr4,fr5,fr6,fr27,fr7,fr8,fr9,fr59,fr93,fr107,fr129,fr71,fr127,fr128,fr97,fr108],[1,76475,22567,8000,24520,25467,25467,4,1097,155152,90433,4,994,19285,3129,4,29035,259,999,518,6130]⟩,⟨[fr56,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr9,fr86,fr103,fr106,fr71,fr127,fr128,fr97,fr105,fr72,fr110,fr111],[6,465432,30740,94947,94947,24,930912,542598,24,8815,18774,24,27090,1554,5994,111017,17982,(-5964),148160,89111]⟩,⟨[fr56,fr43,fr2,fr4,fr5,fr6,fr7,fr8,fr130,fr9,fr93,fr106,fr71,fr127,fr128,fr105,fr72,fr110,fr131,fr132],[3,121699,15370,51881,51881,12,576473,271299,111017,12,8815,12,13545,777,2997,8991,(-2982),74080,9387,1566]⟩,⟨[fr56,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr93,fr103,fr106,fr71,fr127,fr128,fr97,fr105,fr72,fr121,fr122,fr111],[6,465432,30740,103762,103762,24,542598,24,17630,18774,24,27090,1554,5994,111017,17982,(-5964),148160,154284,89111]⟩,⟨[fr56,fr43,fr2,fr4,fr5,fr6,fr120,fr9,fr93,fr106,fr71,fr127,fr128,fr105,fr72,fr121,fr122,fr133,fr131,fr132],[3,232716,126387,51881,51881,12,271299,12,8815,12,13545,777,2997,8991,(-2982),74080,77142,111017,9387,1566]⟩,⟨[fr56,fr43,fr2,fr4,fr5,fr6,fr27,fr7,fr8,fr9,fr86,fr134,fr103,fr106,fr127,fr128,fr97,fr105,fr73,fr74],[6,361290,208962,94947,94947,24,104142,930912,542598,24,8815,74080,18774,24,1554,5994,21906,17982,(-25102),1988]⟩,⟨[fr56,fr43,fr2,fr4,fr5,fr6,fr27,fr7,fr8,fr9,fr86,fr134,fr103,fr106,fr127,fr128,fr97,fr105,fr75,fr76],[6,361290,208962,94947,94947,24,104142,930912,542598,24,8815,74080,18774,24,1554,5994,21906,17982,21126,5964]⟩]
private theorem frk15:FQ.allOk 20 frc15=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_big_01:MixRules62 .psi 16 ⟨100004,100004,-93868,31649,45938,-77576,-20232,4,994,4,0,90425,-23071,4,3129,4,999⟩ 259:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so un ut yn ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz re un ut yn erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr re un ut yn erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz re un ut yn erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.cz re un ut yn erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk7 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ay ez az z0x1 d0x0 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so un ut yn ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut yn ez kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.cz un ut uv yn cm hg z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn cm hg z0x1 d0x0 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg z0x0 z0x1 d0x0 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 10 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn cm gr her z0x0 z0x2 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz un ut uv yn cm gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz un ut uv yn cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz un ut uv yn cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs hL hX wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg hs wax0 wax1 wax2 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz re un ut av yn hg hk lmu2 xmu2 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz re un ut av yn hg hk lmu2 xmu2 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz re un ut av yn hg hk lmu xmu wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut yn hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut yn hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 14 ζ h.q.hc h.q.hi h.q.hr h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·rcases step53 k (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 0 h.q.hv.1 h.b0 h.so d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.cz un ut yn hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 16 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz re un ut yn hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hk hL hX lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 1 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz re un ut av yn cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz re un ut yn cm hk lmu xmu g0x0 y2 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut yn hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 4 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ue yn hk xmu2 g0x0 y2 y d1x0 d2x1 d3x0 d4x0 d4x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1 d3x0 d3x5 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hk xmu2 g0x0 y2 y d1x0 d2x1 d3x0 d3x5 vr d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re un ut yn hs rv lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk15 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re un ut yn hs rv lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1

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
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn hg ie la high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn hg la high.eq wax0 wax1 d0x1 d1x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn hg ie la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 w (21) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz un ut yn g0x0 wax0 wax1 wax2 d0x2 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 22 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d0x2 d4x0 d5x0 d5x1 d5x5
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz un ut yn g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
     ·rcases step53 k (9) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk6 1 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk5 0 h.q.he.2 wax0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d4x0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz av yn lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 26 ζ h.q.hc h.q.hX h.q.ha h.cz h.pay.pole.1 ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x2 d1x0 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x2 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz av yn lm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.cz h.pay.pole.1 ut yn lm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x2 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq eq7 y7 d0x1 d1x0 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq eq7 y7 d0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.cz h.pay.pole.1 ut ay lm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x5
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz un ut av yn lm high.eq high.w2 g0x0 wax1 ge8 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut yn la high.eq g0x0 g0x1 y y2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut yn la high.eq g0x0 g0x1 y y2 d1x0 d1x1
    ·rcases step53 r (21) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz un ut yn lm high.w2 g0x0 g0x1 y y2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz un ut ay high.eq high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d3x0
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz un ut yn la high.eq g0x0 g0x1 y y2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 12 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz un ut yn lm la high.eq g0x0 g0x1 y y2 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.cz un ut yn lm high.eq g0x0 g0x1 y y2 d0x0 d1x0
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 15 ζ h.q.he.2 h.q.hi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d1x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz un ut av yn lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_big_01

section ProofsLedger65_s4_range_01
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-205561) (.v 2))) (.mul 58072 (.v 3))) (.mul 72161 (.sub (.v 4) (.v 5)))) (.mul (-130223) (.v 6))) (.mul (-41928) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11357 (.v 11))) (.mul 145336 (.v 10))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 597 (.v 14))) (.mul 2999 (.v 15))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr4:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr8:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr15:FQ.R:=.le (.k 16) (.v 12)
private noncomputable def Bfr16:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)





private noncomputable def Bfr22:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def Bfr23:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def Bfr25:FQ.R:=.le (.mul (-4) (.k 16)) (.v 14)
private noncomputable def Bfr26:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)

private noncomputable def Bfr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def Bfr30:FQ.R:=.le (.mul (-8) (.k 16)) (.v 14)
private noncomputable def Bfr31:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)

private noncomputable def Bfr33:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr34:FQ.R:=.le (.mul (-12) (.k 16)) (.v 14)

private noncomputable def Bfr36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr37:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr38:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr39:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def Bfr40:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr41:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr42:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr43:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr44:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def Bfr45:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def Bfr46:FQ.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def Bfr47:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr49:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr50:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 16))
private noncomputable def Bfr51:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def Bfr52:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def Bfr53:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr54:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-205561) (.v 2))) (.mul 58072 (.v 3))) (.mul 72161 (.sub (.v 4) (.v 5)))) (.mul (-130223) (.v 6))) (.mul (-41928) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11357 (.v 11))) (.mul 160456 (.v 6))) (.mul 145336 (.v 10))) (.mul (-35877) (.v 16))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 597 (.v 14))) (.mul 2999 (.v 15))) (.k 0)
private noncomputable def Bfr55:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr56:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 11)
private noncomputable def Bfr57:FQ.R:=.le (.k 16) (.v 16)
private noncomputable def Bfr58:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr59:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def Bfr60:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def Bfr61:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr62:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr63:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 8)) (.add (.v 7) (.v 4))

private noncomputable def Bfr65:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr66:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def Bfr67:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def Bfr68:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr69:FQ.R:=.le (.mul 2 (.k 16)) (.v 16)
private noncomputable def Bfr70:FQ.R:=.eq (.v 11) (.v 16)
private noncomputable def Bfr71:FQ.R:=.eq (.v 16) (.mul 3 (.k 16))
private noncomputable def Bfr72:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 11))
private noncomputable def Bfr73:FQ.R:=.le (.mul 4 (.k 16)) (.v 16)
private noncomputable def Bfr74:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)

private noncomputable def Bfr76:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 14)
private noncomputable def Bfr77:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr78:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr79:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr80:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def Bfr81:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def Bfr83:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def Bfr85:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr86:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr87:FQ.R:=.le (.mul (-5) (.k 16)) (.v 14)
private noncomputable def Bfr88:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr89:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def Bfr90:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
private noncomputable def Bfr91:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def Bfr92:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def Bfr93:FQ.R:=.le (.mul 6 (.k 16)) (.v 15)
private noncomputable def Bfr94:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr95:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def Bfr96:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def Bfr97:FQ.R:=.le (.mul 9 (.k 16)) (.v 14)
private noncomputable def Bfr98:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def Bfr99:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 13)

private noncomputable def Bfr101:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def Bfr102:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr103:FQ.R:=.eq (.v 16) (.k 16)
private noncomputable def Bfr104:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 13)
private noncomputable def Bfr105:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def Bfr106:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def Bfr107:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def Bfr108:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr109:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr111:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def Bfr112:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr113:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def Bfr115:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def Bfr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 16))
private noncomputable def Bfr119:FQ.R:=.le (.v 4) (.k 15)
private noncomputable def Bfr120:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr121:FQ.R:=.le (.mul (-9) (.k 16)) (.v 14)
private noncomputable def Bfr122:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 4)
private noncomputable def Bfr123:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))



private noncomputable def Bfr127:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr128:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr129:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr130:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def Bfr131:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr132:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def Bfr133:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def Bfr134:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr135:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 8)) (.v 4))
private noncomputable def Bfr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def Bfr137:FQ.R:=.le (.mul (-6) (.k 16)) (.v 14)
private noncomputable def Bfr138:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr139:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def Bfr140:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr141:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def Bfr142:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def Bfr143:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 0)
private noncomputable def Bfr144:FQ.R:=.le (.v 1) (.k 14)
private noncomputable def Bfr145:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def Bfr146:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr147:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def Bfr148:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def Bfr149:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr150:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr151:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def Bfr152:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 16))
private noncomputable def Bfr154:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr155:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr156:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 7))
private noncomputable def Bfr157:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr158:FQ.R:=.le (.add (.v 2) (.k 1)) (.v 4)
private noncomputable def Bfr159:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr160:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def Bfr161:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr162:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr163:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 16))
private noncomputable def Bfr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def Bfr166:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr167:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr168:FQ.R:=.le (.v 4) (.k 12)
private noncomputable def Bfr169:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def Bfr171:FQ.R:=.le (.mul (-3) (.k 16)) (.v 14)
private noncomputable def Bfr172:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def Bfr173:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 6))
private noncomputable def Bfr174:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr175:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr176:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr177:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr178:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def Bfr179:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def Bfr180:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def Bfr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def Bfr182:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr183:FQ.R:=.le (.mul 0 (.k 16)) (.v 14)
private noncomputable def Bfr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def Bfr185:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def Bfr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def Bfr187:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def Bfr188:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr189:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def Bfr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 16))
private noncomputable def Bfr191:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 5))
private noncomputable def Bfr192:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr193:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def Bfr194:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def Bfr195:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr196:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def Bfr198:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr199:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr200:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def Bfr201:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr202:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def Bfr203:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def Bfr204:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr206:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr207:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr208:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr209:FQ.R:=.eq (.v 7) (.k 16)
private noncomputable def Bfr210:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def Bfr211:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr212:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr213:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def Bfr214:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr215:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def Bfr216:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr217:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr218:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr219:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr220:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr221:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def Bfr222:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr223:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr224:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr225:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr226:FQ.R:=.le (.v 9) (.k 71)
private noncomputable def Bfr227:FQ.R:=.le (.v 5) (.k 22)
private noncomputable def Bfr228:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def Bfr229:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def Bfr230:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr231:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr232:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def Bfr233:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr234:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 5))
private noncomputable def Bfr235:FQ.R:=.le (.v 0) (.k 12)
private noncomputable def Bfr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr237:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr238:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr239:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr240:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def Bfr241:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr242:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr243:FQ.R:=.le (.v 2) (.k 11)
private noncomputable def Bfr244:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr245:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr246:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 0)
private noncomputable def Bfr247:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def Bfr248:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr249:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr250:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr251:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def Bfr252:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def Bfr253:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def Bfr254:FQ.R:=.le (.v 9) (.k 231)

private noncomputable def Bfr256:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr257:FQ.R:=.eq (.v 16) (.mul 2 (.k 16))
private noncomputable def Bfr258:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def Bfr259:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def Bfr260:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr66,Bfr67],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr235,Bfr236,Bfr237],[1,1,1]⟩,⟨[Bfr245,Bfr246,Bfr247],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr140,Bfr141,Bfr142,Bfr123,Bfr143,Bfr144],[4,8,(-4),1,4,8]⟩]
private theorem Bfrk5:FQ.allOk 5 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr36,Bfr37,Bfr38,Bfr39,Bfr40],[4,4,4,1,4]⟩,⟨[Bfr36,Bfr37,Bfr38,Bfr50,Bfr51],[4,4,4,1,4]⟩,⟨[Bfr150,Bfr151,Bfr152,Bfr153,Bfr154,Bfr155,Bfr156],[10,12,(-6),1,(-6),2,10]⟩,⟨[Bfr150,Bfr151,Bfr152,Bfr190,Bfr191,Bfr154,Bfr155],[10,12,(-6),1,10,(-6),2]⟩]
private theorem Bfrk6:FQ.allOk 6 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr2,Bfr157,Bfr158,Bfr159,Bfr160,Bfr161,Bfr162,Bfr163],[2,2,1,1,2,(-2),1,2]⟩,⟨[Bfr127,Bfr3,Bfr65,Bfr36,Bfr129,Bfr181,Bfr165,Bfr189],[4,14,6,2,2,1,4,6]⟩,⟨[Bfr36,Bfr199,Bfr6,Bfr200,Bfr201,Bfr159,Bfr202,Bfr203],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr36,Bfr157,Bfr201,Bfr159,Bfr160,Bfr228,Bfr229,Bfr230],[3,3,1,3,2,3,3,2]⟩,⟨[Bfr36,Bfr199,Bfr240,Bfr200,Bfr157,Bfr241,Bfr242,Bfr243],[3,2,3,4,1,1,3,6]⟩]
private theorem Bfrk7:FQ.allOk 7 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr3,Bfr65,Bfr23,Bfr36,Bfr110,Bfr111,Bfr112,Bfr113,Bfr114],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr3,Bfr65,Bfr23,Bfr36,Bfr110,Bfr111,Bfr112,Bfr113,Bfr115],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr3,Bfr65,Bfr23,Bfr36,Bfr110,Bfr111,Bfr113,Bfr118,Bfr119],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr3,Bfr65,Bfr23,Bfr36,Bfr110,Bfr111,Bfr113,Bfr178,Bfr179],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr206,Bfr207,Bfr208,Bfr209,Bfr210,Bfr211,Bfr212,Bfr213],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr36,Bfr216,Bfr157,Bfr217,Bfr218,Bfr219,Bfr220],[3,1,3,1,2,2,1]⟩,⟨[Bfr231,Bfr36,Bfr199,Bfr232,Bfr217,Bfr218,Bfr233,Bfr228,Bfr234],[3,3,3,1,1,2,1,2,4]⟩,⟨[Bfr36,Bfr222,Bfr207,Bfr208,Bfr209,Bfr210,Bfr213,Bfr244],[12,12,4,12,8,(-3),12,8]⟩,⟨[Bfr206,Bfr207,Bfr208,Bfr209,Bfr250,Bfr211,Bfr212,Bfr251],[14,4,12,8,3,6,6,12]⟩,⟨[Bfr36,Bfr222,Bfr207,Bfr208,Bfr209,Bfr250,Bfr251,Bfr244],[12,12,4,12,8,3,12,8]⟩]
private theorem Bfrk8:FQ.allOk 8 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr127,Bfr3,Bfr65,Bfr128,Bfr36,Bfr129,Bfr130,Bfr131,Bfr132,Bfr133],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr127,Bfr3,Bfr65,Bfr128,Bfr36,Bfr129,Bfr130,Bfr131,Bfr164,Bfr165],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr3,Bfr128,Bfr36,Bfr129,Bfr130,Bfr166,Bfr131,Bfr164,Bfr167,Bfr168],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[Bfr127,Bfr3,Bfr128,Bfr36,Bfr130,Bfr180,Bfr131,Bfr181,Bfr165,Bfr182],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem Bfrk9:FQ.allOk 9 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr28,Bfr36,Bfr221,Bfr130,Bfr222,Bfr223,Bfr210,Bfr224,Bfr225,Bfr226,Bfr227],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[Bfr28,Bfr36,Bfr221,Bfr130,Bfr222,Bfr223,Bfr250,Bfr224,Bfr225,Bfr254,Bfr227],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem Bfrk10:FQ.allOk 10 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14],[1,11357,4,54885,10,4,320913,145344,4,30233,99990,(-58062),3129,597,2999]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr15,Bfr16],[1,11357,4,54885,10,320913,145344,4,30233,99990,(-58062),3129,597,4,2999]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr23,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr24,Bfr25,Bfr26],[1,11357,3129,10,4,54905,4,320913,145344,4,30233,100000,(-14518),597,2999]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr23,Bfr2,Bfr3,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr24,Bfr25,Bfr15,Bfr16],[1,11357,3129,10,4,54905,320913,145344,4,30233,100000,(-14518),597,4,2999]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr29,Bfr30,Bfr31],[1,11357,3129,4,54885,10,4,320893,145344,4,30223,100000,(-14518),597,2999]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr3,Bfr28,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr33,Bfr34,Bfr31],[1,11357,3129,4,54885,10,4,320893,145344,4,30223,100000,14518,597,2999]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr42,Bfr43,Bfr44,Bfr45,Bfr46,Bfr47],[12,136284,37548,822212,377716,377716,48,3125364,1744128,48,822164,66852,9863,7164,35988,740512]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr48,Bfr4,Bfr6,Bfr7,Bfr8,Bfr42,Bfr43,Bfr49,Bfr44,Bfr45,Bfr15,Bfr16],[4,45428,12516,399976,49336,1041788,581376,16,120916,350664,120932,64997,2388,16,11996]⟩,⟨[Bfr0,Bfr1,Bfr22,Bfr48,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr42,Bfr43,Bfr45,Bfr52,Bfr53],[1,11357,3129,26125,51101,22768,22768,4,260447,145344,4,51097,31696,597,2999,53001]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr54,Bfr22,Bfr48,Bfr4,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr57,Bfr58,Bfr59,Bfr52,Bfr60],[1,3129,22764,31696,22768,22768,4,321939,145344,61492,4,11357,81482,52997,597,2999,53001]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr57,Bfr58,Bfr62,Bfr59,Bfr52,Bfr63],[10,31290,79028,167612,381398,460466,460466,40,2604470,1453440,40,113570,517596,381358,37153,5970,29990,381398]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr57,Bfr58,Bfr62,Bfr59,Bfr31,Bfr60],[3,9387,99988,100000,100000,12,807337,436032,25996,12,34071,307838,190687,1073,1791,8997,190699]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr57,Bfr58,Bfr62,Bfr59,Bfr31,Bfr63],[10,31290,79028,167612,381398,460466,460466,40,2604470,1453440,40,113570,517596,381358,67143,5970,29990,381398]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr57,Bfr58,Bfr24,Bfr34,Bfr31,Bfr60],[3,9387,99988,100000,100000,12,807337,436032,25996,12,34071,307838,190687,6446,1791,8997,190699]⟩,⟨[Bfr54,Bfr22,Bfr3,Bfr65,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr57,Bfr58,Bfr24,Bfr34,Bfr31,Bfr63],[10,31290,167612,79028,381398,460466,460466,40,2604470,1453440,40,113570,517596,302330,85053,5970,29990,381398]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr58,Bfr68,Bfr24,Bfr34,Bfr69,Bfr70,Bfr31],[3,9387,90711,100000,100000,12,907325,436032,125984,12,90699,190699,6446,1791,117139,(-34071),8997]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr58,Bfr68,Bfr24,Bfr34,Bfr71,Bfr72,Bfr31],[3,9387,90711,100000,100000,12,907325,436032,125984,12,90699,190699,6446,1791,(-105782),11357,8997]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr58,Bfr24,Bfr34,Bfr73,Bfr74,Bfr60,Bfr31],[3,9387,99988,100000,100000,12,807337,436032,25996,12,190687,6446,1791,273767,34071,190699,8997]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr24,Bfr34,Bfr73,Bfr74,Bfr63,Bfr31],[10,31290,79028,167612,381398,460466,460466,40,2604470,1453440,40,381358,85053,5970,404026,113570,381398,29990]⟩,⟨[Bfr54,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr57,Bfr58,Bfr76,Bfr29,Bfr12,Bfr31,Bfr60],[3,99988,100000,100000,12,807337,436032,25996,12,34071,307838,190687,1791,1073,9387,8997,190699]⟩,⟨[Bfr54,Bfr2,Bfr36,Bfr5,Bfr6,Bfr7,Bfr77,Bfr8,Bfr56,Bfr57,Bfr58,Bfr78,Bfr68,Bfr79,Bfr76,Bfr12,Bfr31,Bfr63],[1,38461,30592,4,327551,145344,22368,4,11357,36305,60825,30592,16089,1013,597,3129,2999,22368]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr58,Bfr68,Bfr80,Bfr81,Bfr76,Bfr33,Bfr31],[1,3129,135950,4,430062,145344,169615,4,11357,35946,24520,5713,100000,597,16309,2999]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr58,Bfr68,Bfr80,Bfr81,Bfr83,Bfr25,Bfr31],[1,3129,135950,4,430062,145344,169615,4,11357,35946,24520,5713,100000,14518,597,2999]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr56,Bfr58,Bfr68,Bfr80,Bfr81,Bfr85,Bfr34,Bfr31],[1,3129,135950,4,430062,145344,169615,4,11357,35946,24520,5713,100000,14518,597,2999]⟩,⟨[Bfr54,Bfr1,Bfr2,Bfr4,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr86,Bfr102,Bfr103,Bfr92,Bfr97,Bfr93],[6,68142,181422,255414,46509,46509,24,1562682,872064,24,181398,68353,296260,215262,18774,3582,17994]⟩,⟨[Bfr54,Bfr1,Bfr65,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr120,Bfr103,Bfr29,Bfr12,Bfr121,Bfr31,Bfr122],[14,158998,10072,611130,611130,56,3646258,2034816,56,423262,433390,502278,102313,43806,8358,41986,1034392]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr3,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr134,Bfr58,Bfr135,Bfr103,Bfr136,Bfr137,Bfr90,Bfr138,Bfr139],[4,45428,12516,1024432,320956,320956,16,1041788,581376,16,562852,16,143540,(-38315),2388,11996,441920,562884]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr103,Bfr136,Bfr137,Bfr90,Bfr145,Bfr146,Bfr147,Bfr148],[1,11357,3129,100004,4,260447,145344,4,35877,10482,597,2999,100000,205561,60466,30233]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr23,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr134,Bfr135,Bfr103,Bfr136,Bfr137,Bfr90,Bfr146,Bfr149],[1,11357,3129,93806,8,33332,33332,4,260447,145344,4,4,35885,2148,597,2999,72233,63573]⟩,⟨[Bfr54,Bfr1,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr169,Bfr135,Bfr103,Bfr170,Bfr12,Bfr171,Bfr46,Bfr172,Bfr146,Bfr173],[1,11357,33336,33332,4,260447,145344,4,2,(-2),35873,2149,3129,597,2999,93798,72225,30235]⟩,⟨[Bfr54,Bfr1,Bfr23,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr134,Bfr135,Bfr103,Bfr170,Bfr12,Bfr171,Bfr46,Bfr146,Bfr138],[1,11357,93806,8,33332,33332,4,260447,145344,4,4,35885,2148,3129,597,2999,72233,63573]⟩,⟨[Bfr54,Bfr1,Bfr65,Bfr36,Bfr41,Bfr5,Bfr174,Bfr8,Bfr57,Bfr58,Bfr135,Bfr170,Bfr12,Bfr171,Bfr46,Bfr175,Bfr176,Bfr177],[10,113570,79028,460466,460466,40,1453440,40,404026,302330,(-381398),85053,31290,5970,29990,(-167612),(-381398),302410]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr5,Bfr6,Bfr7,Bfr8,Bfr103,Bfr183,Bfr184,Bfr16,Bfr185,Bfr186,Bfr146,Bfr187,Bfr188],[1,11357,3129,4,260447,145344,4,35877,597,(-14518),2999,160466,30233,205561,100000,100004]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr3,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr134,Bfr58,Bfr135,Bfr103,Bfr184,Bfr183,Bfr16,Bfr192,Bfr193],[4,45428,12516,1024432,320956,320956,16,1041788,581376,16,562852,16,143540,(-38315),2388,11996,441920,562884]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr23,Bfr2,Bfr5,Bfr6,Bfr7,Bfr8,Bfr103,Bfr184,Bfr183,Bfr16,Bfr192,Bfr194,Bfr146],[1,11357,3129,60466,100004,4,260447,145344,4,35877,10482,597,2999,30233,100000,205561]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr2,Bfr5,Bfr174,Bfr8,Bfr58,Bfr135,Bfr103,Bfr184,Bfr183,Bfr16,Bfr192,Bfr175,Bfr176,Bfr177],[1,11357,3129,360470,4,145344,4,260466,100000,235877,(-14518),597,2999,230233,(-54905),100000,30241]⟩,⟨[Bfr54,Bfr1,Bfr23,Bfr5,Bfr77,Bfr8,Bfr58,Bfr195,Bfr135,Bfr196,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr198],[3,34071,160478,12,30241,12,30229,100008,269783,30217,247165,(-43554),9387,1791,8997,435345,436032]⟩,⟨[Bfr54,Bfr1,Bfr61,Bfr5,Bfr174,Bfr7,Bfr8,Bfr135,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr204,Bfr186,Bfr185],[2,22714,8,8,260447,30241,8,99996,271746,(-29036),6258,1194,5998,311118,100004,260474,420928]⟩,⟨[Bfr54,Bfr1,Bfr23,Bfr2,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr205,Bfr192],[2,22714,120948,200008,8,260447,30241,8,100004,271762,(-29036),6258,1194,5998,411122,99996,160478]⟩,⟨[Bfr54,Bfr1,Bfr2,Bfr61,Bfr5,Bfr174,Bfr7,Bfr8,Bfr57,Bfr135,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr214,Bfr215],[16,181712,2083792,120932,64,2083576,241928,64,151560,(-362796),318877,50064,9552,47984,3530840,241864,2204660]⟩,⟨[Bfr54,Bfr1,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr238,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr239,Bfr172,Bfr173],[10,113570,40,1302235,151205,40,40,199992,1158818,(-145180),31290,5970,29990,2055570,40,1204836,702434]⟩]
private theorem Bfrk12:FQ.allOk 17 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr54,Bfr1,Bfr23,Bfr2,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr238,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr138],[10,113570,1204716,80,40,1302235,151205,40,40,199992,1158818,(-145180),31290,5970,29990,2055610,502402]⟩,⟨[Bfr54,Bfr1,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr238,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr239,Bfr248,Bfr192],[10,113570,40,1302235,151205,40,40,199992,1158818,(-145180),31290,5970,29990,2055570,40,1204836,502402]⟩,⟨[Bfr54,Bfr1,Bfr23,Bfr2,Bfr5,Bfr174,Bfr7,Bfr134,Bfr57,Bfr135,Bfr197,Bfr12,Bfr25,Bfr26,Bfr146,Bfr249,Bfr215],[2,22714,120948,200008,8,260447,30241,8,49194,(-60474),51203,6258,1194,5998,411122,60482,320956]⟩,⟨[Bfr54,Bfr1,Bfr2,Bfr5,Bfr174,Bfr8,Bfr58,Bfr135,Bfr196,Bfr103,Bfr197,Bfr12,Bfr25,Bfr26,Bfr175,Bfr176,Bfr177],[3,34071,160478,12,436032,12,90699,69767,230233,247165,(-43554),9387,1791,8997,(-394948),69767,90723]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr23,Bfr5,Bfr77,Bfr8,Bfr58,Bfr195,Bfr135,Bfr196,Bfr103,Bfr85,Bfr30,Bfr31,Bfr146,Bfr198],[3,34071,9387,160478,12,30241,12,30229,100008,269783,30217,247165,43554,1791,8997,435345,436032]⟩,⟨[Bfr54,Bfr22,Bfr61,Bfr5,Bfr174,Bfr7,Bfr8,Bfr56,Bfr135,Bfr103,Bfr85,Bfr30,Bfr31,Bfr146,Bfr204,Bfr186,Bfr185],[2,6258,8,8,260447,30241,8,22714,99996,249032,29036,1194,5998,311118,100004,260474,420928]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr23,Bfr2,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr103,Bfr85,Bfr30,Bfr31,Bfr146,Bfr205,Bfr192],[2,22714,6258,120948,200008,8,260447,30241,8,100004,271762,29036,1194,5998,411122,99996,160478]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr2,Bfr61,Bfr5,Bfr174,Bfr7,Bfr8,Bfr57,Bfr135,Bfr252,Bfr30,Bfr31,Bfr146,Bfr214,Bfr253],[16,181712,50064,2083792,120932,64,2083576,241928,64,151560,(-362796),318877,9552,47984,3530840,241864,2204660]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr238,Bfr103,Bfr85,Bfr30,Bfr31,Bfr146,Bfr239,Bfr172,Bfr173],[10,113570,31290,40,1302235,151205,40,40,199992,1158818,145180,5970,29990,2055570,40,1204836,702434]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr23,Bfr2,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr238,Bfr103,Bfr85,Bfr30,Bfr31,Bfr146,Bfr138],[10,113570,31290,1204716,80,40,1302235,151205,40,40,199992,1158818,145180,5970,29990,2055610,502402]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr5,Bfr174,Bfr7,Bfr134,Bfr135,Bfr238,Bfr103,Bfr85,Bfr30,Bfr31,Bfr146,Bfr239,Bfr248,Bfr192],[10,113570,31290,40,1302235,151205,40,40,199992,1158818,145180,5970,29990,2055570,40,1204836,502402]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr23,Bfr2,Bfr5,Bfr174,Bfr7,Bfr134,Bfr57,Bfr135,Bfr252,Bfr30,Bfr31,Bfr146,Bfr249,Bfr253],[2,22714,6258,120948,200008,8,260447,30241,8,49194,(-60474),51203,1194,5998,411122,60482,320956]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr2,Bfr5,Bfr174,Bfr8,Bfr58,Bfr135,Bfr196,Bfr103,Bfr85,Bfr30,Bfr31,Bfr175,Bfr176,Bfr177],[3,34071,9387,160478,12,436032,12,90699,69767,230233,247165,43554,1791,8997,(-394948),69767,90723]⟩,⟨[Bfr54,Bfr1,Bfr22,Bfr2,Bfr5,Bfr6,Bfr7,Bfr134,Bfr58,Bfr195,Bfr135,Bfr196,Bfr238,Bfr103,Bfr34,Bfr256,Bfr31],[12,136284,37548,641912,48,3125364,1744128,48,641816,92346,277086,456229,93337,988660,7164,174216,35988]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr3,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr195,Bfr169,Bfr196,Bfr257,Bfr70,Bfr171,Bfr46],[2,6258,29556,46604,104449,11695,8,520894,290688,8,122302,15459,46377,25784,(-12796),(-22714),1194,5998]⟩,⟨[Bfr54,Bfr22,Bfr48,Bfr3,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr169,Bfr135,Bfr71,Bfr72,Bfr171,Bfr46,Bfr258],[30,93870,237084,1647030,2525592,237204,120,7813410,4360320,120,2288268,1144194,(-1144194),(-1439218),113570,17910,89970,255159]⟩,⟨[Bfr54,Bfr23,Bfr2,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr195,Bfr169,Bfr71,Bfr72,Bfr171,Bfr46,Bfr259,Bfr12],[18,6892,155976,1172097,27903,72,4688046,2616192,72,1300098,190699,572097,(-253294),68142,10746,53982,38676,56322]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr5,Bfr6,Bfr7,Bfr134,Bfr58,Bfr195,Bfr135,Bfr196,Bfr238,Bfr71,Bfr72,Bfr171,Bfr46,Bfr260],[12,37548,641912,48,3125364,1744128,48,641816,92346,277086,456229,93337,897804,45428,7164,35988,174216]⟩,⟨[Bfr54,Bfr22,Bfr2,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr58,Bfr195,Bfr196,Bfr74,Bfr171,Bfr46],[2,6258,29556,227,46377,58072,58072,8,520894,290688,8,9918,75925,15459,25784,12796,1194,5998]⟩]
private theorem Bfrk13:FQ.allOk 17 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr54,Bfr1,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr57,Bfr58,Bfr86,Bfr12,Bfr87,Bfr88,Bfr89,Bfr90],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,62580,11940,190699,190699,59980]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr57,Bfr58,Bfr86,Bfr12,Bfr89,Bfr87,Bfr94,Bfr90],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,190699,3582,190699,17994]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr57,Bfr58,Bfr86,Bfr12,Bfr87,Bfr94,Bfr89,Bfr90],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,3582,190699,190699,17994]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr57,Bfr58,Bfr86,Bfr91,Bfr95,Bfr88,Bfr96,Bfr16],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,62580,11940,190699,190699,59980]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr57,Bfr58,Bfr86,Bfr96,Bfr91,Bfr95,Bfr94,Bfr16],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,190699,18774,3582,190699,17994]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr57,Bfr58,Bfr86,Bfr91,Bfr95,Bfr94,Bfr96,Bfr16],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,3582,190699,190699,17994]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr57,Bfr58,Bfr86,Bfr91,Bfr97,Bfr88,Bfr98,Bfr16],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,62580,11940,190699,190699,59980]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr57,Bfr58,Bfr86,Bfr98,Bfr91,Bfr97,Bfr88,Bfr16],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,190699,62580,11940,190699,59980]⟩,⟨[Bfr54,Bfr1,Bfr48,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr55,Bfr8,Bfr57,Bfr58,Bfr86,Bfr91,Bfr97,Bfr94,Bfr98,Bfr16],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,3582,190699,190699,17994]⟩,⟨[Bfr54,Bfr1,Bfr2,Bfr61,Bfr4,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr58,Bfr86,Bfr102,Bfr99,Bfr103,Bfr97,Bfr88,Bfr93],[6,68142,106326,75096,180318,84057,84057,24,1562682,872064,24,181398,80869,196132,18774,65070,3582,18774,17994]⟩]
private theorem Bfrk14:FQ.allOk 18 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr54,Bfr48,Bfr3,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr58,Bfr86,Bfr12,Bfr99,Bfr69,Bfr106,Bfr107,Bfr88,Bfr105],[20,158056,335224,762796,580720,580720,80,5208940,2906880,80,227140,762716,340212,27661,34919,1035192,59980,11940,154879,35820]⟩,⟨[Bfr54,Bfr3,Bfr65,Bfr61,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr58,Bfr86,Bfr99,Bfr104,Bfr69,Bfr106,Bfr107,Bfr88,Bfr101],[14,212528,132768,500764,406504,406504,56,3646258,2034816,56,158998,423262,227084,41219,2587,768892,41986,8358,125191,27661]⟩,⟨[Bfr54,Bfr61,Bfr108,Bfr36,Bfr41,Bfr5,Bfr109,Bfr6,Bfr7,Bfr8,Bfr56,Bfr58,Bfr86,Bfr102,Bfr104,Bfr69,Bfr106,Bfr107,Bfr94,Bfr105],[30,590400,61041,748998,748998,120,43170,7813410,4360320,120,340710,950160,325720,458899,93870,1164960,89970,17910,179940,147600]⟩,⟨[Bfr54,Bfr2,Bfr108,Bfr36,Bfr41,Bfr5,Bfr6,Bfr7,Bfr8,Bfr56,Bfr58,Bfr86,Bfr102,Bfr99,Bfr69,Bfr106,Bfr107,Bfr94,Bfr101],[15,126015,62199,311142,311142,60,3906705,2180160,60,170355,453495,64460,563756,46935,287280,44985,8955,136905,26865]⟩]
private theorem Bfrk16:FQ.allOk 19 Bfrc16=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s4_range_01:MixRules62 .psi 16 ⟨100004,100004,-205561,58072,72161,-130223,-41928,4,11357,160456,0,145336,-35877,4,3129,0,597⟩ 2999:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hK h.cz un ut yn ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hK un ut yn ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 un ut yn ezr erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x0 z0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hK un ut yn ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 1 h.q.hv.1 ez kwz d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x1 d0x1 d1x0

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 0 ζ h.q.hL h.q.he.2 h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 2 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 3 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 4 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 5 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 8 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 9 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 10 ζ h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x2 d0x0 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 11 ζ h.q.hi h.b0 h.cz un ut av yn cm hg ie ef gr z0x0 z0x2 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 12 ζ h.q.hL h.q.hi h.cz un ut uv yn cm ie gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 13 ζ h.q.hL h.q.hi h.cz un ut uv yn cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 14 ζ h.q.hL h.q.hi h.cz un ut uv yn cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 1 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 4 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hK h.b0 h.so h.cz un ut yn ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hK h.b0 h.so h.cz un ut yn ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hK h.b0 h.so h.cz un ut yn ie hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 15 ζ h.q.hc h.q.hi h.q.hK h.b0 h.so h.cz un ut yn ie hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 0 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm ie hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 1 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut yn cm ie hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 2 ζ h.q.ha h.q.hs h.b0 h.so h.cz re un ut yn cm ie hs rv lmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk16 3 ζ h.q.hi h.q.hs h.b0 h.so h.cz un ut yn cm ie hs rv lmu2 g0x0 y2 y d0x0 d1x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (15) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 16 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz un ut yn ie hw g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 17 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 0 h.q.ha hg high.eq wax0 d2x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 18 ζ h.q.hc h.q.hL h.q.hi h.cz un ut yn g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 d0x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 0 h.q.hi ie hw high.eq g0x0 d3x0 d3x1 d4x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 r (12) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 20 ζ h.q.hc h.b0 h.so h.cz un ut yn la high.eq g0x0 wax0 wax1 wax3 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 wax3 d0x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 yn hg ie high.eq wax0 wax1 wax3 d0x3 d3x0 d3x1 d3x5
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (21) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 23 ζ h.q.hc h.q.hL h.cz un ut yn g0x0 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 3 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
     ·rcases step53 k (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 24 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz un ut yn g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 26 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d4x0 d4x1 d4x5
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 27 ζ h.q.hc h.q.he.1 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 28 ζ h.q.hc h.q.ha h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 29 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 30 ζ h.q.hc h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 31 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 1 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x1 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk12 31 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 1 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x1 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 3 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 yn ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 5 ζ h.q.hL h.q.ha h.cz h.pay.pole.1 ut yn cm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 y7 d0x1 d1x0 d2x1 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 8 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 7 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq eq7 y7 d0x1 d1x0 d2x2 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 8 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 10 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x1 d1x0 d2x1 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 8 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 10 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x1 d1x0 d2x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 12 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 yn ie high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x5
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 13 ζ h.q.hc h.q.hL h.q.hi h.cz un ut ay ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 14 ζ h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut yn ie lm la high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 15 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 16 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn ie lm la g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 17 ζ h.q.hL h.q.hi h.cz un ut ay ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 18 ζ h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm ie lm high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLedger65_s4_range_01
