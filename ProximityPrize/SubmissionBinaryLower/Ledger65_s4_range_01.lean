import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-205561) (.v 2))) (.mul 58072 (.v 3))) (.mul 72161 (.sub (.v 4) (.v 5)))) (.mul (-130223) (.v 6))) (.mul (-41928) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11357 (.v 11))) (.mul 145336 (.v 10))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 597 (.v 14))) (.mul 2999 (.v 15))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr15:FQ.R:=.le (.k 16) (.v 12)
private noncomputable def fr16:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)





private noncomputable def fr22:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr25:FQ.R:=.le (.mul (-4) (.k 16)) (.v 14)
private noncomputable def fr26:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)

private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr30:FQ.R:=.le (.mul (-8) (.k 16)) (.v 14)
private noncomputable def fr31:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)

private noncomputable def fr33:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr34:FQ.R:=.le (.mul (-12) (.k 16)) (.v 14)

private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr37:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr39:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 16))
private noncomputable def fr40:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr41:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr42:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr44:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr45:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr46:FQ.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr48:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr50:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 16))
private noncomputable def fr51:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def fr52:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr54:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 100004 (.sub (.v 0) (.v 1))) (.mul 100004 (.v 1))) (.mul (-205561) (.v 2))) (.mul 58072 (.v 3))) (.mul 72161 (.sub (.v 4) (.v 5)))) (.mul (-130223) (.v 6))) (.mul (-41928) (.sub (.v 7) (.v 5)))) (.mul 4 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11357 (.v 11))) (.mul 160456 (.v 6))) (.mul 145336 (.v 10))) (.mul (-35877) (.v 16))) (.mul 4 (.v 12))) (.mul 3129 (.v 13))) (.mul 597 (.v 14))) (.mul 2999 (.v 15))) (.k 0)
private noncomputable def fr55:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 11)
private noncomputable def fr57:FQ.R:=.le (.k 16) (.v 16)
private noncomputable def fr58:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr59:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr61:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr62:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr63:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 8)) (.add (.v 7) (.v 4))

private noncomputable def fr65:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def fr67:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def fr68:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.k 16)) (.v 16)
private noncomputable def fr70:FQ.R:=.eq (.v 11) (.v 16)
private noncomputable def fr71:FQ.R:=.eq (.v 16) (.mul 3 (.k 16))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 11))
private noncomputable def fr73:FQ.R:=.le (.mul 4 (.k 16)) (.v 16)
private noncomputable def fr74:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)

private noncomputable def fr76:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 14)
private noncomputable def fr77:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr78:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr79:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr80:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr81:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr83:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr85:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr86:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr87:FQ.R:=.le (.mul (-5) (.k 16)) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr89:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def fr90:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def fr93:FQ.R:=.le (.mul 6 (.k 16)) (.v 15)
private noncomputable def fr94:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def fr96:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def fr97:FQ.R:=.le (.mul 9 (.k 16)) (.v 14)
private noncomputable def fr98:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def fr99:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 13)

private noncomputable def fr101:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr103:FQ.R:=.eq (.v 16) (.k 16)
private noncomputable def fr104:FQ.R:=.le (.sub (.v 18) (.k 16)) (.v 13)
private noncomputable def fr105:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr106:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr107:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr109:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr111:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr112:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr113:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr115:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))


private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 16))
private noncomputable def fr119:FQ.R:=.le (.v 4) (.k 15)
private noncomputable def fr120:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr121:FQ.R:=.le (.mul (-9) (.k 16)) (.v 14)
private noncomputable def fr122:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 4)
private noncomputable def fr123:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))



private noncomputable def fr127:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr129:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr130:FQ.R:=.le (.k 16) (.v 8)
private noncomputable def fr131:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr132:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def fr133:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 6))
private noncomputable def fr134:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr135:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 8)) (.v 4))
private noncomputable def fr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr137:FQ.R:=.le (.mul (-6) (.k 16)) (.v 14)
private noncomputable def fr138:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr139:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr140:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr141:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def fr142:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr143:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 0)
private noncomputable def fr144:FQ.R:=.le (.v 1) (.k 14)
private noncomputable def fr145:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr146:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr147:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr149:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr150:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr151:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def fr152:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 16))
private noncomputable def fr154:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr155:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr156:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 7))
private noncomputable def fr157:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr158:FQ.R:=.le (.add (.v 2) (.k 1)) (.v 4)
private noncomputable def fr159:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr160:FQ.R:=.eq (.v 6) (.k 16)
private noncomputable def fr161:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr162:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr163:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 16))
private noncomputable def fr165:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 5))
private noncomputable def fr166:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr167:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr168:FQ.R:=.le (.v 4) (.k 12)
private noncomputable def fr169:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr171:FQ.R:=.le (.mul (-3) (.k 16)) (.v 14)
private noncomputable def fr172:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def fr173:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 6))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr175:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr176:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr177:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr178:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr179:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr180:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def fr182:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr183:FQ.R:=.le (.mul 0 (.k 16)) (.v 14)
private noncomputable def fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr185:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def fr187:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr188:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr189:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 6)
private noncomputable def fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 16))
private noncomputable def fr191:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 5))
private noncomputable def fr192:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr193:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr194:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr195:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr196:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr198:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr199:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr200:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def fr201:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr203:FQ.R:=.le (.v 2) (.k 10)
private noncomputable def fr204:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr206:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr207:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr208:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr209:FQ.R:=.eq (.v 7) (.k 16)
private noncomputable def fr210:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def fr211:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr213:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def fr214:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr215:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr216:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr217:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr218:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr219:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr220:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr221:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr222:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr223:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr224:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr225:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr226:FQ.R:=.le (.v 9) (.k 71)
private noncomputable def fr227:FQ.R:=.le (.v 5) (.k 22)
private noncomputable def fr228:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr229:FQ.R:=.le (.v 2) (.k 12)
private noncomputable def fr230:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr231:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr232:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr233:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr234:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 5))
private noncomputable def fr235:FQ.R:=.le (.v 0) (.k 12)
private noncomputable def fr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr237:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr238:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr239:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr240:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr241:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr242:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr243:FQ.R:=.le (.v 2) (.k 11)
private noncomputable def fr244:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr246:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 0)
private noncomputable def fr247:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr248:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr249:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr251:FQ.R:=.le (.v 2) (.k 17)
private noncomputable def fr252:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def fr253:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def fr254:FQ.R:=.le (.v 9) (.k 231)

private noncomputable def fr256:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr257:FQ.R:=.eq (.v 16) (.mul 2 (.k 16))
private noncomputable def fr258:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def fr259:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def fr260:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr66,fr67],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr235,fr236,fr237],[1,1,1]⟩,⟨[fr245,fr246,fr247],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr140,fr141,fr142,fr123,fr143,fr144],[4,8,(-4),1,4,8]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr36,fr37,fr38,fr39,fr40],[4,4,4,1,4]⟩,⟨[fr36,fr37,fr38,fr50,fr51],[4,4,4,1,4]⟩,⟨[fr150,fr151,fr152,fr153,fr154,fr155,fr156],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr150,fr151,fr152,fr190,fr191,fr154,fr155],[10,12,(-6),1,10,(-6),2]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr2,fr157,fr158,fr159,fr160,fr161,fr162,fr163],[2,2,1,1,2,(-2),1,2]⟩,⟨[fr127,fr3,fr65,fr36,fr129,fr181,fr165,fr189],[4,14,6,2,2,1,4,6]⟩,⟨[fr36,fr199,fr6,fr200,fr201,fr159,fr202,fr203],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr36,fr157,fr201,fr159,fr160,fr228,fr229,fr230],[3,3,1,3,2,3,3,2]⟩,⟨[fr36,fr199,fr240,fr200,fr157,fr241,fr242,fr243],[3,2,3,4,1,1,3,6]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr3,fr65,fr23,fr36,fr110,fr111,fr112,fr113,fr114],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr65,fr23,fr36,fr110,fr111,fr112,fr113,fr115],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr65,fr23,fr36,fr110,fr111,fr113,fr118,fr119],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr65,fr23,fr36,fr110,fr111,fr113,fr178,fr179],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr206,fr207,fr208,fr209,fr210,fr211,fr212,fr213],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr36,fr216,fr157,fr217,fr218,fr219,fr220],[3,1,3,1,2,2,1]⟩,⟨[fr231,fr36,fr199,fr232,fr217,fr218,fr233,fr228,fr234],[3,3,3,1,1,2,1,2,4]⟩,⟨[fr36,fr222,fr207,fr208,fr209,fr210,fr213,fr244],[12,12,4,12,8,(-3),12,8]⟩,⟨[fr206,fr207,fr208,fr209,fr250,fr211,fr212,fr251],[14,4,12,8,3,6,6,12]⟩,⟨[fr36,fr222,fr207,fr208,fr209,fr250,fr251,fr244],[12,12,4,12,8,3,12,8]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr127,fr3,fr65,fr128,fr36,fr129,fr130,fr131,fr132,fr133],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr127,fr3,fr65,fr128,fr36,fr129,fr130,fr131,fr164,fr165],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr128,fr36,fr129,fr130,fr166,fr131,fr164,fr167,fr168],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[fr127,fr3,fr128,fr36,fr130,fr180,fr131,fr181,fr165,fr182],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr28,fr36,fr221,fr130,fr222,fr223,fr210,fr224,fr225,fr226,fr227],[19,21,45,80,21,(-40),(-10),1,45,1,100]⟩,⟨[fr28,fr36,fr221,fr130,fr222,fr223,fr250,fr224,fr225,fr254,fr227],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem frk10:FQ.allOk 10 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,11357,4,54885,10,4,320913,145344,4,30233,99990,(-58062),3129,597,2999]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr15,fr16],[1,11357,4,54885,10,320913,145344,4,30233,99990,(-58062),3129,597,4,2999]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr24,fr25,fr26],[1,11357,3129,10,4,54905,4,320913,145344,4,30233,100000,(-14518),597,2999]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr3,fr6,fr7,fr8,fr9,fr10,fr24,fr25,fr15,fr16],[1,11357,3129,10,4,54905,320913,145344,4,30233,100000,(-14518),597,4,2999]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr28,fr5,fr6,fr7,fr8,fr9,fr10,fr29,fr30,fr31],[1,11357,3129,4,54885,10,4,320893,145344,4,30223,100000,(-14518),597,2999]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr28,fr5,fr6,fr7,fr8,fr9,fr10,fr33,fr34,fr31],[1,11357,3129,4,54885,10,4,320893,145344,4,30223,100000,14518,597,2999]⟩,⟨[fr0,fr1,fr22,fr2,fr36,fr41,fr5,fr6,fr7,fr8,fr42,fr43,fr44,fr45,fr46,fr47],[12,136284,37548,822212,377716,377716,48,3125364,1744128,48,822164,66852,9863,7164,35988,740512]⟩,⟨[fr0,fr1,fr22,fr48,fr4,fr6,fr7,fr8,fr42,fr43,fr49,fr44,fr45,fr15,fr16],[4,45428,12516,399976,49336,1041788,581376,16,120916,350664,120932,64997,2388,16,11996]⟩,⟨[fr0,fr1,fr22,fr48,fr2,fr36,fr41,fr5,fr6,fr7,fr8,fr42,fr43,fr45,fr52,fr53],[1,11357,3129,26125,51101,22768,22768,4,260447,145344,4,51097,31696,597,2999,53001]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr54,fr22,fr48,fr4,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr56,fr57,fr58,fr59,fr52,fr60],[1,3129,22764,31696,22768,22768,4,321939,145344,61492,4,11357,81482,52997,597,2999,53001]⟩,⟨[fr54,fr22,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr57,fr58,fr62,fr59,fr52,fr63],[10,31290,79028,167612,381398,460466,460466,40,2604470,1453440,40,113570,517596,381358,37153,5970,29990,381398]⟩,⟨[fr54,fr22,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr56,fr57,fr58,fr62,fr59,fr31,fr60],[3,9387,99988,100000,100000,12,807337,436032,25996,12,34071,307838,190687,1073,1791,8997,190699]⟩,⟨[fr54,fr22,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr57,fr58,fr62,fr59,fr31,fr63],[10,31290,79028,167612,381398,460466,460466,40,2604470,1453440,40,113570,517596,381358,67143,5970,29990,381398]⟩,⟨[fr54,fr22,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr56,fr57,fr58,fr24,fr34,fr31,fr60],[3,9387,99988,100000,100000,12,807337,436032,25996,12,34071,307838,190687,6446,1791,8997,190699]⟩,⟨[fr54,fr22,fr3,fr65,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr57,fr58,fr24,fr34,fr31,fr63],[10,31290,167612,79028,381398,460466,460466,40,2604470,1453440,40,113570,517596,302330,85053,5970,29990,381398]⟩,⟨[fr54,fr22,fr2,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr58,fr68,fr24,fr34,fr69,fr70,fr31],[3,9387,90711,100000,100000,12,907325,436032,125984,12,90699,190699,6446,1791,117139,(-34071),8997]⟩,⟨[fr54,fr22,fr2,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr58,fr68,fr24,fr34,fr71,fr72,fr31],[3,9387,90711,100000,100000,12,907325,436032,125984,12,90699,190699,6446,1791,(-105782),11357,8997]⟩,⟨[fr54,fr22,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr58,fr24,fr34,fr73,fr74,fr60,fr31],[3,9387,99988,100000,100000,12,807337,436032,25996,12,190687,6446,1791,273767,34071,190699,8997]⟩,⟨[fr54,fr22,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr24,fr34,fr73,fr74,fr63,fr31],[10,31290,79028,167612,381398,460466,460466,40,2604470,1453440,40,381358,85053,5970,404026,113570,381398,29990]⟩,⟨[fr54,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr56,fr57,fr58,fr76,fr29,fr12,fr31,fr60],[3,99988,100000,100000,12,807337,436032,25996,12,34071,307838,190687,1791,1073,9387,8997,190699]⟩,⟨[fr54,fr2,fr36,fr5,fr6,fr7,fr77,fr8,fr56,fr57,fr58,fr78,fr68,fr79,fr76,fr12,fr31,fr63],[1,38461,30592,4,327551,145344,22368,4,11357,36305,60825,30592,16089,1013,597,3129,2999,22368]⟩,⟨[fr54,fr22,fr2,fr5,fr6,fr7,fr55,fr8,fr56,fr58,fr68,fr80,fr81,fr76,fr33,fr31],[1,3129,135950,4,430062,145344,169615,4,11357,35946,24520,5713,100000,597,16309,2999]⟩,⟨[fr54,fr22,fr2,fr5,fr6,fr7,fr55,fr8,fr56,fr58,fr68,fr80,fr81,fr83,fr25,fr31],[1,3129,135950,4,430062,145344,169615,4,11357,35946,24520,5713,100000,14518,597,2999]⟩,⟨[fr54,fr22,fr2,fr5,fr6,fr7,fr55,fr8,fr56,fr58,fr68,fr80,fr81,fr85,fr34,fr31],[1,3129,135950,4,430062,145344,169615,4,11357,35946,24520,5713,100000,14518,597,2999]⟩,⟨[fr54,fr1,fr2,fr4,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr86,fr102,fr103,fr92,fr97,fr93],[6,68142,181422,255414,46509,46509,24,1562682,872064,24,181398,68353,296260,215262,18774,3582,17994]⟩,⟨[fr54,fr1,fr65,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr120,fr103,fr29,fr12,fr121,fr31,fr122],[14,158998,10072,611130,611130,56,3646258,2034816,56,423262,433390,502278,102313,43806,8358,41986,1034392]⟩,⟨[fr54,fr1,fr22,fr3,fr36,fr41,fr5,fr6,fr7,fr134,fr58,fr135,fr103,fr136,fr137,fr90,fr138,fr139],[4,45428,12516,1024432,320956,320956,16,1041788,581376,16,562852,16,143540,(-38315),2388,11996,441920,562884]⟩,⟨[fr54,fr1,fr22,fr2,fr5,fr6,fr7,fr8,fr103,fr136,fr137,fr90,fr145,fr146,fr147,fr148],[1,11357,3129,100004,4,260447,145344,4,35877,10482,597,2999,100000,205561,60466,30233]⟩,⟨[fr54,fr1,fr22,fr23,fr2,fr36,fr41,fr5,fr6,fr7,fr134,fr135,fr103,fr136,fr137,fr90,fr146,fr149],[1,11357,3129,93806,8,33332,33332,4,260447,145344,4,4,35885,2148,597,2999,72233,63573]⟩,⟨[fr54,fr1,fr36,fr41,fr5,fr6,fr7,fr8,fr169,fr135,fr103,fr170,fr12,fr171,fr46,fr172,fr146,fr173],[1,11357,33336,33332,4,260447,145344,4,2,(-2),35873,2149,3129,597,2999,93798,72225,30235]⟩,⟨[fr54,fr1,fr23,fr2,fr36,fr41,fr5,fr6,fr7,fr134,fr135,fr103,fr170,fr12,fr171,fr46,fr146,fr138],[1,11357,93806,8,33332,33332,4,260447,145344,4,4,35885,2148,3129,597,2999,72233,63573]⟩,⟨[fr54,fr1,fr65,fr36,fr41,fr5,fr174,fr8,fr57,fr58,fr135,fr170,fr12,fr171,fr46,fr175,fr176,fr177],[10,113570,79028,460466,460466,40,1453440,40,404026,302330,(-381398),85053,31290,5970,29990,(-167612),(-381398),302410]⟩,⟨[fr54,fr1,fr22,fr5,fr6,fr7,fr8,fr103,fr183,fr184,fr16,fr185,fr186,fr146,fr187,fr188],[1,11357,3129,4,260447,145344,4,35877,597,(-14518),2999,160466,30233,205561,100000,100004]⟩,⟨[fr54,fr1,fr22,fr3,fr36,fr41,fr5,fr6,fr7,fr134,fr58,fr135,fr103,fr184,fr183,fr16,fr192,fr193],[4,45428,12516,1024432,320956,320956,16,1041788,581376,16,562852,16,143540,(-38315),2388,11996,441920,562884]⟩,⟨[fr54,fr1,fr22,fr23,fr2,fr5,fr6,fr7,fr8,fr103,fr184,fr183,fr16,fr192,fr194,fr146],[1,11357,3129,60466,100004,4,260447,145344,4,35877,10482,597,2999,30233,100000,205561]⟩,⟨[fr54,fr1,fr22,fr2,fr5,fr174,fr8,fr58,fr135,fr103,fr184,fr183,fr16,fr192,fr175,fr176,fr177],[1,11357,3129,360470,4,145344,4,260466,100000,235877,(-14518),597,2999,230233,(-54905),100000,30241]⟩,⟨[fr54,fr1,fr23,fr5,fr77,fr8,fr58,fr195,fr135,fr196,fr103,fr197,fr12,fr25,fr26,fr146,fr198],[3,34071,160478,12,30241,12,30229,100008,269783,30217,247165,(-43554),9387,1791,8997,435345,436032]⟩,⟨[fr54,fr1,fr61,fr5,fr174,fr7,fr8,fr135,fr103,fr197,fr12,fr25,fr26,fr146,fr204,fr186,fr185],[2,22714,8,8,260447,30241,8,99996,271746,(-29036),6258,1194,5998,311118,100004,260474,420928]⟩,⟨[fr54,fr1,fr23,fr2,fr5,fr174,fr7,fr134,fr135,fr103,fr197,fr12,fr25,fr26,fr146,fr205,fr192],[2,22714,120948,200008,8,260447,30241,8,100004,271762,(-29036),6258,1194,5998,411122,99996,160478]⟩,⟨[fr54,fr1,fr2,fr61,fr5,fr174,fr7,fr8,fr57,fr135,fr197,fr12,fr25,fr26,fr146,fr214,fr215],[16,181712,2083792,120932,64,2083576,241928,64,151560,(-362796),318877,50064,9552,47984,3530840,241864,2204660]⟩,⟨[fr54,fr1,fr5,fr174,fr7,fr134,fr135,fr238,fr103,fr197,fr12,fr25,fr26,fr146,fr239,fr172,fr173],[10,113570,40,1302235,151205,40,40,199992,1158818,(-145180),31290,5970,29990,2055570,40,1204836,702434]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr54,fr1,fr23,fr2,fr5,fr174,fr7,fr134,fr135,fr238,fr103,fr197,fr12,fr25,fr26,fr146,fr138],[10,113570,1204716,80,40,1302235,151205,40,40,199992,1158818,(-145180),31290,5970,29990,2055610,502402]⟩,⟨[fr54,fr1,fr5,fr174,fr7,fr134,fr135,fr238,fr103,fr197,fr12,fr25,fr26,fr146,fr239,fr248,fr192],[10,113570,40,1302235,151205,40,40,199992,1158818,(-145180),31290,5970,29990,2055570,40,1204836,502402]⟩,⟨[fr54,fr1,fr23,fr2,fr5,fr174,fr7,fr134,fr57,fr135,fr197,fr12,fr25,fr26,fr146,fr249,fr215],[2,22714,120948,200008,8,260447,30241,8,49194,(-60474),51203,6258,1194,5998,411122,60482,320956]⟩,⟨[fr54,fr1,fr2,fr5,fr174,fr8,fr58,fr135,fr196,fr103,fr197,fr12,fr25,fr26,fr175,fr176,fr177],[3,34071,160478,12,436032,12,90699,69767,230233,247165,(-43554),9387,1791,8997,(-394948),69767,90723]⟩,⟨[fr54,fr1,fr22,fr23,fr5,fr77,fr8,fr58,fr195,fr135,fr196,fr103,fr85,fr30,fr31,fr146,fr198],[3,34071,9387,160478,12,30241,12,30229,100008,269783,30217,247165,43554,1791,8997,435345,436032]⟩,⟨[fr54,fr22,fr61,fr5,fr174,fr7,fr8,fr56,fr135,fr103,fr85,fr30,fr31,fr146,fr204,fr186,fr185],[2,6258,8,8,260447,30241,8,22714,99996,249032,29036,1194,5998,311118,100004,260474,420928]⟩,⟨[fr54,fr1,fr22,fr23,fr2,fr5,fr174,fr7,fr134,fr135,fr103,fr85,fr30,fr31,fr146,fr205,fr192],[2,22714,6258,120948,200008,8,260447,30241,8,100004,271762,29036,1194,5998,411122,99996,160478]⟩,⟨[fr54,fr1,fr22,fr2,fr61,fr5,fr174,fr7,fr8,fr57,fr135,fr252,fr30,fr31,fr146,fr214,fr253],[16,181712,50064,2083792,120932,64,2083576,241928,64,151560,(-362796),318877,9552,47984,3530840,241864,2204660]⟩,⟨[fr54,fr1,fr22,fr5,fr174,fr7,fr134,fr135,fr238,fr103,fr85,fr30,fr31,fr146,fr239,fr172,fr173],[10,113570,31290,40,1302235,151205,40,40,199992,1158818,145180,5970,29990,2055570,40,1204836,702434]⟩,⟨[fr54,fr1,fr22,fr23,fr2,fr5,fr174,fr7,fr134,fr135,fr238,fr103,fr85,fr30,fr31,fr146,fr138],[10,113570,31290,1204716,80,40,1302235,151205,40,40,199992,1158818,145180,5970,29990,2055610,502402]⟩,⟨[fr54,fr1,fr22,fr5,fr174,fr7,fr134,fr135,fr238,fr103,fr85,fr30,fr31,fr146,fr239,fr248,fr192],[10,113570,31290,40,1302235,151205,40,40,199992,1158818,145180,5970,29990,2055570,40,1204836,502402]⟩,⟨[fr54,fr1,fr22,fr23,fr2,fr5,fr174,fr7,fr134,fr57,fr135,fr252,fr30,fr31,fr146,fr249,fr253],[2,22714,6258,120948,200008,8,260447,30241,8,49194,(-60474),51203,1194,5998,411122,60482,320956]⟩,⟨[fr54,fr1,fr22,fr2,fr5,fr174,fr8,fr58,fr135,fr196,fr103,fr85,fr30,fr31,fr175,fr176,fr177],[3,34071,9387,160478,12,436032,12,90699,69767,230233,247165,43554,1791,8997,(-394948),69767,90723]⟩,⟨[fr54,fr1,fr22,fr2,fr5,fr6,fr7,fr134,fr58,fr195,fr135,fr196,fr238,fr103,fr34,fr256,fr31],[12,136284,37548,641912,48,3125364,1744128,48,641816,92346,277086,456229,93337,988660,7164,174216,35988]⟩,⟨[fr54,fr22,fr2,fr3,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr195,fr169,fr196,fr257,fr70,fr171,fr46],[2,6258,29556,46604,104449,11695,8,520894,290688,8,122302,15459,46377,25784,(-12796),(-22714),1194,5998]⟩,⟨[fr54,fr22,fr48,fr3,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr169,fr135,fr71,fr72,fr171,fr46,fr258],[30,93870,237084,1647030,2525592,237204,120,7813410,4360320,120,2288268,1144194,(-1144194),(-1439218),113570,17910,89970,255159]⟩,⟨[fr54,fr23,fr2,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr195,fr169,fr71,fr72,fr171,fr46,fr259,fr12],[18,6892,155976,1172097,27903,72,4688046,2616192,72,1300098,190699,572097,(-253294),68142,10746,53982,38676,56322]⟩,⟨[fr54,fr22,fr2,fr5,fr6,fr7,fr134,fr58,fr195,fr135,fr196,fr238,fr71,fr72,fr171,fr46,fr260],[12,37548,641912,48,3125364,1744128,48,641816,92346,277086,456229,93337,897804,45428,7164,35988,174216]⟩,⟨[fr54,fr22,fr2,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr58,fr195,fr196,fr74,fr171,fr46],[2,6258,29556,227,46377,58072,58072,8,520894,290688,8,9918,75925,15459,25784,12796,1194,5998]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr54,fr1,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr57,fr58,fr86,fr12,fr87,fr88,fr89,fr90],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,62580,11940,190699,190699,59980]⟩,⟨[fr54,fr1,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr57,fr58,fr86,fr12,fr89,fr87,fr94,fr90],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,190699,3582,190699,17994]⟩,⟨[fr54,fr1,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr57,fr58,fr86,fr12,fr87,fr94,fr89,fr90],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,3582,190699,190699,17994]⟩,⟨[fr54,fr1,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr57,fr58,fr86,fr91,fr95,fr88,fr96,fr16],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,62580,11940,190699,190699,59980]⟩,⟨[fr54,fr1,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr57,fr58,fr86,fr96,fr91,fr95,fr94,fr16],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,190699,18774,3582,190699,17994]⟩,⟨[fr54,fr1,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr57,fr58,fr86,fr91,fr95,fr94,fr96,fr16],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,3582,190699,190699,17994]⟩,⟨[fr54,fr1,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr57,fr58,fr86,fr91,fr97,fr88,fr98,fr16],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,62580,11940,190699,190699,59980]⟩,⟨[fr54,fr1,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr57,fr58,fr86,fr98,fr91,fr97,fr88,fr16],[20,227140,158056,335224,762796,580720,580720,80,5208940,2906880,80,808052,762716,340212,190699,62580,11940,190699,59980]⟩,⟨[fr54,fr1,fr48,fr36,fr41,fr5,fr6,fr7,fr55,fr8,fr57,fr58,fr86,fr91,fr97,fr94,fr98,fr16],[6,68142,199976,174216,174216,24,1614674,872064,51992,24,547534,381374,25784,18774,3582,190699,190699,17994]⟩,⟨[fr54,fr1,fr2,fr61,fr4,fr36,fr41,fr5,fr6,fr7,fr8,fr58,fr86,fr102,fr99,fr103,fr97,fr88,fr93],[6,68142,106326,75096,180318,84057,84057,24,1562682,872064,24,181398,80869,196132,18774,65070,3582,18774,17994]⟩]
private theorem frk14:FQ.allOk 18 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr54,fr48,fr3,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr58,fr86,fr12,fr99,fr69,fr106,fr107,fr88,fr105],[20,158056,335224,762796,580720,580720,80,5208940,2906880,80,227140,762716,340212,27661,34919,1035192,59980,11940,154879,35820]⟩,⟨[fr54,fr3,fr65,fr61,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr58,fr86,fr99,fr104,fr69,fr106,fr107,fr88,fr101],[14,212528,132768,500764,406504,406504,56,3646258,2034816,56,158998,423262,227084,41219,2587,768892,41986,8358,125191,27661]⟩,⟨[fr54,fr61,fr108,fr36,fr41,fr5,fr109,fr6,fr7,fr8,fr56,fr58,fr86,fr102,fr104,fr69,fr106,fr107,fr94,fr105],[30,590400,61041,748998,748998,120,43170,7813410,4360320,120,340710,950160,325720,458899,93870,1164960,89970,17910,179940,147600]⟩,⟨[fr54,fr2,fr108,fr36,fr41,fr5,fr6,fr7,fr8,fr56,fr58,fr86,fr102,fr99,fr69,fr106,fr107,fr94,fr101],[15,126015,62199,311142,311142,60,3906705,2180160,60,170355,453495,64460,563756,46935,287280,44985,8955,136905,26865]⟩]
private theorem frk16:FQ.allOk 19 frc16=true:=by decide +kernel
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hK h.cz un ut yn ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hK un ut yn ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz un ut yn ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 un ut yn ezr erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz un ut yn ezr erz z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x0 z0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hK un ut yn ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.hv.1 ez kwz d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut yn ez kz z0x1 d0x1 d1x0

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hL h.q.he.2 h.q.hK h.b0 h.so h.cz un ut uv yn cm hg ie z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x1 d1x0
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x1 d0x2 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x0 z0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut yn cm hg ie z0x0 z0x1 d1x2 d2x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d0x0 d1x1 d2x2
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn ie gr z0x0 z0x1 d1x0 d1x1 d2x2
    ·rcases hf with d2x0|d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hL h.q.he.2 h.b0 h.so h.cz un ut uv yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn ie z0x0 z0x1 d1x0 d1x1 d2x0 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.he.2 h.b0 h.so h.cz un ut uv yn cm hg ie z0x2 d0x0 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hi h.b0 h.cz un ut av yn cm hg ie ef gr z0x0 z0x2 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hL h.q.hi h.cz un ut uv yn cm ie gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hL h.q.hi h.cz un ut uv yn cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ h.q.hL h.q.hi h.cz un ut uv yn cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn hg ie hs wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 8 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz un ut uv yn hg ie hs wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hK h.b0 h.so h.cz un ut yn ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hK h.b0 h.so h.cz un ut yn ie hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ h.q.hc h.q.hi h.q.ha h.q.hK h.b0 h.so h.cz un ut yn ie hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ h.q.hc h.q.hi h.q.hK h.b0 h.so h.cz un ut yn ie hs rv g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 0 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm ie hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 1 ζ h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so h.cz un ut yn cm ie hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 2 ζ h.q.ha h.q.hs h.b0 h.so h.cz re un ut yn cm ie hs rv lmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk16 3 ζ h.q.hi h.q.hs h.b0 h.so h.cz un ut yn cm ie hs rv lmu2 g0x0 y2 y d0x0 d1x0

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
    rcases step53 r (15) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz un ut yn ie hw g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 k (8) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 h.q.ha hg high.eq wax0 d2x0 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 18 ζ h.q.hc h.q.hL h.q.hi h.cz un ut yn g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 d0x1 d3x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (7) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d3x1 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hi ie hw high.eq g0x0 d3x0 d3x1 d4x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases step53 r (12) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 20 ζ h.q.hc h.b0 h.so h.cz un ut yn la high.eq g0x0 wax0 wax1 wax3 d0x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz un ut ay high.eq g0x0 wax0 wax1 wax3 d0x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 22 ζ h.q.hc h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 yn hg ie high.eq wax0 wax1 wax3 d0x3 d3x0 d3x1 d3x5
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (10) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (21) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 23 ζ h.q.hc h.q.hL h.cz un ut yn g0x0 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
     ·rcases step53 k (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 24 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz un ut ay ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz un ut yn g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 26 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d4x0 d4x1 d4x5
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 27 ζ h.q.hc h.q.he.1 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
      ·rcases step53 r (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 28 ζ h.q.hc h.q.ha h.cz h.pay.pole.1 ut yn high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 29 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d3x0
     ·rcases step53 k (13) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 30 ζ h.q.hc h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 31 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x1 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
      ·rcases step53 p (71) with d4x0|d4x0
       ·rcases step53 w (22) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 r (12) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d6x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 31 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d7x0
       ·rcases step53 r (11) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
        ·rcases step53 k (13) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
          ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d5x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x1 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 yn ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hc h.q.hL h.q.he.1 h.cz av yn ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hL h.q.ha h.cz h.pay.pole.1 ut yn cm high.eq g0x0 wax0 y7 d0x1 d1x0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq g0x0 wax0 y7 d0x1 d1x0 d2x1 d3x0
      ·rcases step53 k (17) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.cz h.pay.pole.1 ut yn hg high.eq eq7 y7 d0x1 d1x0 d2x2 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x1 d1x0 d2x1 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 ay ie lm high.eq d2x1 d3x0
       ·rcases step53 p (231) with d4x0|d4x0
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 1 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d2x3 d3x0 d4x0 d5x0
         ·rcases step53 r (12) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq g0x0 d5x0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.eq d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (6) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d7x0
        ·rcases step53 r (11) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d3x0 d5x0
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.hv.1 ie lm high.eq g0x0 wax0 d6x0 d7x0
           ·rcases splitGap53 h.q.hp (by decide) (5) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hc h.q.hL h.cz h.pay.pole.1 ut ay high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d2x2 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut ay hg high.eq eq7 y7 d0x1 d1x0 d2x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 yn ie high.eq high.w2 g0x0 wax0 y7 d0x1 d1x0 d1x1 d1x5
    ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hc h.q.hL h.q.hi h.cz un ut ay ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut yn ie lm la high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut yn ie la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz un ut yn ie lm la g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hL h.q.hi h.cz un ut ay ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut yn cm ie lm high.w2 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
