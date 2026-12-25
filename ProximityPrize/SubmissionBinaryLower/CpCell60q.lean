import ProximityPrize.SubmissionBinaryLower.CpTree60qPart2
import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 0)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 4)) (.mul 11 (.v 5))) (.mul 4 (.v 6))) (.v 7)) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 3 (.v 9)))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 10)) (.v 11))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 4))) (.mul 4 (.v 10))) (.mul 4 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.v 13)) (.v 15))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 12))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr11:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.v 5)) (.mul 2 (.v 6))) (.mul 24 (.v 8))) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 14))) (.mul 3 (.v 9))) (.neg (.k 1))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 8))) (.v 16))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 5)) (.v 6))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 8))) (.v 11))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 16)))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.v 5) (.v 9))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 6)) (.v 12))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 3) (.v 5)) (.v 13)) (.v 8)) (.v 14)) (.v 15))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.add (.v 0) (.mul 2 (.v 6)))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 17)) (.v 15)) (.v 16))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr26:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 1))) (.mul 6 (.v 2))) (.v 4)) (.mul 2 (.v 5))) (.mul 24 (.v 6))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 7))) (.neg (.k 1))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 11))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 6))) (.mul 3 (.v 11)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 5))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.add (.v 4) (.v 7))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 3) (.v 5)) (.v 12)) (.v 8)) (.v 13)) (.v 14))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.v 11))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 16)) (.v 14)) (.v 15))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 12)) (.v 13)) (.v 15))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 7))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr42:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 6)) (.v 14))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.k 1) (.v 12))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 8)) (.v 9))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 8))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 8)) (.v 15))
private noncomputable def fr50:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 1))) (.mul 6 (.v 2))) (.v 4)) (.mul 2 (.v 5))) (.mul 24 (.v 6))) (.mul 2 (.v 8))) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 3 (.v 7))) (.neg (.k 1))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 13))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 6))) (.v 9))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 6))) (.mul 3 (.v 13)))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 0) (.v 1)) (.v 4)) (.v 2)) (.v 5)) (.v 6))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 2)) (.v 3))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.mul 2 (.v 5))) (.v 7))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 6))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 16))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 15))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 18))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.v 15)) (.v 17))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 15))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr72:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 16))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 14)) (.v 13)) (.mul 4 (.v 15)))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 14))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 8))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 15))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 14))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 12)) (.v 11))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 6)) (.v 13))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 6))) (.v 18))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 18))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 17))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 6)) (.v 10))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 14))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 13))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 19))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 20)) (.v 13)) (.mul 4 (.v 21)))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 20))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 20)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 16))) (.v 19))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 22))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 21))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.v 15)) (.v 16)) (.v 17))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 1))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 0))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 18))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 19)) (.v 14)) (.mul 4 (.v 20)))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.add (.add (.mul 4 (.v 4)) (.v 17)) (.v 13))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 19)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 16))) (.v 18))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 21))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 20))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 14))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 0))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 16))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 15))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.k 2)) (.mul 2 (.v 0))) (.v 1)) (.v 2))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr120:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 15)) (.v 13)) (.mul 4 (.v 16)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 15)) (.mul 4 (.v 13))) (.v 17))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 17))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 4))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 6))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.neg (.v 19))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 18)) (.v 13)) (.mul 4 (.v 19)))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 18)) (.mul 4 (.v 13))) (.v 20))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 15))) (.v 17))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 20))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 9)) (.v 19))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.k 2)) (.v 1)) (.v 5)) (.mul 4 (.v 18)))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 18)) (.mul 4 (.v 12))) (.v 20))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr140:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 1))) (.mul 6 (.v 2))) (.v 4)) (.mul 2 (.v 5))) (.mul 24 (.v 6))) (.mul 2 (.v 8))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 7))) (.neg (.k 1))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 12))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 11) (.v 17)) (.v 15)) (.v 16))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 20))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 19)) (.v 12)) (.mul 4 (.v 20)))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 3) (.v 5)) (.v 14)) (.v 8)) (.v 15)) (.v 16))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 19))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 19))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 6))) (.mul 3 (.v 12)))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 11) (.v 18)) (.v 16)) (.v 17))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 18))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 19)) (.mul 4 (.v 12))) (.v 21))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 2)) (.v 0)) (.mul 2 (.v 4)))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 20)) (.v 12)) (.mul 4 (.v 21)))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.neg (.k 2)) (.v 0)) (.v 14)) (.v 15)) (.v 17))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.v 0) (.mul 2 (.v 4)))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.v 21)
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 20)) (.mul 4 (.v 12))) (.v 22))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 12))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 13))) (.v 19)) (.v 14))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 19))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 17))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 19)) (.v 13)) (.mul 4 (.v 20)))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 3) (.v 5)) (.v 15)) (.v 8)) (.v 16)) (.v 17))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.v 20)
private noncomputable def fr170:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 12)) (.v 18)) (.v 17))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.v 14)) (.v 16))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 16)) (.v 12)) (.mul 4 (.v 18)))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 16)) (.mul 4 (.v 12))) (.v 19))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 6)) (.v 16)) (.v 12))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.v 14)) (.v 17))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 17)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 17)) (.mul 4 (.v 12))) (.v 20))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.v 15)) (.v 18))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 17)) (.v 13)) (.mul 4 (.v 19)))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.mul 3 (.v 13)))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 2)) (.v 11)) (.mul 2 (.v 7))) (.v 18))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 17)) (.mul 4 (.v 13))) (.v 20))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.v 15)) (.v 18))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 19)) (.v 12)) (.mul 4 (.v 21)))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.mul 3 (.v 12)))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 19)) (.mul 4 (.v 12))) (.v 22))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.add (.sub (.v 13) (.v 14)) (.v 16))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 7))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 17)) (.v 15))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.v 17)) (.v 20))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.neg (.v 21))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 5)) (.v 6)) (.mul 2 (.v 8))) (.mul 2 (.v 15))) (.v 13))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 5)) (.v 6)) (.mul 2 (.v 8))) (.mul 2 (.v 15))) (.v 13))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 6)) (.v 20)) (.v 13))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.add (.sub (.v 14) (.v 15)) (.v 17))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 12)) (.v 18)) (.v 16))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.neg (.v 18))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 17)) (.v 12)) (.mul 4 (.v 18)))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 17))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 3)) (.v 6)) (.v 17)) (.v 12))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 16)) (.v 15))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 12))) (.v 19)) (.v 13))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.v 15)) (.v 17))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 6))) (.v 8)) (.v 14))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 4) (.v 6)) (.v 15)) (.v 10)) (.v 16)) (.v 17))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 19))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 20))
private noncomputable def fr212:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.v 5)) (.mul 2 (.v 6))) (.mul 24 (.v 8))) (.mul 2 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 3 (.v 9))) (.neg (.k 1))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 13)) (.v 18)) (.v 17))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr215:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 2)) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 10))) (.mul 2 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 6)) (.v 18)) (.v 12)) (.mul 4 (.v 19)))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 18))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 17)) (.v 16))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 8))) (.mul 2 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 16)) (.v 14))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 12)) (.mul 3 (.v 13))) (.v 15))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 15))) (.v 12))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 18)) (.v 16))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 14)) (.mul 3 (.v 15))) (.v 17))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 6))) (.v 19))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 3) (.v 5)) (.v 15)) (.v 9)) (.v 16)) (.v 17))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 20))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 21)))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 21))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.v 22)
private noncomputable def fr234:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 20)) (.mul 4 (.v 13))) (.v 23))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 9))) (.v 10)) (.mul 2 (.v 16))) (.v 19))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 23))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 22))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 11))
private noncomputable def fr239:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 1))) (.mul 6 (.v 2))) (.v 4)) (.mul 2 (.v 5))) (.mul 24 (.v 7))) (.mul 2 (.v 9))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 8))) (.neg (.k 1))
private noncomputable def fr240:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 13))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.add (.v 4) (.v 8))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 20))
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 3) (.v 5)) (.v 16)) (.v 9)) (.v 17)) (.v 18))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 21))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.mul 2 (.v 22)))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 9)) (.v 10)) (.mul 2 (.v 15)))
private noncomputable def fr249:FQ.R:=.le (.k 0) (.v 23)
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 21)) (.mul 4 (.v 14))) (.v 24))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 9))) (.v 10)) (.mul 2 (.v 17))) (.v 20))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 24))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 23))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 12)) (.v 19)) (.v 18))
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 14))
private noncomputable def fr256:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 2 (.v 19)))
private noncomputable def fr257:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 17))
private noncomputable def fr258:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 6)) (.mul 4 (.v 16))) (.v 19)) (.v 13))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 5)) (.mul 4 (.v 18)))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.neg (.v 22))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 7)) (.v 21)) (.v 14)) (.mul 4 (.v 22)))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 5)) (.v 7)) (.mul 2 (.v 9))) (.mul 2 (.v 17))) (.v 14))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 5)) (.v 7)) (.mul 2 (.v 9))) (.mul 2 (.v 17))) (.v 14))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 9)) (.v 10))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 21)) (.mul 4 (.v 14))) (.v 23))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 8))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 10))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 14))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 20))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 6))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.neg (.v 4)) (.v 7))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 3)) (.v 6)) (.mul 4 (.v 15))) (.v 18)) (.v 13))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 1))) (.v 3)) (.v 6))
private noncomputable def fr274:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 2)) (.mul 2 (.v 1))) (.v 8)) (.v 5))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 3)) (.v 4))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 0)) (.v 2)) (.mul 4 (.v 7))) (.v 8)) (.v 5))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 2)) (.v 14)) (.v 15)) (.v 17))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.neg (.v 20))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 19)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 14)) (.v 15)) (.v 17))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 12) (.v 18)) (.v 16)) (.v 17))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 15))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.neg (.v 23))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.sub (.v 20) (.v 21))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 22))
private noncomputable def fr288:FQ.R:=.le (.k 0) (.add (.add (.mul 2 (.v 5)) (.v 20)) (.v 14))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 12)))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 0)) (.mul 2 (.v 3))) (.mul 4 (.v 9))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 9))) (.v 10)) (.mul 2 (.v 17))) (.v 21))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 22))
private noncomputable def fr293:FQ.R:=.le (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 7 (.v 0)) (.mul 3 (.v 1))) (.mul 6 (.v 2))) (.v 4)) (.mul 2 (.v 5))) (.mul 24 (.v 7))) (.mul 2 (.v 9))) (.mul 2 (.v 11))) (.mul 2 (.v 13))) (.mul 3 (.v 8))) (.neg (.k 1))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 13)) (.v 20)) (.v 18))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 16)) (.v 17)) (.v 19))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 2 (.v 20)))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.add (.neg (.k 2)) (.v 3)) (.v 6)) (.mul 4 (.v 16))) (.v 20)) (.v 14))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 9))) (.mul 2 (.v 22)))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 18))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[4,30,5,5,16,8,11,16,38,16,16,8,6,36,16,2,9]⟩,⟨[fr34,fr35,fr21,fr10,fr36,fr37,fr25,fr26,fr38,fr27,fr28,fr39,fr40,fr31,fr41,fr33],[4,12,9,8,1,4,12,2,4,5,4,2,4,2,4,2]⟩,⟨[fr69,fr70,fr44,fr46,fr47,fr71,fr48,fr23,fr72,fr73,fr10,fr66,fr50,fr52,fr74,fr40,fr53],[30,12,10,14,18,30,9,12,30,30,12,5,5,46,15,15,44]⟩]
private theorem frk0:FQ.allOk 17 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27,fr28,fr29,fr30,fr31,fr32,fr33],[6,2,2,6,4,2,6,2,6,1,3,2,1,2,1,11,3]⟩,⟨[fr81,fr82,fr83,fr0,fr46,fr84,fr77,fr23,fr86,fr88,fr89,fr92,fr50,fr80,fr67,fr30,fr53,fr90,fr91,fr33],[3,12,3,16,4,12,2,7,12,12,4,35,2,4,6,4,28,12,0,6]⟩,⟨[fr42,fr121,fr122,fr123,fr43,fr46,fr124,fr77,fr125,fr73,fr10,fr89,fr126,fr127,fr50,fr80,fr53,fr54,fr33],[9,40,14,13,9,4,1,2,1,12,12,4,62,4,2,4,12,3,6]⟩]
private theorem frk1:FQ.allOk 18 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr42,fr43,fr44,fr45,fr46,fr47,fr48,fr49,fr50,fr51,fr52,fr30,fr40,fr53,fr54,fr33],[6,6,20,60,28,6,3,60,10,45,32,8,12,28,15,18]⟩,⟨[fr75,fr76,fr0,fr46,fr77,fr23,fr78,fr79,fr50,fr80,fr51,fr30,fr40,fr53,fr54,fr60,fr33],[3,21,10,4,2,1,12,4,2,4,6,4,3,16,3,28,3]⟩]
private theorem frk2:FQ.allOk 16 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr55,fr56,fr6,fr57,fr58,fr59],[1,1,1,1,1,1]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr60,fr61,fr62,fr46,fr63,fr48,fr23,fr64,fr65,fr22,fr66,fr50,fr51,fr52,fr67,fr40,fr53,fr54,fr68,fr33],[26,10,10,10,30,8,10,16,30,10,3,5,3,42,13,13,40,1,10,2]⟩,⟨[fr81,fr82,fr83,fr35,fr46,fr84,fr85,fr77,fr23,fr86,fr87,fr88,fr89,fr50,fr80,fr67,fr30,fr53,fr90,fr91,fr33],[3,12,3,1,4,12,4,2,3,12,4,12,4,2,4,6,4,12,12,0,6]⟩,⟨[fr171,fr21,fr22,fr46,fr84,fr85,fr172,fr87,fr88,fr140,fr141,fr52,fr74,fr30,fr53,fr150,fr173,fr33],[4,7,4,4,12,4,4,4,12,2,3,4,4,4,4,1,4,6]⟩,⟨[fr199,fr122,fr200,fr18,fr201,fr19,fr0,fr65,fr62,fr202,fr140,fr203,fr141,fr52,fr204,fr30,fr40,fr53,fr150],[10,0,4,2,4,2,2,6,4,4,1,2,3,2,1,3,3,6,1]⟩,⟨[fr129,fr18,fr19,fr0,fr63,fr228,fr65,fr6,fr92,fr140,fr203,fr52,fr204,fr30,fr53,fr90,fr163,fr33],[4,2,2,3,6,4,6,6,6,1,2,2,3,5,10,4,0,3]⟩,⟨[fr300,fr144,fr18,fr201,fr19,fr0,fr65,fr62,fr6,fr140,fr203,fr141,fr52,fr204,fr53,fr150,fr33],[6,3,2,4,2,2,6,4,2,1,2,3,2,1,6,1,3]⟩]
private theorem frk4:FQ.allOk 19 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr42,fr93,fr94,fr95,fr45,fr43,fr0,fr44,fr96,fr77,fr23,fr97,fr98,fr99,fr89,fr100,fr84,fr50,fr80,fr51,fr52,fr101,fr30,fr33],[3,24,6,6,24,3,16,4,12,2,1,24,12,24,27,24,24,4,4,42,27,12,14,12]⟩,⟨[fr81,fr93,fr155,fr146,fr95,fr156,fr157,fr72,fr83,fr158,fr159,fr160,fr151,fr98,fr99,fr161,fr84,fr140,fr52,fr149,fr30,fr40,fr53],[20,64,20,32,56,64,36,96,20,16,5,64,32,5,96,71,32,16,32,48,40,48,140]⟩,⟨[fr105,fr186,fr18,fr187,fr22,fr161,fr46,fr158,fr188,fr162,fr69,fr98,fr99,fr189,fr140,fr190,fr191,fr141,fr52,fr29,fr30,fr53,fr192],[16,5,3,4,5,5,5,4,5,16,2,5,24,5,4,12,3,3,8,12,7,25,5]⟩,⟨[fr193,fr122,fr93,fr146,fr194,fr195,fr62,fr46,fr47,fr158,fr96,fr48,fr160,fr60,fr98,fr99,fr161,fr196,fr197,fr50,fr198,fr52,fr149,fr40,fr53],[0,2,8,4,0,12,16,16,4,12,5,2,8,12,5,12,3,8,16,2,4,12,6,6,16]⟩,⟨[fr81,fr193,fr122,fr93,fr155,fr146,fr95,fr83,fr0,fr159,fr160,fr60,fr98,fr99,fr161,fr84,fr140,fr52,fr279,fr149,fr30,fr40,fr53,fr151],[4,4,0,8,4,4,4,4,2,1,8,4,1,12,7,4,2,4,8,6,2,6,16,4]⟩,⟨[fr280,fr122,fr105,fr146,fr147,fr72,fr0,fr298,fr169,fr153,fr299,fr110,fr111,fr148,fr140,fr218,fr141,fr52,fr233,fr219,fr40,fr116,fr91],[0,1,16,2,24,2,12,3,6,4,16,4,6,20,1,2,16,2,6,9,3,16,0]⟩]
private theorem frk5:FQ.allOk 23 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr102,fr103,fr104],[1,1,0]⟩,⟨[fr102,fr120,fr104],[1,1,1]⟩,⟨[fr102,fr120,fr104],[1,1,1]⟩,⟨[fr102,fr103,fr104],[1,1,0]⟩,⟨[fr102,fr103,fr104],[1,1,0]⟩,⟨[fr102,fr103,fr104],[1,1,0]⟩]
private theorem frk6:FQ.allOk 2 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr105,fr106,fr107,fr46,fr108,fr77,fr23,fr109,fr110,fr111,fr89,fr83,fr50,fr80,fr112,fr52,fr113,fr114,fr30,fr53,fr115,fr116,fr33],[11,3,1,6,3,2,2,11,3,12,30,1,2,4,9,26,14,6,9,17,10,0,6]⟩,⟨[fr81,fr145,fr146,fr72,fr83,fr0,fr62,fr153,fr151,fr110,fr111,fr89,fr126,fr140,fr141,fr52,fr149,fr150,fr33],[3,3,4,4,3,1,4,3,4,3,12,2,14,2,15,6,2,2,6]⟩,⟨[fr280,fr122,fr167,fr146,fr72,fr62,fr46,fr47,fr281,fr48,fr110,fr63,fr111,fr148,fr50,fr52,fr282,fr149,fr30,fr40,fr53,fr283],[4,0,4,4,12,12,8,4,1,2,1,8,12,3,2,12,8,6,2,6,16,4]⟩]
private theorem frk7:FQ.allOk 22 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr117,fr118,fr102,fr119],[1,1,1,2]⟩]
private theorem frk8:FQ.allOk 3 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr128,fr122,fr129,fr130,fr46,fr131,fr77,fr132,fr133,fr134,fr89,fr6,fr50,fr80,fr51,fr52,fr113,fr135,fr30,fr53,fr116,fr90,fr33],[2,0,6,2,2,2,1,6,2,6,12,2,1,2,6,10,6,3,5,6,6,0,3]⟩,⟨[fr18,fr19,fr136,fr22,fr137,fr138,fr133,fr134,fr139,fr127,fr140,fr141,fr52,fr119,fr29,fr30,fr40,fr142,fr33],[4,4,4,4,12,3,3,12,13,12,2,12,4,2,2,2,2,4,4]⟩,⟨[fr81,fr143,fr144,fr145,fr146,fr147,fr72,fr83,fr0,fr62,fr111,fr148,fr140,fr141,fr52,fr149,fr53,fr150,fr151,fr33],[1,14,7,1,6,10,6,1,5,6,18,11,3,8,6,3,18,3,6,9]⟩,⟨[fr42,fr129,fr130,fr43,fr0,fr46,fr131,fr77,fr23,fr132,fr133,fr134,fr152,fr92,fr50,fr80,fr51,fr135,fr30,fr116,fr90,fr33],[3,24,6,3,26,8,14,4,5,24,14,24,8,57,4,8,50,12,14,24,0,12]⟩,⟨[fr129,fr130,fr154,fr46,fr131,fr77,fr23,fr132,fr133,fr134,fr89,fr6,fr50,fr80,fr51,fr52,fr135,fr30,fr53,fr116,fr90,fr33],[12,3,13,4,3,2,1,12,3,12,27,32,2,4,9,23,6,10,16,12,0,6]⟩,⟨[fr143,fr144,fr105,fr18,fr147,fr157,fr19,fr0,fr22,fr162,fr142,fr111,fr148,fr140,fr52,fr29,fr53,fr90,fr163,fr33],[6,5,4,2,6,3,2,6,2,4,2,6,6,1,2,3,10,4,0,3]⟩,⟨[fr42,fr166,fr167,fr168,fr45,fr43,fr44,fr46,fr47,fr169,fr48,fr111,fr148,fr19,fr50,fr52,fr101,fr30,fr53,fr33],[7,30,1,30,30,7,10,8,6,26,3,30,1,1,5,22,15,11,38,15]⟩,⟨[fr42,fr166,fr167,fr168,fr45,fr43,fr46,fr47,fr169,fr48,fr111,fr148,fr19,fr50,fr170,fr52,fr101,fr30,fr53,fr33],[7,20,1,30,30,7,8,6,26,3,30,1,1,5,10,22,15,11,38,15]⟩,⟨[fr82,fr178,fr0,fr139,fr46,fr137,fr179,fr23,fr86,fr133,fr134,fr92,fr140,fr141,fr52,fr67,fr30,fr53,fr90,fr91,fr180,fr33],[4,1,4,2,2,2,1,1,4,1,6,9,1,3,2,3,3,8,2,0,2,3]⟩,⟨[fr82,fr181,fr182,fr183,fr139,fr137,fr184,fr48,fr86,fr133,fr134,fr50,fr51,fr52,fr67,fr30,fr40,fr53,fr185,fr33],[8,2,1,2,2,4,2,1,8,2,12,2,3,8,6,4,4,12,4,6]⟩,⟨[fr42,fr166,fr167,fr168,fr45,fr43,fr46,fr47,fr169,fr48,fr111,fr148,fr19,fr50,fr170,fr52,fr101,fr30,fr53,fr33],[7,20,1,30,30,7,8,6,26,3,30,1,1,5,10,22,15,11,38,15]⟩,⟨[fr207,fr143,fr208,fr209,fr210,fr45,fr43,fr0,fr1,fr2,fr3,fr211,fr148,fr212,fr213,fr214,fr215,fr14,fr16],[1,10,8,4,11,4,1,2,6,1,1,10,11,2,4,4,2,10,3]⟩,⟨[fr128,fr122,fr129,fr18,fr217,fr19,fr259,fr0,fr187,fr137,fr138,fr228,fr133,fr134,fr127,fr140,fr203,fr52,fr204,fr40,fr53],[0,4,48,8,73,8,16,8,12,24,9,48,9,24,25,4,8,8,28,12,36]⟩,⟨[fr268,fr93,fr229,fr43,fr0,fr264,fr169,fr235,fr269,fr6,fr83,fr270,fr239,fr170,fr271,fr241,fr242,fr30,fr267,fr115,fr90,fr243,fr272],[1,7,4,1,7,2,12,7,12,22,1,1,2,4,16,4,6,7,21,6,0,6,1]⟩,⟨[fr42,fr166,fr167,fr168,fr45,fr43,fr46,fr47,fr169,fr48,fr111,fr148,fr19,fr50,fr170,fr52,fr101,fr30,fr53,fr33],[7,20,1,30,30,7,8,6,26,3,30,1,1,5,10,22,15,11,38,15]⟩]
private theorem frk9:FQ.allOk 21 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr42,fr129,fr43,fr0,fr46,fr63,fr164,fr77,fr132,fr165,fr65,fr89,fr50,fr80,fr51,fr135,fr30,fr116,fr90,fr33],[10,12,3,2,4,12,7,2,12,7,12,4,2,4,14,6,4,12,0,6]⟩,⟨[fr171,fr174,fr61,fr0,fr62,fr46,fr175,fr172,fr165,fr65,fr176,fr140,fr52,fr74,fr30,fr40,fr53,fr150,fr121,fr177,fr33],[16,12,40,20,16,16,1,16,1,48,4,8,16,16,16,12,76,4,55,16,12]⟩,⟨[fr81,fr82,fr83,fr62,fr46,fr63,fr205,fr86,fr165,fr65,fr140,fr141,fr52,fr67,fr30,fr40,fr53,fr150,fr206,fr33],[10,8,1,8,8,24,9,8,9,24,4,24,8,8,6,2,4,2,8,10]⟩,⟨[fr81,fr216,fr146,fr217,fr72,fr83,fr0,fr134,fr139,fr126,fr140,fr218,fr141,fr52,fr219,fr53,fr150,fr33],[3,3,4,2,4,3,1,12,5,14,2,4,3,4,2,12,2,6]⟩,⟨[fr199,fr129,fr34,fr217,fr214,fr0,fr10,fr137,fr220,fr134,fr6,fr140,fr221,fr52,fr39,fr30,fr53,fr222,fr33],[18,12,6,18,2,9,4,18,12,18,18,3,6,6,9,15,30,4,9]⟩,⟨[fr129,fr34,fr217,fr214,fr0,fr10,fr137,fr220,fr134,fr6,fr140,fr221,fr52,fr39,fr30,fr53,fr222,fr199,fr33],[12,6,18,2,9,4,18,12,18,18,3,6,6,9,15,30,4,18,9]⟩,⟨[fr128,fr122,fr146,fr62,fr137,fr223,fr134,fr140,fr224,fr141,fr52,fr149,fr40,fr53,fr225,fr150,fr226,fr69],[0,1,2,2,6,2,6,1,2,1,2,1,3,6,2,1,14,0]⟩,⟨[fr17,fr129,fr18,fr19,fr20,fr63,fr227,fr228,fr165,fr65,fr6,fr140,fr203,fr52,fr204,fr30,fr53,fr90,fr163,fr33],[3,16,8,8,3,24,3,16,3,24,12,4,8,8,12,14,28,16,0,12]⟩]
private theorem frk10:FQ.allOk 20 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr93,fr229,fr230,fr231,fr45,fr232,fr35,fr233,fr234,fr235,fr236,fr237,fr238,fr6,fr239,fr170,fr240,fr241,fr242,fr30,fr115,fr90,fr243],[8,4,5,6,4,12,12,12,5,8,5,12,7,12,2,4,20,11,6,10,8,0,6]⟩,⟨[fr260,fr122,fr244,fr261,fr245,fr71,fr262,fr263,fr35,fr264,fr265,fr251,fr236,fr237,fr232,fr190,fr239,fr254,fr19,fr241,fr256,fr30,fr266,fr267,fr257,fr116,fr258],[48,0,28,18,8,56,0,18,12,12,9,28,9,24,9,12,4,8,12,8,12,14,12,28,4,0,12]⟩,⟨[fr284,fr285,fr122,fr286,fr245,fr287,fr10,fr288,fr289,fr148,fr35,fr264,fr249,fr290,fr291,fr253,fr292,fr43,fr293,fr294,fr241,fr295,fr296,fr266,fr267,fr297],[1,0,10,16,20,25,1,17,9,8,11,12,60,9,16,60,25,24,10,20,56,8,30,30,88,7]⟩]
private theorem frk11:FQ.allOk 24 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr244,fr245,fr246,fr247,fr71,fr10,fr248,fr249,fr250,fr251,fr252,fr253,fr6,fr190,fr233,fr239,fr254,fr255,fr19,fr241,fr256,fr30,fr257,fr116,fr243,fr258],[10,2,1,3,26,24,12,6,1,10,1,6,18,13,6,1,2,4,6,2,3,11,16,0,3,6]⟩]
private theorem frk12:FQ.allOk 25 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr273,fr274,fr275,fr276,fr277,fr118,fr6,fr278],[1,1,1,4,1,1,1,1]⟩]
private theorem frk13:FQ.allOk 9 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
section
set_option maxRecDepth 11000
set_option maxHeartbeats 25300000 in
theorem tree_q {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE:ℤ}
 (L:0≤ i)
 (V:0≤ b)
 (E5:0≤ i-b)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (d4:0≤ -H+e)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (h9:0≤ y)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (k1:0≤ s)
 (a1:0≤ zd)
 (G:0≤ yy)
 (b6:0≤ -g∨0≤ -yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (b0:0≤ i+R-g+P∨0≤ 2+2*a-2*o+2*i+4*R-m-2*y+4*P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a6:0≤ a+3*i-π₀∨0≤ 4*i-e+4*m-π₀∨0≤ 2*a-2*o+2*i+2*m-π₀-y)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (K:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (t:0≤ -2*l+4*i+3*m)
 (m9:0≤ 2*a+2*i+4*R-m∨0≤ a-o+i+2*R-2*g+m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (S:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (u:0≤ -e∨0≤ -g∧0≤ -y∨0≤ -1+g∧0≤ -1+y)
 (B:0≤ -e∨0≤ -g₁∧0≤ 2*d-o∨0≤ -1+g₁∧0≤ -1-2*d+o)
 (c5:0≤ a-i+e-m∨0≤ -2-a+i-e+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (N:0≤ -s∨0≤ -4*s+π₀-4*zd∨0≤ -4*s+2*d-o-4*T)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a4:0≤ k-2*a-4*R+4*H∨0≤ k+l-o+4*H-2*g)
 (b1:0≤ -k+2*a+4*R-4*H+2*xr)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (b4:0≤ -a+o-2*R+T+2*g-uu)
 (E:0≤ a-o-yy+R-g+zz)
 (g2:0≤ -a+o+yy-R+g-zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (b9:0≤ -xr+yr∨0≤ yr)
 (a3:0≤ -xr∨0≤ -yr)
 (b7:0≤ uu-zz∨0≤ -yr+uu)
 (f0:0≤ -uu+zz∨0≤ -yr+zz)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (f6:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (g3:0≤ 1+w+xr∨0≤ 1+w+yr-zz)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (k4:0≤ rA)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (e5:0≤ rB)
 (W:0≤ 1-rB)
 (e6:0≤ rC)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (h5:0≤ rD)
 (d1:0≤ 1-rD)
 (b5:0≤ w+xr+rD∨0≤ w+yr-zz+rC)
 (V3:0≤ rE)
 (V2:0≤ 1-rE)
 (J:0≤ -k∨0≤ -2+k)
 (g0:0≤ -xr-rB∨0≤ -2+xr+rB)
 (v8:0≤ -xr+rB∨0≤ -2+xr-rB)
 (g7:0≤ -yr-rD∨0≤ -2+yr+rD)
 (J7:0≤ -2-l+o∨0≤ l-o)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (d5:0≤ -a-z∨0≤ -2+a+z)
 (k5:0≤ -k+xr-rB∨0≤ -2+k-xr+rB)
 (l6:0≤ -k-2*z-2*rB∨0≤ -4+k+2*z+2*rB)
 (c7:0≤ -1-d∨0≤ d)
 (p1:0≤ -o∨0≤ -1+o)
 (g8:0≤ -1-R∨0≤ R)
 (B7:0≤ -yr∨0≤ -1+yr)
 (f4:0≤ -P∨0≤ -1+P)
 (K1:0≤ -l+o∨0≤ -2+l-o)
 (a2:0≤ -R+T∨0≤ -2+R-T)
 (e3:0≤ -d-P∨0≤ -2+d+P)
 (s2:0≤ -2-xr-uu+rA∨0≤ xr+uu-rA)
 (f5:0≤ -d∨0≤ -1+d)
 (h4:0≤ -z∨0≤ -1+z)
 (d6:0≤ -i∨0≤ -1+i)
 (k2:0≤ -e∨0≤ -1+e)
 (x7:0≤ -2+2*P∨0≤ -2*P)
 (f7:0≤ d-P∨0≤ -2-d+P)
 (E7:0≤ -2-d+P∨0≤ d-P)
 (e1:0≤ -2-yy+g-rC∨0≤ yy-g+rC)
 (e9:0≤ -yy-g-rC∨0≤ -2+yy+g+rC)
 (t0:0≤ -1-o∨0≤ o)
 (d0:0≤ -g∨0≤ -1+g)
 (e4:0≤ -1+yy-uu∨0≤ -yy+uu)
 (j1:0≤ -1-2*H-uu∨0≤ 2*H+uu)
 (f9:0≤ -yy+g-rC∨0≤ -2+yy-g+rC)
 (L2:0≤ -uu-rA-rB∨0≤ -2+uu+rA+rB)
 (m0:0≤ -2-yr+rD∨0≤ yr-rD)
 (g5:0≤ -4-k+2*a+2*rB∨0≤ k-2*a-2*rB)
 (c9:0≤ -2-R+T∨0≤ R-T)
 (l0:0≤ -k+R-T∨0≤ -2+k-R+T)
 (L4:0≤ -k-a+z∨0≤ -2+k+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (y0:0≤ yr-P∨0≤ -1-yr+P)
 (L7:0≤ -1-d-g∨0≤ d+g)
 (L9:0≤ k-2*P∨0≤ -2-k+2*P)
 (p3:0≤ -k-2*P∨0≤ -2+k+2*P)
 (M0:0≤ -2-k+d+P∨0≤ k-d-P)
 (z7:0≤ -k-d-P∨0≤ -2+k+d+P)
 (f1:0≤ -2-uu+rA-rB∨0≤ uu-rA+rB)
 (g6:0≤ 3*d-P∨0≤ -2-3*d+P)
 (h0:0≤ -2+xr-uu+rA∨0≤ -xr+uu-rA)
 (j7:0≤ -2-xr+uu+rA∨0≤ xr-uu-rA)
 (k6:0≤ -2-yr-rD∨0≤ yr+rD)
 (e0:0≤ -2-xr+rB∨0≤ xr-rB)
 (j8:0≤ -2-xr-rB∨0≤ xr+rB)
 (F4:0≤ -s+4*i∨0≤ -1+s-4*i)
 (M6:0≤ -l-o+2*i∨0≤ -2+l+o-2*i)
 (p9:0≤ -R∨0≤ -1+R)
 (s4:0≤ -yy-3*g-rC∨0≤ -2+yy+3*g+rC)
 (N2:0≤ -2*d-yy+g-rC∨0≤ -2+2*d+yy-g+rC)
 (y2:0≤ 2*k-d-P∨0≤ -2-2*k+d+P)
 (u6:0≤ -k+xr+rB∨0≤ -2+k-xr-rB)
 (F5:0≤ xr-uu-rA∨0≤ -2-xr+uu+rA)
 (C8:0≤ -xr+uu-rA∨0≤ -2+xr-uu+rA)
 (N6:0≤ -a+z-2*P∨0≤ -2+a-z+2*P)
 (t6:0≤ -k-2*a-2*rB∨0≤ -4+k+2*a+2*rB)
 (F7:0≤ -a+z-2*T∨0≤ -2+a-z+2*T)
 (r4:0≤ -k+2*z-2*rB∨0≤ -4+k-2*z+2*rB)
 (F8:0≤ -4-k-2*z+2*rB∨0≤ k+2*z-2*rB)
 (u8:0≤ -4-k+2*z+2*rB∨0≤ k-2*z-2*rB)
 (u9:0≤ -9*d-P∨0≤ -2+9*d+P)
 (w6:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (p4:0≤ -1-w∨0≤ w)
 (v0:0≤ -a+z-2*R∨0≤ -2+a-z+2*R)
 (w7:0≤ -2-a-z-2*xr∨0≤ a+z+2*xr)
 (l4:0≤ -2-uu-rA+rB∨0≤ uu+rA-rB)
 (k9:0≤ -uu∨0≤ -1+uu)
 (r6:0≤ -2-l-o+6*i∨0≤ l+o-6*i)
 (G1:0≤ -2-l-o+4*e∨0≤ l+o-4*e)
 (D0:0≤ -k+l+o-6*i∨0≤ -2+k-l-o+6*i)
 (P8:0≤ -rA∨0≤ -1+rA)
 (q7:0≤ m-P∨0≤ -1-m+P)
 (G5:0≤ -2-R+T+4*P∨0≤ R-T-4*P)
 (G8:0≤ -2-k+xr+rB∨0≤ k-xr-rB)
 (e8:0≤ -H∨0≤ -1+H)
 (G9:0≤ -rB∨0≤ -1+rB)
 (r8:0≤ -H-yr∨0≤ -1+H+yr)
 (r9:0≤ -H-g∨0≤ -1+H+g)
 (g9:0≤ -1-H-uu∨0≤ H+uu)
 (D3:0≤ -1-b-uu∨0≤ b+uu)
 (n6:0≤ -1-m-uu∨0≤ m+uu)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (j9:0≤ 2*d-o∨0≤ -1-2*d+o)
 (k3:0≤ -2-4*i-R-T∨0≤ 4*i+R+T)
 (q2:0≤ -m∨0≤ -1+m)
 (H6:0≤ i-P∨0≤ -1-i+P)
 (k0:0≤ -2-k∨0≤ k)
 (h6:0≤ -4-k-2*z-2*rB∨0≤ k+2*z+2*rB)
 (y9:0≤ -a-3*z∨0≤ -2+a+3*z)
 (p5:0≤ -a+5*z∨0≤ -2+a-5*z)
 (R8:0≤ -1+k-d∨0≤ -k+d)
 (A8:0≤ -2+k-2*d∨0≤ -k+2*d)
 (S0:0≤ -1+2*k-d∨0≤ -2*k+d)
 (S2:0≤ -1-d+b∨0≤ d-b)
 (r0:0≤ -1-d+H∨0≤ d-H)
 (I2:0≤ -d-2*o-P∨0≤ -2+d+2*o+P)
 (D6:0≤ -a+3*z∨0≤ -2+a-3*z)
 (S3:0≤ -a+7*z∨0≤ -2+a-7*z)
 (S6:0≤ -k-2*o-2*R-2*rA∨0≤ -4+k+2*o+2*R+2*rA)
 (l8:0≤ -4-k-2*o-2*R+2*rA∨0≤ k+2*o+2*R-2*rA)
 (r1:0≤ -k-2*o+2*R-2*rA∨0≤ -4+k+2*o-2*R+2*rA)
 (p7:0≤ -4-k+2*o-2*R+2*rA∨0≤ k-2*o+2*R-2*rA)
 (I8:0≤ -4-k+2*z-2*rB∨0≤ k-2*z+2*rB)
 (T5:0≤ -H-P∨0≤ -1+H+P)
 (k7:0≤ -i+P∨0≤ -1+i-P)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (v6:0≤ -k-i∨0≤ -1+k+i)
 (h7:0≤ -d-i∨0≤ -1+d+i)
 (B3:0≤ -d-e∨0≤ -1+d+e)
 (D9:0≤ -H+y∨0≤ -1+H-y)
 (l9:0≤ -2+yy+g-rC∨0≤ -yy-g+rC)
 (U7:0≤ -2+4*o-xr+rB∨0≤ -4*o+xr-rB)
 (E1:0≤ -2-3*yr+rD∨0≤ 3*yr-rD)
 (U8:0≤ -uu+rA-rB∨0≤ -2+uu-rA+rB)
 (x6:0≤ -R-e∨0≤ -1+R+e)
 (B5:0≤ -a+z+2*H∨0≤ -2+a-z-2*H)
 (E2:0≤ -a-z+2*H∨0≤ -2+a+z-2*H)
 (j6:0≤ -2-k+xr-rB∨0≤ k-xr+rB)
 (E4:0≤ a-i∨0≤ -1-a+i)
 (m3:0≤ -w-rA∨0≤ -1+w+rA)
 (q4:0≤ -m+rC∨0≤ -1+m-rC)
 (J4:0≤ -R+w∨0≤ -1+R-w)
 (M2:0≤ z-P∨0≤ -1-z+P)
 (z3:0≤ b-P∨0≤ -1-b+P)
 (g1:0≤ -i+H∨0≤ -1+i-H)
 (F3:0≤ -2-k-2*d∨0≤ k+2*d)
 (A1:0≤ -1-d-2*g∨0≤ d+2*g)
 (N4:0≤ -z-i∨0≤ -1+z+i)
 (E6:0≤ yr-uu∨0≤ -1-yr+uu)
 (K3:0≤ -xr-uu+rA∨0≤ -2+xr+uu-rA)
 (t1:0≤ -2-R+T+2*g∨0≤ R-T-2*g)
 (h2:0≤ -a+o∨0≤ -1+a-o)
 (K9:0≤ -1-R-g₁∨0≤ R+g₁)
 (m4:0≤ -a+2*o+z∨0≤ -2+a-2*o-z)
 (M3:0≤ d-o∨0≤ -1-d+o)
 (C6:0≤ -2-k-a+z∨0≤ k+a-z)
 (A0:0≤ -m-y∨0≤ -1+m+y)
 (N9:0≤ -1-d+rB∨0≤ d-rB)
 (y4:0≤ -4-k+2*z-6*rB∨0≤ k-2*z+6*rB)
 (P3:0≤ -4-k-2*o+2*T+2*rA∨0≤ k+2*o-2*T-2*rA)
 (F9:0≤ -4-k-14*o+2*T+2*rA∨0≤ k+14*o-2*T-2*rA)
 (P5:0≤ yy-g-rC∨0≤ -2-yy+g+rC)
 (s6:0≤ 2*a-2*z-2*i∨0≤ -2-2*a+2*z+2*i)
 (A5:0≤ -H-2*m∨0≤ -1+H+2*m)
 (n7:0≤ -i+2*P∨0≤ -1+i-2*P)
 (q9:0≤ -4-k-2*o+2*R+2*rA∨0≤ k+2*o-2*R-2*rA)
 (n2:0≤ -k+2*o+2*R-2*rA∨0≤ -4+k-2*o-2*R+2*rA)
 (t8:0≤ -i-P∨0≤ -1+i+P)
 (H7:0≤ -2-k-2*H∨0≤ k+2*H)
 (l1:0≤ -1+yr-uu∨0≤ -yr+uu)
 (j5:0≤ -2-l-o-2*R∨0≤ l+o+2*R)
 (R7:0≤ -2-l-o-R-T∨0≤ l+o+R+T)
 (s0:0≤ -2-yr+2*P+rD∨0≤ yr-2*P-rD)
 (R9:0≤ -k-2*z+6*rB∨0≤ -4+k+2*z-6*rB)
 (I4:0≤ -a+z+2*g₁∨0≤ -2+a-z-2*g₁)
 (B0:0≤ -4-2*k∨0≤ 2*k)
 (v5:0≤ -2-2*o-xr+rB∨0≤ 2*o+xr-rB)
 (n9:0≤ -i-g∨0≤ -1+i+g)
 (h1:0≤ -d-g∨0≤ -1+d+g)
 (f2:0≤ -d+y∨0≤ -1+d-y)
 (I6:0≤ -k-2*o-2*R+2*rA∨0≤ -4+k+2*o+2*R-2*rA)
 (x5:0≤ -xr-2*rA+rB∨0≤ -2+xr+2*rA-rB)
 (s1:0≤ -4-k+2*l+2*T+2*rA∨0≤ k-2*l-2*T-2*rA)
 (I7:0≤ -2-d+4*i-P∨0≤ d-4*i+P)
 (u0:0≤ -2+2*i-xr+rB∨0≤ -2*i+xr-rB)
 (B2:0≤ -1-e+rB∨0≤ e-rB)
 (s8:0≤ -1-T-m∨0≤ T+m)
 (I9:0≤ -4-3*k+2*o+2*R+2*rA∨0≤ 3*k-2*o-2*R-2*rA)
 (U2:0≤ -xr-3*yr+rC-rE∨0≤ -2+xr+3*yr-rC+rE)
 (J0:0≤ -4-k-6*o-2*R+2*rA∨0≤ k+6*o+2*R-2*rA)
 (U5:0≤ -d+g₁∨0≤ -1+d-g₁)
 (s9:0≤ -1-i-w∨0≤ i+w)
 (J1:0≤ -1-i+rA∨0≤ i-rA)
 (y1:0≤ -2*T-xr-rB∨0≤ -2+2*T+xr+rB)
 (D1:0≤ -2*R-xr+rB∨0≤ -2+2*R+xr-rB)
 (B6:0≤ -k+2*o-2*T-2*rA∨0≤ -4+k-2*o+2*T+2*rA)
 (J5:0≤ -k-2*o+2*T-2*rA∨0≤ -4+k+2*o-2*T+2*rA)
 (u7:0≤ -m+xr∨0≤ -1+m-xr)
 (v1:0≤ -yr+2*uu+rD∨0≤ -2+yr-2*uu-rD)
 (f8:0≤ -k-4*H-yr-rD∨0≤ -2+k+4*H+yr+rD)
 (J6:0≤ -1-R-xr∨0≤ R+xr)
 (f3:0≤ -2-3*yy+g-rC∨0≤ 3*yy-g+rC)
 (k8:0≤ -d+2*R-P∨0≤ -2+d-2*R+P)
 (p2:0≤ -1-m-zz∨0≤ m+zz)
 (K2:0≤ -b-g∨0≤ -1+b+g)
 (j4:0≤ -g₁∨0≤ -1+g₁)
 (K7:0≤ -k+2*o-2*R+2*rA∨0≤ -4+k-2*o+2*R-2*rA)
 (u3:0≤ -2*s-xr-rB∨0≤ -2+2*s+xr+rB)
 (F0:0≤ -2-k-yy+g-rC∨0≤ k+yy-g+rC)
 (w0:0≤ -2-yy+g+rC∨0≤ yy-g-rC)
 (F1:0≤ -g-y∨0≤ -1+g+y)
 (t4:0≤ 2*g₁-P∨0≤ -1-2*g₁+P)
 (w3:0≤ 3*yy-g-rC∨0≤ -2-3*yy+g+rC)
 (s3:0≤ -k-g∨0≤ -1+k+g)
 (z8:0≤ -1-d+3*R∨0≤ d-3*R)
 (w4:0≤ -R-P∨0≤ -1+R+P)
 (z9:0≤ -d-2*T-P∨0≤ -2+d+2*T+P)
 (M7:0≤ -k-2*a+4*o-2*rB∨0≤ -4+k+2*a-4*o+2*rB)
 (M9:0≤ -2*yy-xr-rB∨0≤ -2+2*yy+xr+rB)
 (N1:0≤ -2-R+7*T∨0≤ R-7*T)
 (C7:0≤ -1-R-yr∨0≤ R+yr)
 (q0:0≤ k-yy-g-rC∨0≤ -2-k+yy+g+rC)
 (F6:0≤ -k+2*z+4*g-2*rB∨0≤ -4+k-2*z-4*g+2*rB)
 (P0:0≤ -yy-g+2*P-rC∨0≤ -2+yy+g-2*P+rC)
 (t7:0≤ -g+g₁∨0≤ -1+g-g₁)
 (n0:0≤ -o-g₁∨0≤ -1+o+g₁)
 (A3:0≤ yy-P∨0≤ -1-yy+P)
 (q1:0≤ -2-R+T+2*g₁∨0≤ R-T-2*g₁)
 (P9:0≤ 1-g∨0≤ -2+g)
 (Q0:0≤ yr-zz∨0≤ -1-yr+zz)
 (D2:0≤ -s+i∨0≤ -1+s-i)
 (j3:0≤ -a+z+2*m∨0≤ -2+a-z-2*m)
 (Q6:0≤ k+2*o+2*R+2*rA∨0≤ -4-k-2*o-2*R-2*rA)
 (R0:0≤ -4-k+2*o-4*i-2*R+2*rA∨0≤ k-2*o+4*i+2*R-2*rA)
 (A7:0≤ -2-l-d+o+P∨0≤ l+d-o-P)
 (x3:0≤ -2-l-2*s+o∨0≤ l+2*s-o)
 (l7:0≤ -1-o-g₁∨0≤ o+g₁)
 (h8:0≤ -k-2*a+4*xr-2*rB∨0≤ -4+k+2*a-4*xr+2*rB)
 (I3:0≤ -o-i∨0≤ -1+o+i)
 (I5:0≤ -1-s+y∨0≤ s-y)
 (T0:0≤ -4-k+10*o+2*T+2*rA∨0≤ k-10*o-2*T-2*rA)
 (T4:0≤ -1-s-R∨0≤ s+R)
 (l2:0≤ -1-s-T∨0≤ s+T)
 (B4:0≤ -1-a+i∨0≤ a-i)
 (T9:0≤ -k-4*s-2*o-2*T-2*rA∨0≤ -4+k+4*s+2*o+2*T+2*rA)
 (U0:0≤ -k-4*s-2*o-2*R-2*rA∨0≤ -4+k+4*s+2*o+2*R+2*rA)
 (U3:0≤ -4-k+4*d-2*o-2*T-2*rA∨0≤ k-4*d+2*o+2*T+2*rA)
 (V0:0≤ -k-2*i+R-T∨0≤ -2+k+2*i-R+T)
 (K5:0≤ -1+o-H∨0≤ -o+H)
 (l5:0≤ -4-k-2*z-2*xr∨0≤ k+2*z+2*xr)
 (w9:0≤ -l+o-2*H∨0≤ -2+l-o+2*H)
 (L0:0≤ -s+2*m∨0≤ -1+s-2*m)
 (t2:0≤ -2-yy+g-2*y-rC∨0≤ yy-g+2*y+rC)
 (x9:0≤ -H+P∨0≤ -1+H-P)
 (z6:0≤ 1-s-rC∨0≤ -2+s+rC)
 (C4:0≤ -1-d-yy∨0≤ d+yy)
 (t5:0≤ -2-k-d+2*o-P∨0≤ k+d-2*o+P)
 (y3:0≤ -4-k+14*o+2*T+2*rA∨0≤ k-14*o-2*T-2*rA)
 (N5:0≤ -4-3*k+2*o+2*T+2*rA∨0≤ 3*k-2*o-2*T-2*rA)
 (r5:0≤ -z-yy∨0≤ -1+z+yy)
 (n1:0≤ -R-xr∨0≤ -1+R+xr)
 (r7:0≤ -2-R+T+4*m∨0≤ R-T-4*m)
 (v2:0≤ -d+4*i-xr-P-rB∨0≤ -2+d-4*i+xr+P+rB)
 (H0:0≤ -z-g₁∨0≤ -1+z+g₁)
 (D4:0≤ -4-k+2*o+2*T+8*g₁+2*rA∨0≤ k-2*o-2*T-8*g₁-2*rA)
 (R3:0≤ -4-k+12*d-2*o+2*R+2*rA∨0≤ k-12*d+2*o-2*R-2*rA)
 (R6:0≤ -4-5*k+2*o+2*T+2*rA∨0≤ 5*k-2*o-2*T-2*rA)
 (I1:0≤ -2-l+o+4*e∨0≤ l-o-4*e)
 (n8:0≤ g-e∨0≤ -1-g+e)
 (p6:0≤ -i+2*g∨0≤ -1+i-2*g)
 (S4:0≤ -2-xr-2*P-rB∨0≤ xr+2*P+rB)
 (x4:0≤ -k-2*a+2*rB∨0≤ -4+k+2*a-2*rB)
 (m7:0≤ yy+g-rC∨0≤ -2-yy-g+rC)
 (z2:0≤ 3*yy+g-rC∨0≤ -2-3*yy-g+rC)
 (B1:0≤ -3*uu-rA-rB∨0≤ -2+3*uu+rA+rB)
 (T1:0≤ -k-2*s-yy-g-rC∨0≤ -2+k+2*s+yy+g+rC)
 (T3:0≤ -1+i-rB∨0≤ -i+rB)
 (U9:0≤ -1-l+d∨0≤ l-d)
 (u1:0≤ -2-k-l+2*a-o∨0≤ k+l-2*a+o)
 (p0:0≤ -R-g₁∨0≤ -1+R+g₁)
 (K8:0≤ -4-k+8*s+2*o+2*R+2*rA∨0≤ k-8*s-2*o-2*R-2*rA)
 (K0:0≤ -1-H-w∨0≤ H+w)
 (J9:0≤ -2-yy-g+2*y-rC∨0≤ yy+g-2*y+rC)
 (v9:0≤ -w-rC∨0≤ -1+w+rC)
 (C1:0≤ -o-3*P∨0≤ -1+o+3*P)
 (q5:0≤ -2+a+d+z+P∨0≤ -a-d-z-P)
 (z5:0≤ -2-l-o-2*H∨0≤ l+o+2*H)
 (M4:0≤ -1-zz+2*rC∨0≤ zz-2*rC)
 (q6:0≤ -2+k-2*zz∨0≤ -k+2*zz)
 (v3:0≤ -yy+g-2*e-rC∨0≤ -2+yy-g+2*e+rC)
 (y6:0≤ -xr+uu+rA∨0≤ -2+xr-uu-rA)
 (Q2:0≤ -2-2*o-yr-rD∨0≤ 2*o+yr+rD)
 (G4:0≤ -2-4*d-yr-rD∨0≤ 4*d+yr+rD)
 (G7:0≤ 2*k-xr-rB∨0≤ -2-2*k+xr+rB)
 (Q4:0≤ -k+2*o+2*R+2*rA∨0≤ -4+k-2*o-2*R-2*rA)
 (y7:0≤ -2-k+xr-uu+rA∨0≤ k-xr+uu-rA)
 (H2:0≤ -R+T+2*g∨0≤ -2+R-T-2*g)
 (R1:0≤ -R+T+2*y∨0≤ -2+R-T-2*y)
 (H4:0≤ -2-l+o+4*y∨0≤ l-o-4*y)
 (l3:0≤ -1-i+rB∨0≤ i-rB)
 (m6:0≤ -2+2*i-yy+g-rC∨0≤ -2*i+yy-g+rC)
 (z1:0≤ -a-z-4*yy-yr-rD∨0≤ -2+a+z+4*yy+yr+rD)
 (t9:0≤ -1-g+m∨0≤ g-m)
 (D7:0≤ -1-i+rC∨0≤ i-rC)
 (S8:0≤ -k-2*l-4*o-2*T+2*rA∨0≤ -4+k+2*l+4*o+2*T-2*rA)
 (S9:0≤ k+2*z+2*xr∨0≤ -4-k-2*z-2*xr)
 (T7:0≤ -1+H-zz∨0≤ -H+zz)
 (T8:0≤ -k-2*a+4*o-2*xr∨0≤ -4+k+2*a-4*o+2*xr)
 (U1:0≤ -2*k-2*T∨0≤ -2+2*k+2*T)
 (J3:0≤ yr-g₁∨0≤ -1-yr+g₁)
 (L1:0≤ -4+k-2*o-2*R-2*rA∨0≤ -k+2*o+2*R+2*rA)
 (m5:0≤ -2-l+o+4*P∨0≤ l-o-4*P)
 (G0:0≤ -2-d+R-T-P∨0≤ d-R+T+P)
 (J8:0≤ -k-2*o-4*i-2*R-2*rA∨0≤ -4+k+2*o+4*i+2*R+2*rA)
 (B8:0≤ -2-k-xr-3*rB∨0≤ k+xr+3*rB)
 (u2:0≤ 2*d-rA∨0≤ -1-2*d+rA)
 (m8:0≤ -d+H∨0≤ -1+d-H)
 (r3:0≤ -1-i+y∨0≤ i-y)
 (K4:0≤ -1-i+e∨0≤ i-e)
 (K6:0≤ -k-2*o+xr+rB∨0≤ -2+k+2*o-xr-rB)
 (E9:0≤ z-g∨0≤ -1-z+g)
 (t3:0≤ -1-2*d-R∨0≤ 2*d+R)
 (P1:0≤ -i-2*P∨0≤ -1+i+2*P)
 (n5:0≤ -i-2*g∨0≤ -1+i+2*g)
 (x0:0≤ 2*d-R+T∨0≤ -2-2*d+R-T)
 (R2:0≤ -l+o-yr+2*zz-rD∨0≤ -2+l-o+yr-2*zz+rD)
 (D5:0≤ -1+a-w∨0≤ -a+w)
 (q3:0≤ -xr+2*P-rB∨0≤ -2+xr-2*P+rB)
 (H8:0≤ -4-k+2*a+8*P+2*rB∨0≤ k-2*a-8*P-2*rB)
 (H9:0≤ -k-10*a-2*rB∨0≤ -4+k+10*a+2*rB)
 (z0:0≤ -2+2*i-uu-rA+rB∨0≤ -2*i+uu+rA-rB)
 (n3:0≤ uu-g₁∨0≤ -1-uu+g₁)
 (p8:0≤ -2*k-g₁∨0≤ -1+2*k+g₁)
 (N8:0≤ 2*o-yy+g-rC∨0≤ -2-2*o+yy-g+rC)
 (P4:0≤ -1-3*i-R∨0≤ 3*i+R)
 (v7:0≤ -1-H+g∨0≤ H-g)
 (y8:0≤ -2-k+xr+uu+rA∨0≤ k-xr-uu-rA)
 (B9:0≤ -yy-g-xr+3*yr-rE∨0≤ -2+yy+g+xr-3*yr+rE)
 (E8:0≤ -k+2*a+2*rB∨0≤ -4+k-2*a-2*rB)
 (C0:0≤ -k+xr-3*uu-rA∨0≤ -2+k-xr+3*uu+rA)
 (x8:0≤ -k-2*i+xr-rB∨0≤ -2+k+2*i-xr+rB)
 (L3:0≤ -i-uu∨0≤ -1+i+uu)
 (w2:0≤ -1+g-g₁∨0≤ -g+g₁)
 (s5:0≤ -1+k-m∨0≤ -k+m)
 (C5:0≤ -1+s-m∨0≤ -s+m)
 (M5:0≤ -k+2*zz∨0≤ -2+k-2*zz)
 (j2:0≤ -k+6*z+2*rB∨0≤ -4+k-6*z-2*rB)
 (m1:0≤ -2+a-2*o-z∨0≤ -a+2*o+z)
 (N0:0≤ -2-xr+4*g₁-rB∨0≤ xr-4*g₁+rB)
 (u5:0≤ -2-d-2*R-P∨0≤ d+2*R+P)
 (N7:0≤ -k+xr-2*rA-rB∨0≤ -2+k-xr+2*rA+rB)
 (P2:0≤ -1-g₁+2*rB∨0≤ g₁-2*rB)
 (C9:0≤ -xr-uu+2*P-rA∨0≤ -2+xr+uu-2*P+rA)
 (w8:0≤ -xr+4*g₁-rB∨0≤ -2+xr-4*g₁+rB)
 (A4:0≤ -g+2*rA∨0≤ -1+g-2*rA)
 (G6:0≤ -2-k+2*d+2*P∨0≤ k-2*d-2*P)
 (Q8:0≤ -k-T∨0≤ -1+k+T)
 (Q9:0≤ -4-k+2*d-2*z+2*P+2*rB∨0≤ k-2*d+2*z-2*P-2*rB)
 (q8:0≤ -1-yr-uu∨0≤ yr+uu)
 (x2:0≤ -w-y∨0≤ -1+w+y)
 (H3:0≤ 2*e-g₁∨0≤ -1-2*e+g₁)
 (H5:0≤ -1+k-s∨0≤ -k+s)
 (v4:0≤ -2-k+d-2*R+P∨0≤ k-d+2*R-P)
 (R4:0≤ -2-d+2*g₁-P∨0≤ d-2*g₁+P)
 (s7:0≤ -d+4*y-P∨0≤ -2+d-4*y+P)
 (I0:0≤ -1-2*a-d∨0≤ 2*a+d)
 (S7:0≤ -2-k+d+2*g₁+P∨0≤ k-d-2*g₁-P)
 (T2:0≤ -k+R-T+4*y∨0≤ -2+k-R+T-4*y)
 (E0:0≤ -k+4*g₁∨0≤ -2+k-4*g₁)
 (J2:0≤ -a+rB∨0≤ -1+a-rB)
 (V1:0≤ -k+2*d+2*P∨0≤ -2+k-2*d-2*P)
 (L6:0≤ -1+2*o-xr∨0≤ -2*o+xr)
 (F2:0≤ -2+k-3*d-P∨0≤ -k+3*d+P)
 (A6:0≤ -1-g₁+rC∨0≤ g₁-rC)
 (R5:0≤ -k-2*a+2*xr-4*g₁∨0≤ -4+k+2*a-2*xr+4*g₁)
 (z4:0≤ -4-k-2*a+2*xr-4*g₁∨0≤ k+2*a-2*xr+4*g₁)
 (u4:0≤ -4-k-2*z+4*P+2*rB∨0≤ k+2*z-4*P-2*rB)
 (w1:0≤ -k+2*d+R-T∨0≤ -2+k-2*d-R+T)
 (C2:0≤ -2*s+2*R-2*T∨0≤ -2+2*s-2*R+2*T)
 (C3:0≤ -2*k+2*xr∨0≤ -2+2*k-2*xr)
 (L8:0≤ -1-zz+3*g₁∨0≤ zz-3*g₁)
 (M1:0≤ -k+4*i+xr-rB∨0≤ -2+k-4*i-xr+rB)
 (M8:0≤ -4-k-2*z+4*P-2*rB∨0≤ k+2*z-4*P+2*rB)
 (N3:0≤ -l-o+8*g₁∨0≤ -2+l+o-8*g₁)
 (w5:0≤ -1+2*z-g₁∨0≤ -2*z+g₁)
 (A2:0≤ -2-2*k-2*R-2*T-2*g₁∨0≤ 2*k+2*R+2*T+2*g₁)
 (y5:0≤ z-rB∨0≤ -1-z+rB)
 (P7:0≤ -k-2*d-R-T∨0≤ -2+k+2*d+R+T)
 (G2:0≤ k-3*d-P∨0≤ -2-k+3*d+P)
 (G3:0≤ -1+2*y-g₁∨0≤ -2*y+g₁)
 (Q3:0≤ H-uu∨0≤ -1-H+uu)
 (Q5:0≤ -2-d+xr-3*P+rB∨0≤ d-xr+3*P-rB)
 (j0:0≤ -d-yr∨0≤ -1+d+yr)
 (Q7:0≤ -d-2*g₁∨0≤ -1+d+2*g₁)
 (H1:0≤ -d+2*H-P∨0≤ -2+d-2*H+P)
 (A9:0≤ -z-2*w∨0≤ -1+z+2*w)
 (S5:0≤ -1+zz-g₁∨0≤ -zz+g₁)
 (n4:0≤ -1-y+rA∨0≤ y-rA)
 (r2:0≤ -b-y∨0≤ -1+b+y)
 (D8:0≤ -1-w-y∨0≤ w+y)
 (T6:0≤ -k-d-R-T-P∨0≤ -2+k+d+R+T+P)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (U6:0≤ a-2*o-z∨0≤ -2-a+2*o+z)
 (E3:0≤ -d+z∨0≤ -1+d-z)
 (P6:0≤ -k+l+o-2*g₁∨0≤ -2+k-l-o+2*g₁)
 (Q1:0≤ -2-k+xr+3*uu-rA∨0≤ k-xr-3*uu+rA)
 (m2:0≤ -2-k+l-o-2*H∨0≤ k-l+o+2*H)
 (S1:0≤ -k-R-T+2*e∨0≤ -2+k+R+T-2*e):0≤7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P:=by
 by_contra! he
 have f:7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P≤ -1:=by clear * - he;omega
 rcases J with J|J
 ·rcases a3 with a3|a3
  ·rcases a2 with a2|a2
   ·exact case_q0 f L V E5 F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h Q p e7 h9 I a5 A c8 k1 a1 G b6 q x b0 r d3 b8 a6 a8 K t c1 S u B c N D a4 b1 a7 c4 n b3 b4 E g2 d8 b9 a3 b7 f0 C M f6 Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 V3 V2 J g0 g4 d5 l6 c7 p1 g8 f4 a2 e3 s2 f5 d6 k2 x7 f7 E7 e1 e9 d0 e4 j1 f9 m0 g5 c9 L4 L5 L7 p3 z7 f1 h0 j7 k6 e0 j8 p9 y2 C8 N6 t6 F7 r4 u8 u9 v0 l4 k9 r6 q7 G8 e8 n6 x1 j9 k3 q2 k0 y9 p5 R8 S0 r0 I2 S6 l8 r1 p7 I8 k7 d7 v6 h7 D9 U7 x6 E2 m3 J4 z3 g1 C6 A0 N9 y4 F9 s6 A5 q9 n2 t8 H7 j5 s0 I4 B0 n9 u0 I9 U2 J0 y1 B6 J5 v1 f8 J6 k8 p2 u3 s3 z8 z9 M9 N1 C7 q0 F6 A3 q1 D2 j3 Q6 R0 A7 x3 l7 h8 I5 T0 T9 U0 U3 K5 l5 w9 L0 z6 C4 t5 y3 n1 v2 H0 D4 R3 p6 x4 m7 T1 U9 u1 K8 J9 q5 z5
   ·rcases c with c|c|c
    {rcases b5 with b5|b5;{exact FQ.f17 frk0 0 ⟨J,V,Xh,a0,a2,a7,b2,b5,c,c3,d1,f,h,p,r,t,x,trivial⟩};{rcases t0 with t0|t0;{exact FQ.f18 frk1 0 ⟨A,E,G,I,Q,U,b2,b5,c,f,h,j,n,p,t,t0,x,trivial⟩};{rcases f9 with f9|f9;{rcases C with C|C<;>linarith only[C,E,G,L,Q,U,a2,b3,b5,c,f,f9,h,j,n,q,r,t,t0,x]};{exact FQ.f17 frk0 1 ⟨E,L,Q,U,a9,b5,c,f,f9,h,j,n,q,t,t0,x,trivial⟩}}}}
    ·exact FQ.f16 frk2 0 ⟨A,I,M,a1,a2,a3,b1,c,f,h,j,p,q,r,t,x,trivial⟩
    ·rcases D with D|D
     {rcases b9 with b9|b9;{rcases b7 with b7|b7;{exact FQ.f8 frk3 0 ⟨D,E,G,a2,b4,b7,trivial⟩};{rcases v with v|v;{exact FQ.f19 frk4 0 ⟨D,F,W,a2,a5,b1,b2,b9,c,c2,e7,f,h,j,n,q,r,t,v,x,trivial⟩};{rcases s4 with s4|s4<;>linarith only[D,E,G,U,a5,a9,b1,b4,b7,b9,c,f,h,j,n,q,r,s4,t,v,x]}}};{exact FQ.f17 frk0 2 ⟨D,F,M,a2,a3,a5,b1,b2,b9,c,c2,e7,f,j,n,q,r,trivial⟩}}
     ·rcases g3 with g3|g3
      ·rcases u with u|u|u
       ·exact FQ.f16 frk2 1 ⟨D,F,J,a2,a7,b2,c,d4,f,g3,h,p,q,r,t,u,x,trivial⟩
       ·rcases b9 with b9|b9<;>linarith only[D,F,a2,a3,a5,b1,b2,b9,c,c2,e7,f,g3,h,j,n,q,r,t,u]
       ·rcases C with C|C
        ·rcases a6 with a6|a6|a6
         ·exact FQ.f19 frk4 1 ⟨A,C,I,L,a2,a5,a6,a7,b2,b3,b8,c,c3,f,g3,n,p,r,u.1,u.2,x,trivial⟩
         ·rcases b5 with b5|b5
          {rcases d6 with d6|d6;{exact FQ.f18 frk1 1 ⟨A,C,I,J,a2,a5,a7,b2,b3,c,c3,d6,f,g3,n,p,r,u.1,u.2,x,trivial⟩};{rcases e1 with e1|e1;{exact FQ.f23 frk5 0 ⟨A,C,D,F,G,I,J,M,a6,a7,b2,b3,b8,c,c3,e1,e6,f,g3,h,j,n,p,x,trivial⟩};{rcases v with v|v;{rcases b6 with b6|b6;{exact FQ.f2 frk6 0 ⟨b6,u.1,u.2,trivial⟩};{rcases G4 with G4|G4;{rcases S with S|S<;>linarith only[A,C,D,F,G4,I,S,U,W,a2,a3,a5,a6,a7,b1,b2,b3,b5,b6,b8,c,c3,e1,f,h,j,n,p,r,u,v,x]};{rcases k0 with k0|k0;{exact FQ.f22 frk7 0 ⟨C,D,G4,a2,a6,a7,b2,b3,b8,c,c3,d1,f,g3,h,j,k0,n,p,r,u.1,u.2,x,trivial⟩};{rcases G7 with G7|G7;{rcases S with S|S<;>linarith only[C,D,F,G7,J,S,U,a3,a5,a6,b1,b3,b6,b8,c,d6,e1,f,g3,j,k0,n,q,r,v]};{exact FQ.f3 frk8 0 ⟨G7,W,a3,k0,trivial⟩}}}}};{rcases B with B|B|B;{exact FQ.f2 frk6 1 ⟨B,F,d6,trivial⟩};{rcases c7 with c7|c7;{exact FQ.f18 frk1 2 ⟨A,B.1,B.2,D,I,a2,a6,a7,b8,c,c2,c3,c7,d6,f,g3,r,t,x,trivial⟩};{rcases k0 with k0|k0;{exact FQ.f21 frk9 0 ⟨B.1,B.2,C,D,a2,a6,a7,b3,b8,c,c3,c7,f,g3,h,j,k0,n,p,r,u.1,u.2,x,trivial⟩};{rcases I1 with I1|I1;{exact FQ.f21 frk9 1 ⟨E,G,I1,U,a5,a6,b8,c,c2,d6,f,h,j,k0,n,p,q,v,x,trivial⟩};{rcases S with S|S<;>linarith only[A,B,C,D,F,I,I1,J,S,a3,a6,b1,b3,b8,d6,j,n,p,r]}}}};{exact FQ.f21 frk9 2 ⟨A,B.1,B.2,D,E,F,G,I,J,U,c,c2,f,h,j,n,r,t,v,x,trivial⟩}}}}}
          {rcases d6 with d6|d6;{exact FQ.f21 frk9 3 ⟨A,C,D,I,J,a2,a6,a7,b2,b3,b8,c,d4,d6,f,g3,h,n,p,u.1,u.2,x,trivial⟩};{rcases c7 with c7|c7;{exact FQ.f22 frk7 1 ⟨A,D,E,G,I,J,U,a6,b5,b8,c,c3,c7,f,h,j,n,t,x,trivial⟩};{rcases F3 with F3|F3;{exact FQ.f21 frk9 4 ⟨C,D,F3,a2,a6,a7,b2,b3,b8,c,c3,c7,f,g3,h,j,n,p,r,u.1,u.2,x,trivial⟩};{rcases F0 with F0|F0;{exact FQ.f23 frk5 1 ⟨A,C,D,E,F,F0,F3,G,I,a5,a6,b3,b5,b8,c,c2,e6,f,j,n,p,q,r,trivial⟩};{rcases B with B|B|B;{exact FQ.f2 frk6 2 ⟨B,F,d6,trivial⟩};{rcases b6 with b6|b6;{exact FQ.f2 frk6 3 ⟨b6,u.1,u.2,trivial⟩};{rcases S with S|S<;>linarith only[B,C,E,F,F0,J,S,U,a3,a5,a6,b1,b3,b5,b6,b8,c,d6,f,j,n,q,r]}};{exact FQ.f21 frk9 5 ⟨B.1,B.2,C,E,F,F3,G,J,U,b3,b5,c,c2,f,j,n,r,u.1,u.2,x,trivial⟩}}}}}}
         ·exact FQ.f20 frk10 0 ⟨A,C,I,J,a2,a5,a6,a7,b3,b8,c,c3,f,g3,h,n,p,u.1,u.2,x,trivial⟩
        ·exact FQ.f21 frk9 6 ⟨A,C,D,E,G,I,M,a2,a3,a5,b1,c,c2,e2,f,j,n,p,r,x,trivial⟩
      ·rcases v with v|v
       ·rcases B with B|B|B
        ·rcases a4 with a4|a4<;>linarith only[B,D,F,J,V,W,Xh,a0,a2,a4,b2,c,d4,f,n,p,q,r,t,v,x]
        {rcases e1 with e1|e1;{rcases C with C|C;{rcases a6 with a6|a6|a6<;>linarith only[A,B,C,D,E,F,G,I,J,W,a2,a5,a6,b3,b8,c,c2,e1,e2,e6,f,g3,h,j,n,p,q,r,v,x]};{exact FQ.f21 frk9 7 ⟨A,C,D,E,G,I,a2,a3,a5,b1,c,c2,e2,f,g3,j,n,p,r,x,trivial⟩}};{rcases C with C|C;{rcases a6 with a6|a6|a6;{exact FQ.f19 frk4 2 ⟨C,Q,W,a2,a5,a6,b3,b8,c,f,h,j,n,p,r,t,v,x,trivial⟩};{rcases c5 with c5|c5;{rcases u with u|u|u;{exact FQ.f20 frk10 1 ⟨C,D,F,J,W,a2,a6,b3,b8,c,c5,f,j,n,p,q,r,t,u,v,x,trivial⟩};{rcases S with S|S<;>linarith only[B,C,E,G,S,W,a2,a3,a5,a6,b1,b3,b8,c,c2,c5,f,g3,j,n,q,r,t,u,v,x]};{rcases b6 with b6|b6;{exact FQ.f2 frk6 4 ⟨b6,u.1,u.2,trivial⟩};{rcases d6 with d6|d6;{exact FQ.f21 frk9 8 ⟨C,D,J,W,a2,a5,a6,b2,b3,b8,c,d6,f,h,j,n,p,r,u.1,u.2,v,x,trivial⟩};{rcases S with S|S;{rcases f4 with f4|f4;{rcases S4 with S4|S4;{exact FQ.f21 frk9 9 ⟨C,D,S,S4,W,a5,a6,b1,b3,b8,c,f,h,j,n,p,q,r,v,x,trivial⟩};{rcases k0 with k0|k0<;>linarith only[B,C,E,F,S,S4,U,W,a2,a5,a6,a7,b3,b6,b8,c,c2,c3,c5,d6,e1,f,f4,g3,j,k0,n,q,r]}};{exact FQ.f23 frk5 2 ⟨C,D,E,S,U,W,a2,a5,a6,b3,b6,b8,c,e1,f,f4,g3,h,j,n,p,r,v,trivial⟩}};{exact FQ.f23 frk5 3 ⟨B.1,B.2,C,E,S.1,S.2,U,a2,a3,a5,a6,b1,b3,b6,b8,c,c2,c5,e1,f,g3,j,n,q,r,trivial⟩}}}}};{exact FQ.f19 frk4 3 ⟨B.1,B.2,D,E,F,G,J,c,c2,c5,f,g3,h,j,n,p,q,r,t,trivial⟩}};{exact FQ.f20 frk10 2 ⟨A,C,I,W,a2,a5,a6,b3,b8,c,f,h,j,n,p,q,r,t,v,x,trivial⟩}};{exact FQ.f21 frk9 10 ⟨A,C,D,E,G,I,a2,a3,a5,b1,c,c2,e2,f,g3,j,n,p,r,x,trivial⟩}}}
        ·exact FQ.f21 frk9 11 ⟨A,B.1,B.2,E,F,G,I,J,V,Xh,a0,c,c2,f,g3,j,n,r,x,trivial⟩
       ·rcases s4 with s4|s4
        ·rcases S with S|S<;>linarith only[D,E,G,Q,S,a2,a3,a5,a9,b1,c,c2,e2,f,j,n,q,r,s4,t,v,x]
        ·rcases b7 with b7|b7
         ·rcases C with C|C<;>linarith only[A,C,D,E,G,I,a2,a3,a5,b1,b7,c,c2,e2,f,g3,j,n,p,r,x]
         ·rcases C with C|C
          ·rcases c7 with c7|c7
           ·exact FQ.f20 frk10 3 ⟨A,D,E,F,G,I,J,c,c2,c7,f,g3,h,j,n,r,t,x,trivial⟩
           ·rcases B with B|B|B
            ·exact FQ.f20 frk10 4 ⟨B,C,E,F,G,J,U,a5,b3,c,c7,f,g3,j,n,p,r,s4,x,trivial⟩
            ·rcases u with u|u|u
             ·exact FQ.f20 frk10 5 ⟨C,E,F,G,J,U,a5,b3,c,c7,f,g3,j,n,p,r,s4,u,x,trivial⟩
             ·exact FQ.f20 frk10 6 ⟨B.1,B.2,E,U,a5,a9,c,f,g3,h,j,n,q,r,s4,t,u.1,u.2,trivial⟩
             ·rcases a6 with a6|a6|a6
              ·exact FQ.f20 frk10 7 ⟨A,C,E,G,I,a5,a6,b3,b8,c,c7,f,g3,j,n,p,r,u.1,u.2,x,trivial⟩
              {rcases z1 with z1|z1;{rcases d6 with d6|d6;{exact FQ.f19 frk4 4 ⟨C,E,G,J,a5,b3,c,c7,d6,f,g3,j,n,p,r,u.1,u.2,x,trivial⟩};{rcases S with S|S;{rcases F8 with F8|F8;{exact FQ.f24 frk11 0 ⟨C,E,F,F8,G,W,a0,a5,a6,b3,b8,c,c3,c7,f,g3,h,j,n,p,u.1,u.2,x,trivial⟩};{rcases R1 with R1|R1;{exact FQ.f25 frk12 0 ⟨C,E,F,F8,G,I,R1,a5,a6,b3,b8,c,c7,d6,e5,f,g3,h,h5,j,n,p,u.1,u.2,x,z1,trivial⟩};{rcases G1 with G1|G1;{rcases a4 with a4|a4<;>linarith only[B,D,E,F8,G,G1,J,R1,S,a4,a5,a6,b4,b7,b8,c,c2,c3,c4,c7,d6,e5,f,g3,h5,p,q,r,u,x,z1]};{exact FQ.f21 frk9 12 ⟨B.1,B.2,C,E,F,G,G1,J,S,a5,a6,b3,b8,c,d6,f,g3,j,n,q,r,trivial⟩}}}};{exact FQ.f24 frk11 1 ⟨B.1,B.2,C,D,E,G,S.1,S.2,a0,a2,a6,b3,b8,c,c2,d6,f,g3,h5,j,n,p,q,r,u.1,u.2,z1,trivial⟩}}};{rcases h7 with h7|h7;{exact FQ.f21 frk9 13 ⟨A,C,E,I,J,a2,a5,b3,c,c7,d1,d9,f,g3,h7,j,n,p,r,u.1,u.2,x,z1,trivial⟩};{rcases b6 with b6|b6;{exact FQ.f2 frk6 5 ⟨b6,u.1,u.2,trivial⟩};{rcases Q2 with Q2|Q2;{exact FQ.f9 frk13 0 ⟨A,I,Q2,b6,c3,h3,j,z1,trivial⟩};{rcases S8 with S8|S8;{rcases l9 with l9|l9;{exact FQ.f23 frk5 4 ⟨A,B.1,B.2,C,D,E,F,I,J,a6,b3,b6,b8,c,c2,e6,f,j,l9,n,p,q,r,v,trivial⟩};{rcases S9 with S9|S9;{rcases b9 with b9|b9;{rcases f5 with f5|f5<;>linarith only[B,D,E,G,S8,S9,U,a2,a5,a6,b1,b4,b7,b8,b9,c,c2,d2,f,f5,h3,h7,j,l9,n,p,q,r,v]};{exact FQ.f22 frk7 2 ⟨B.1,B.2,D,E,G,U,a2,a3,a6,b1,b8,b9,c,c2,f,j,l9,n,p,q,r,v,trivial⟩}};{exact FQ.f24 frk11 2 ⟨A,B.1,B.2,C,E,F,I,Q2,S9,U,a0,a2,a5,b1,b3,c,c2,d1,f,g3,j,l9,n,q,r,z1,trivial⟩}}};{exact FQ.f23 frk5 5 ⟨B.1,B.2,C,E,F,G,J,S8,a5,a6,b3,b8,c,c2,f,g3,h,j,k4,n,q,u.1,u.2,trivial⟩}}}}}}
              ·rcases a4 with a4|a4<;>linarith only[A,B,C,D,E,F,G,I,J,a2,a4,a5,a6,b3,b8,c,c2,c3,f,g3,h,n,p,q,r,u,x]
            ·exact FQ.f19 frk4 5 ⟨B.1,B.2,E,F,G,J,c,c2,c7,f,g3,h,j,n,r,t,x,trivial⟩
          ·exact FQ.f21 frk9 14 ⟨A,C,D,E,G,I,a2,a3,a5,b1,c,c2,e2,f,g3,j,n,p,r,x,trivial⟩
  ·exact case_q1 f L V F c2 j c3 d4 b2 d9 a0 h3 e2 a9 h Q p e7 h9 I a5 A c8 k1 a1 G b6 q x b0 r d3 b8 a6 a8 K t c1 S u B c5 c N c0 D a4 b1 a7 c4 n b3 b4 E g2 d8 b9 a3 b7 f0 C M Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 V3 V2 J g0 v8 g7 J7 g4 d5 l6 c7 g8 f4 a2 e3 f5 f7 e1 e9 d0 f9 L2 m0 g5 c9 y0 p3 M0 f1 h0 j7 e0 F4 M6 N2 F5 r4 w7 k9 D0 G5 e8 r8 r9 g9 q2 k0 h6 A8 r1 T5 d7 E1 m3 q4 M2 A1 E6 h2 m4 P3 P5 n7 q9 l1 j5 v5 h1 x5 j4 w0 t4 w3 M7 P0 t7 P9 Q0 T4 x9 N5 r7 R6 n8 x4 m7 B1 K0 v9 C1 v3 y6 H4 l3 m6 D7 T7 T8 m5 J8 B8 u2 r3 K4 K6 t3 P1 n5 x0 R2 D5 H8 H9 z0 n3 p8 N8 P4 v7 B9
 ·exact case_q2 f L V E5 F c2 j c3 d4 b2 d9 a0 h3 a9 h p e7 h9 I a5 A c8 a1 G b6 q x b0 r d3 b8 a6 a8 K t m9 c1 S u B c5 c N c0 D a4 b1 a7 c4 n b3 b4 E g2 b9 a3 b7 C M f6 g3 Xh k4 d2 c6 e5 W e6 U v h5 d1 b5 J g0 g4 k5 l6 c7 B7 f4 K1 a2 f5 h4 d6 k2 f7 e1 t0 d0 m0 l0 L9 g6 k6 u6 w6 p4 l4 k9 P8 e8 G9 r9 D3 j9 H6 p5 S2 r0 D6 S3 h7 B3 l9 U8 B5 j6 E4 N4 K3 t1 K9 m4 M3 R7 R9 h1 f2 I6 s1 I7 B2 s8 U5 s9 J1 D1 u7 f3 K2 j4 K7 F1 w4 n0 I3 l2 B4 V0 t2 r5 z2 T3 p0 M4 q6 Q4 y7 H2 l3 t9 U1 J3 L1 G0 m8 r3 E9 x0 q3 y8 E8 C0 x8 L3 w2 s5 C5 M5 j2 m1 N0 u5 N7 P2 C9 w8 A4 G6 Q8 Q9 q8 x2 H3 H5 v4 R4 s7 I0 S7 T2 E0 J2 V1 L6 F2 A6 R5 z4 u4 w1 C2 C3 L8 M1 M8 N3 w5 A2 y5 P7 G2 G3 Q3 Q5 j0 Q7 H1 A9 S5 n4 r2 D8 T6 U4 U6 E3 P6 Q1 m2 S1
end
section
set_option maxRecDepth 9200
set_option maxHeartbeats 19908000
open Companion32
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
theorem row_q (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v):
 0≤grade .nq k l s a d o (a%2) i b yy P R H T v w:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have r15:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 clear * - eu ex ey ez hh na nb nd ne nonzero r0 r10 r11 r12 r13 r15 r17 r18 r19 r20 r21 r23 r24 r25 r26 r27 r28 r29 r3 r30 r31 r32 r34 r35 r38 r39 r41 r42 r43 r44 r45 r46 r5 r6 r7 r8 r9 red tr tu tv tw tx ty tz yr0
 suffices hsol:0≤7*k-3*l-6*s-d+2*o+24*i-2*R+2*H+2*w+3*P by simp only[grade];clear * - hsol;omega
 refine tree_q (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - red;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r46 r7 r8;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r7;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r21 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r0 r18 r27 r29;omega
 ·clear * - r0 r18 r28 r29;omega
 ·clear * - r0 r26 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - r8 tr;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tu;omega
 ·clear * - tv;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nd;omega
 ·clear * - ne;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ne;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - na;omega
 ·clear * - na r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - r32 r45;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - r18 r30;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r18 r30;omega
 ·clear * - na r18 r30;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - eu ex r18 r30;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na r32;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na r32;omega
 ·clear * - eu ex na;omega
 ·clear * - r18 r30 r45;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - eu ex na;omega
 ·clear * - eu ex r32;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - r32;omega
 ·clear * - na;omega
 ·clear * - na;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex r18 r30;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - eu ex na r32;omega
 ·clear * - r18 r30;omega
 ·clear * - na r45;omega
 ·clear * - eu ex na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - ex r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - r45;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - na r32;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - na r32;omega
 ·clear * - na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ex;omega
 ·clear * - r18 r30;omega
 ·clear * - ;omega
 ·clear * - na r32;omega
 ·clear * - ;omega
 ·clear * - na r32;omega
 ·clear * - r32 r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r45;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na r32 r45;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - r32;omega
 ·clear * - r18 r30 r32;omega
 ·clear * - na r32;omega
