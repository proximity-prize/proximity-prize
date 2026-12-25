import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 2 (.v 8)))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 8))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 3))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 5)) (.v 6)) (.mul 4 (.v 7))) (.mul 4 (.v 3))) (.mul 4 (.v 1))) (.mul 3 (.v 2))) (.mul 2 (.v 8))) (.mul 26 (.v 0))) (.mul 8 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.neg (.k 1))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 0))) (.v 4))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 0))) (.mul 4 (.v 11))) (.v 4))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 6) (.mul 2 (.v 3))) (.v 2)) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 11)) (.v 14)) (.v 12))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 14))) (.v 12))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 13))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 5))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.sub (.neg (.v 5)) (.mul 2 (.v 8)))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 5)) (.mul 2 (.v 3))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 6))
private noncomputable def fr29:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 7)) (.v 9)) (.mul 4 (.v 10))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 11))) (.mul 26 (.v 0))) (.mul 8 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.neg (.k 1))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 12))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 4))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 14)) (.v 16)) (.v 15))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 5))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 14))) (.v 8))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.neg (.v 7)) (.mul 2 (.v 11)))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 2))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 1)) (.v 8))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.mul 2 (.v 3))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 0))) (.v 8))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 3))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.v 6))
private noncomputable def fr45:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 6)) (.v 7)) (.mul 4 (.v 8))) (.mul 4 (.v 4))) (.mul 4 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 9))) (.mul 26 (.v 0))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.neg (.k 1))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 10))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 1)) (.v 16))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 3))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 7) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 12)) (.v 15)) (.v 13))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 16))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 4))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 15))) (.v 13))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 14))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.neg (.v 6)) (.mul 2 (.v 9)))
private noncomputable def fr60:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 7)) (.v 8)) (.mul 4 (.v 9))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 10))) (.mul 26 (.v 0))) (.mul 8 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.neg (.k 1))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 11))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr63:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 1)) (.v 16))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 4))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 13)) (.v 15)) (.v 14))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 6))) (.v 16))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 15))) (.v 14))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.neg (.v 7)) (.mul 2 (.v 10)))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.k 1) (.v 0))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 0))
private noncomputable def fr72:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 6)) (.v 8)) (.mul 4 (.v 9))) (.mul 4 (.v 4))) (.mul 4 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 10))) (.mul 26 (.v 0))) (.mul 8 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.neg (.k 1))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 10))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 3))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.v 1))) (.mul 2 (.v 7)))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 13)) (.v 16)) (.v 14))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 16))) (.v 14))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 7))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 15))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.sub (.neg (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 9))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 1)) (.v 2)) (.v 8)) (.v 0))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 5)) (.mul 2 (.v 8)))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.v 5))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.v 6) (.mul 2 (.v 10)))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 8))) (.v 1)) (.v 9))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 0))) (.v 9))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 6))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 5)) (.mul 2 (.v 7)))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 1)) (.v 15))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 12)) (.v 14)) (.v 13))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 15))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 14))) (.v 13))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 2)) (.v 3)) (.v 9)) (.v 0))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 11))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 10)) (.mul 2 (.v 16)))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 0))) (.v 16))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 8)) (.mul 2 (.v 15)))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.neg (.k 12)) (.mul 12 (.v 8))) (.mul 4 (.v 2))) (.mul 8 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 7))) (.mul 2 (.v 10)))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 8)) (.v 11)) (.v 9))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.mul 2 (.v 6))) (.v 3))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 0))) (.v 12))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 7)) (.v 8))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 6)) (.mul 4 (.v 7))) (.v 12))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 11))) (.v 9))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 6)) (.mul 2 (.v 11)))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.k 8) (.mul 12 (.v 6))) (.mul 4 (.v 2))) (.mul 8 (.v 8))) (.mul 2 (.v 10)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 1))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 13))) (.v 7))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.neg (.v 6)) (.mul 2 (.v 15)))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 15)))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 9)) (.mul 4 (.v 12))) (.v 16))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 2)) (.v 6)) (.mul 2 (.v 15)))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 3 (.v 0))) (.v 17))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 13)) (.v 14))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 10)) (.mul 4 (.v 13))) (.v 17))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 16))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 0))) (.v 16))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 17))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 6))) (.v 17))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 1)) (.v 17))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 7)) (.mul 2 (.v 9))) (.mul 7 (.v 10))) (.mul 3 (.v 5))) (.mul 5 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 11))) (.mul 33 (.v 0))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 2))) (.v 15))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 6))) (.v 17))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 1)) (.v 18))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 2 (.v 8)))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 14)) (.v 17)) (.v 15))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 3 (.v 0))) (.v 18))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 8))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 17))) (.v 15))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 16))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.v 5))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 12))) (.v 14))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 2))) (.mul 3 (.v 3))) (.v 0))
private noncomputable def fr153:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 5)) (.v 7)) (.mul 4 (.v 8))) (.mul 4 (.v 3))) (.mul 4 (.v 1))) (.mul 3 (.v 2))) (.mul 2 (.v 9))) (.mul 26 (.v 0))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.neg (.k 1))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 2))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 1)) (.v 2)) (.v 9)) (.v 0))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 2)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 6))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 12)) (.v 14))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.add (.add (.add (.v 4) (.v 0)) (.mul 2 (.v 13))) (.v 5))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 5))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 0))) (.v 3))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 5)))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 0))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 0))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 10))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.add (.v 2) (.mul 2 (.v 0)))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.mul 2 (.v 3)))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 3))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 9))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 0))) (.v 15))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 2)) (.v 3))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 8)) (.mul 4 (.v 11))) (.v 15))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 9))
private noncomputable def fr179:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 5)) (.v 6)) (.mul 4 (.v 7))) (.mul 4 (.v 4))) (.mul 4 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 8))) (.mul 26 (.v 0))) (.mul 8 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.neg (.k 1))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 1)) (.v 15))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.add (.sub (.v 6) (.mul 2 (.v 7))) (.v 3))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 10)) (.v 11))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 8))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 7))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.neg (.k 4)) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 8 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 2 (.v 4))) (.mul 4 (.v 1))) (.mul 2 (.v 7)))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 14))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 11)) (.v 12))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 7))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 2))) (.mul 8 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr194:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 6)) (.v 8)) (.mul 4 (.v 9))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 10))) (.mul 26 (.v 0))) (.mul 8 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.neg (.k 1))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 6)) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 2 (.v 7)))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 3 (.v 0))) (.v 16))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 14))) (.v 6))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 3))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.add (.sub (.v 7) (.mul 2 (.v 8))) (.v 3))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 0)))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 8)) (.mul 4 (.v 11))) (.v 16))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 0))) (.v 13))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 11)) (.v 13)) (.v 12))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 13)) (.v 14))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 2 (.v 13))) (.v 12))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 3))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 6) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 5)) (.mul 2 (.v 6))) (.mul 7 (.v 7))) (.mul 3 (.v 4))) (.mul 5 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 8))) (.mul 33 (.v 0))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 1))) (.v 12))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 0)))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 11)) (.v 13))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 7)) (.mul 22 (.v 10))) (.mul 5 (.v 5))) (.mul 6 (.v 3))) (.mul 5 (.v 11))) (.mul 58 (.v 0))) (.mul 8 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.mul 5 (.v 2)))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 12))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 2))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.neg (.v 4)) (.mul 2 (.v 2)))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 2 (.v 7)))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 7))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 11))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 6)) (.mul 2 (.v 5)))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.v 5))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 3)) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 6)) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 4))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 0)))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 4))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr231:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.v 5))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 11)) (.v 12))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.v 6) (.mul 2 (.v 9)))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.v 15))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr236:FQ.R:=.le (.k 0) (.add (.sub (.v 6) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 2)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 14))) (.v 4))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.v 5) (.mul 2 (.v 8)))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr240:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 0))) (.v 14))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 15))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 4)) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 6)) (.mul 2 (.v 8))) (.mul 7 (.v 9))) (.mul 3 (.v 4))) (.mul 5 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 10))) (.mul 33 (.v 0))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 1))) (.v 14))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.mul 2 (.v 9))) (.v 3))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 8)) (.v 3)) (.mul 2 (.v 0))) (.mul 2 (.v 16))) (.mul 2 (.v 5)))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr249:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.mul 2 (.v 14))) (.mul 2 (.v 4)))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 2)) (.mul 2 (.v 1))) (.mul 4 (.v 0))) (.mul 2 (.v 3)))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 3))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.add (.v 2) (.mul 2 (.v 4)))
private noncomputable def fr255:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr256:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.mul 2 (.v 10))) (.v 4))
private noncomputable def fr257:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 9)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr258:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.add (.k 1) (.v 5))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 3)) (.mul 2 (.v 0))) (.mul 2 (.v 15))) (.mul 2 (.v 5)))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.add (.v 7) (.mul 2 (.v 0)))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 9)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 17))) (.mul 2 (.v 6)))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 14))) (.mul 8 (.v 17))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 14))) (.mul 8 (.v 18))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.add (.k 1) (.v 7))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 8)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 14)))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 0))) (.v 15))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 15)) (.v 14))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 13))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 14))) (.v 6))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 16)) (.v 15))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 16))) (.v 5))
private noncomputable def fr274:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.v 5))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 7)) (.v 9)) (.mul 10 (.v 10))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.v 4)) (.mul 3 (.v 11))) (.mul 31 (.v 0))) (.mul 3 (.v 2)))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 14))) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 16))) (.v 17))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.v 5))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 9)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 15)))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 10)) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 16)))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.k 1) (.v 6))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 14)) (.v 16)) (.v 15))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 14)) (.v 16))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 14)) (.v 16))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 6)) (.mul 22 (.v 9))) (.mul 5 (.v 5))) (.mul 6 (.v 3))) (.mul 5 (.v 10))) (.mul 58 (.v 0))) (.mul 8 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.mul 5 (.v 2)))
private noncomputable def fr288:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 6)) (.mul 2 (.v 8))) (.mul 7 (.v 9))) (.mul 3 (.v 5))) (.mul 5 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 10))) (.mul 33 (.v 0))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 2))) (.v 14))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.mul 2 (.v 9))) (.v 4))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.add (.v 6) (.mul 2 (.v 10)))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 1)) (.v 2))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 12))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 12)) (.v 13))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 15))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 5))) (.v 1)) (.v 6))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.v 6))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.neg (.k 8)) (.mul 8 (.v 2)))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 13)) (.v 7))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.neg (.v 18))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 0)) (.v 1)) (.v 2))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 13)) (.v 15))
private noncomputable def fr307:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr308:FQ.R:=.le (.k 0) (.add (.v 6) (.mul 2 (.v 9)))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.add (.mul (-4) (.v 8)) (.v 12)) (.v 14))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 16))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 0))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.add (.k 1) (.v 2))
private noncomputable def fr314:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 4))
private noncomputable def fr315:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 0))) (.v 9))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 4)) (.mul 2 (.v 3))) (.mul 4 (.v 2))) (.mul 2 (.v 5)))
private noncomputable def fr317:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 9)) (.v 10))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 7))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 4)) (.mul 4 (.v 6))) (.v 8)) (.v 9))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 15))) (.v 16))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 17))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 5)) (.v 10))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 16))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 4)) (.v 9))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 13))) (.v 7))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 4))) (.v 3))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.add (.neg (.k 8)) (.mul 8 (.v 3)))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 14))) (.v 8))
private noncomputable def fr330:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 0)) (.v 1))
private noncomputable def fr331:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 1))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.mul (-8) (.v 0))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 1)) (.v 12))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 9))) (.mul 2 (.v 11)))
private noncomputable def fr335:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 2)) (.v 5)) (.mul 2 (.v 8)))
private noncomputable def fr336:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.neg (.k 4)) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 8 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr337:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 12)))
private noncomputable def fr338:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 13))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 10)) (.v 11))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 7))
private noncomputable def fr341:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 2))) (.mul 8 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr342:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 16))
private noncomputable def fr343:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 2)) (.v 7)) (.mul 2 (.v 12)))
private noncomputable def fr344:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 8))
private noncomputable def fr345:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 2)) (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.add (.v 0) (.mul 2 (.v 1)))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 2))
private noncomputable def fr348:FQ.R:=.le (.k 0) (.add (.v 1) (.mul 2 (.v 2)))
private noncomputable def fr349:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 1))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 6))) (.v 1)) (.v 7))
private noncomputable def fr351:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 4) (.mul 2 (.v 3))) (.mul 4 (.v 2))) (.mul 2 (.v 5)))
private noncomputable def fr352:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 0))) (.v 7))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 5))
private noncomputable def fr354:FQ.R:=.le (.k 0) (.sub (.neg (.k 2)) (.v 4))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 16))
private noncomputable def fr356:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 15))
private noncomputable def fr357:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 14))
private noncomputable def fr358:FQ.R:=.le (.k 0) (.mul (-8) (.v 2))
private noncomputable def fr359:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 7)) (.v 14))
private noncomputable def fr360:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr361:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 17)) (.v 15))
private noncomputable def fr362:FQ.R:=.le (.k 0) (.add (.v 7) (.mul 2 (.v 11)))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.add (.v 9) (.v 17))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 16))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 15))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 15)) (.v 13))
private noncomputable def fr367:FQ.R:=.le (.k 0) (.add (.v 7) (.v 15))
private noncomputable def fr368:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 17))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 14)) (.v 16))
private noncomputable def fr370:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 16)) (.v 8))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 0))) (.v 16))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 16)) (.v 14))
private noncomputable def fr374:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 7))
private noncomputable def fr375:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 5)) (.v 7)) (.mul 4 (.v 8))) (.mul 4 (.v 4))) (.mul 4 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 9))) (.mul 26 (.v 0))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.neg (.k 1))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.mul 2 (.v 4))) (.mul 4 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def fr377:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 6))
private noncomputable def fr378:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 5)) (.v 3)) (.mul 2 (.v 0))) (.mul 2 (.v 7))) (.mul 2 (.v 4)))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 6))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr381:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 0))) (.v 14))
private noncomputable def fr382:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 13)) (.v 15))
private noncomputable def fr383:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 11)) (.v 13))
private noncomputable def fr384:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr385:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 4))) (.v 7))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 6)) (.v 8))
private noncomputable def fr387:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 5))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 12)) (.v 14))
private noncomputable def fr389:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 2))
private noncomputable def fr390:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 13))
private noncomputable def fr391:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 5)) (.mul 2 (.v 4))) (.mul 4 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 4) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 2)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr394:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr395:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 18))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 7) (.v 11)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr398:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 0))) (.mul 2 (.v 6))) (.v 17))
private noncomputable def fr399:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 16)))
private noncomputable def fr400:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 12)) (.v 14)) (.v 13))
private noncomputable def fr401:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 12)) (.v 14))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 18))) (.mul 3 (.v 6)))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 6))) (.v 16))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 17)))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 2) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 18))) (.v 6))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 4)) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr410:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 10))
private noncomputable def fr411:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.v 6))
private noncomputable def fr412:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 7)) (.mul 12 (.v 9))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 30 (.v 0))) (.mul 2 (.v 2)))
private noncomputable def fr414:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 3 (.v 3))) (.v 4))
private noncomputable def fr415:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 13))) (.mul 4 (.v 1))) (.v 15))
private noncomputable def fr416:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 6)) (.mul 20 (.v 8))) (.mul 3 (.v 4))) (.mul 6 (.v 2))) (.mul 2 (.v 3))) (.v 9)) (.mul 50 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.sub (.mul 3 (.v 2)) (.v 3))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 12))) (.mul 4 (.v 1))) (.v 14))
private noncomputable def fr419:FQ.R:=.le (.k 0) (.sub (.sub (.mul 4 (.v 2)) (.mul 2 (.v 3))) (.v 7))
private noncomputable def fr420:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.v 1)) (.v 5))
private noncomputable def fr421:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 4)) (.v 2))
private noncomputable def fr422:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.k 2)) (.mul 4 (.v 0))) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 4 (.v 0)) (.mul 4 (.v 1))) (.mul 4 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr424:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr425:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 4 (.v 2)) (.mul 4 (.v 3))) (.mul 4 (.v 13))) (.mul 2 (.v 15)))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 8))
private noncomputable def fr427:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.k 4)) (.mul 4 (.v 1))) (.mul 4 (.v 2))) (.mul 4 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr428:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 1)) (.v 9)) (.v 3)) (.v 15))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 2))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 3 (.v 0))) (.v 14))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 7)) (.mul 4 (.v 10))) (.v 14))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 10)) (.mul 4 (.v 13))) (.v 18))
private noncomputable def fr435:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def fr436:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 0))) (.v 17))
private noncomputable def fr437:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 9)) (.mul 4 (.v 12))) (.v 17))
private noncomputable def fr438:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 4 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 15)))
private noncomputable def fr439:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr440:FQ.R:=.le (.k 0) (.sub (.add (.mul 4 (.v 1)) (.mul 4 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 1)) (.v 8)) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr442:FQ.R:=.le (.k 0) (.sub (.add (.mul 4 (.v 2)) (.mul 4 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def fr443:FQ.R:=.le (.k 0) (.sub (.k 4) (.mul 4 (.v 2)))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 14))) (.v 8))
private noncomputable def fr445:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr446:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 11)) (.v 0))
private noncomputable def fr447:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 6))) (.v 18))
private noncomputable def fr448:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.v 6))
private noncomputable def fr449:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 14))) (.mul 4 (.v 1))) (.v 16))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.add (.neg (.k 8)) (.mul 4 (.v 3)))
private noncomputable def fr451:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 4 (.v 2)) (.mul 4 (.v 3))) (.mul 4 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def fr452:FQ.R:=.le (.k 0) (.add (.mul 2 (.v 14)) (.v 8))
private noncomputable def fr453:FQ.R:=.le (.k 0) (.add (.sub (.sub (.mul 4 (.v 3)) (.mul 4 (.v 4))) (.mul 4 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def fr454:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 9) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.k 4)) (.mul 4 (.v 3))) (.mul 4 (.v 4))) (.mul 4 (.v 14))) (.mul 2 (.v 16)))
private noncomputable def fr456:FQ.R:=.le (.k 0) (.add (.mul 2 (.v 13)) (.v 7))
private noncomputable def fr457:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 6))
private noncomputable def fr458:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 4) (.mul 2 (.v 2))) (.mul 4 (.v 1))) (.mul 2 (.v 5)))
private noncomputable def fr459:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 0))) (.v 2))
private noncomputable def fr461:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 12)) (.mul 4 (.v 1))) (.v 14))
private noncomputable def fr462:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 1)) (.v 17))
private noncomputable def fr463:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr464:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 13)) (.mul 4 (.v 1))) (.v 15))
private noncomputable def fr465:FQ.R:=.le (.k 0) (.add (.add (.add (.v 4) (.v 0)) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr466:FQ.R:=.le (.k 0) (.add (.sub (.v 6) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr467:FQ.R:=.le (.k 0) (.add (.mul (-3) (.v 2)) (.v 3))
private noncomputable def fr468:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 6)) (.mul 12 (.v 9))) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 10))) (.mul 30 (.v 0))) (.mul 2 (.v 1)))
private noncomputable def fr469:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 4)) (.v 6)) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr470:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr471:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 12)) (.v 6))
private noncomputable def fr472:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 5)) (.v 7)) (.mul 10 (.v 8))) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.v 3)) (.mul 3 (.v 9))) (.mul 31 (.v 0))) (.mul 3 (.v 1)))
private noncomputable def fr473:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 5)) (.mul 2 (.v 7))) (.mul 7 (.v 8))) (.mul 3 (.v 4))) (.mul 5 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 9))) (.mul 33 (.v 0))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 1))) (.v 13))
private noncomputable def fr474:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 2)) (.v 3)) (.v 10)) (.v 0))
private noncomputable def fr475:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 13)) (.v 15))
private noncomputable def fr476:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 0))) (.v 14))
private noncomputable def fr477:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 3))) (.v 2)) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr478:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 12))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 4 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr480:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 11)) (.v 14)) (.v 12))
private noncomputable def fr481:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 11)) (.v 14))
private noncomputable def fr482:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 17))) (.v 18))
private noncomputable def fr483:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 6))) (.v 18))
private noncomputable def fr484:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 17))
private noncomputable def fr485:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 0))) (.mul 4 (.v 11))) (.v 4))
private noncomputable def fr486:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 14))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 18))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 6)) (.mul 20 (.v 9))) (.mul 3 (.v 4))) (.mul 6 (.v 2))) (.mul 2 (.v 3))) (.v 10)) (.mul 50 (.v 0))) (.mul 2 (.v 11)))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.v 17))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 16)) (.v 18))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 18))
private noncomputable def fr492:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 2))) (.v 0))
private noncomputable def fr493:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 17))) (.v 5))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 0)) (.v 1))
private noncomputable def fr495:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 13)) (.v 15)) (.v 14))
private noncomputable def fr496:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 9)) (.v 17))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 10)) (.v 18))
private noncomputable def fr498:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 14)) (.v 17)) (.v 15))
private noncomputable def fr499:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 10)) (.v 19))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 0))) (.v 17))
private noncomputable def fr501:FQ.R:=.le (.k 0) (.add (.v 6) (.mul 2 (.v 0)))
private noncomputable def fr502:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 13)) (.v 15))
private noncomputable def fr503:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 8)) (.v 16))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr505:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 6)) (.mul 22 (.v 8))) (.mul 5 (.v 4))) (.mul 6 (.v 2))) (.mul 5 (.v 9))) (.mul 58 (.v 0))) (.mul 8 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.mul 5 (.v 1)))
private noncomputable def fr506:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.v 5))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 12)) (.v 15)) (.v 13))
private noncomputable def fr508:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 17)) (.v 19))
private noncomputable def fr509:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def fr510:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 6) (.v 9)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr511:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 4)) (.v 6)) (.mul 4 (.v 7))) (.mul 4 (.v 3))) (.mul 4 (.v 1))) (.mul 3 (.v 2))) (.mul 2 (.v 8))) (.mul 26 (.v 0))) (.mul 8 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.neg (.k 1))
private noncomputable def fr512:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 0))) (.v 13))
private noncomputable def fr513:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 11)) (.mul 6 (.v 5)))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.add (.mul (-8) (.v 8)) (.mul 4 (.v 6)))
private noncomputable def fr516:FQ.R:=.le (.k 0) (.add (.neg (.k 8)) (.mul 4 (.v 8)))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 14)) (.mul 2 (.v 8)))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr519:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 4 (.v 14))) (.mul 2 (.v 8)))
private noncomputable def fr520:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 8 (.v 10))) (.mul 4 (.v 8)))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 12)) (.v 15))
private noncomputable def fr522:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 11)) (.v 16))
private noncomputable def fr523:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 2) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr524:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 14))
private noncomputable def fr525:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.mul 3 (.v 11))) (.v 16))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 17))
private noncomputable def fr527:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 12))) (.mul 2 (.v 17)))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.mul 8 (.v 15))) (.mul 2 (.v 1))) (.v 5))
private noncomputable def fr529:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 14)) (.v 13))
private noncomputable def fr530:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 4)) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr531:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.mul 8 (.v 16))) (.mul 2 (.v 1))) (.v 5))
private noncomputable def fr532:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 2 (.v 14))) (.v 13))
private noncomputable def fr533:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.v 5))
private noncomputable def fr534:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.mul 8 (.v 17))) (.mul 2 (.v 1))) (.v 5))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.add (.mul (-8) (.v 10)) (.mul 4 (.v 8)))
private noncomputable def fr536:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 15))
private noncomputable def fr537:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr538:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 11))) (.v 13))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.mul 8 (.v 17))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr540:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 7) (.v 10)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr541:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 14))) (.mul 8 (.v 19))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr542:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 2 (.v 17))) (.v 15))
private noncomputable def fr543:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 11)) (.v 16))
private noncomputable def fr544:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 16))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 0))) (.v 15))
private noncomputable def fr546:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.v 6))
private noncomputable def fr547:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 9)) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 15)))
private noncomputable def fr548:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 2 (.v 15))) (.v 14))
private noncomputable def fr549:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr550:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.mul 8 (.v 18))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr551:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 14)) (.v 17))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.mul 2 (.v 10))) (.mul 2 (.v 16))) (.v 8))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.mul (-4) (.v 8))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 16))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 12))
private noncomputable def fr556:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 19))
private noncomputable def fr557:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 8)) (.mul 8 (.v 9))) (.mul 8 (.v 3)))
private noncomputable def fr558:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 8)) (.v 16)) (.v 8))
private noncomputable def fr559:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 0))) (.v 15))
private noncomputable def fr560:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 8)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 15)))
private noncomputable def fr561:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 8)) (.mul 8 (.v 7))) (.mul 8 (.v 2)))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 8)) (.v 14)) (.v 6))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.mul (-4) (.v 6))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 18))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 14)) (.mul 6 (.v 8)))
private noncomputable def fr566:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 17)) (.v 18))
private noncomputable def fr567:FQ.R:=.le (.k 0) (.sub (.sub (.mul (-8) (.v 3)) (.mul 2 (.v 17))) (.mul 7 (.v 15)))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 7))) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr569:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 8)) (.mul 8 (.v 10))) (.mul 6 (.v 16))) (.v 15))
private noncomputable def fr570:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 10)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.mul 2 (.v 7))) (.mul 4 (.v 3))) (.mul 3 (.v 16))) (.v 8))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr573:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 6) (.v 10)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr574:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 15)) (.v 13))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 8)) (.mul 8 (.v 2))) (.mul 2 (.v 15))) (.mul 7 (.v 13)))
private noncomputable def fr576:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 12)) (.mul 6 (.v 7)))
private noncomputable def fr577:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 6))) (.mul 2 (.v 12))) (.v 14))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.mul (-4) (.v 7))
private noncomputable def fr579:FQ.R:=.le (.k 0) (.add (.add (.mul 8 (.v 9)) (.mul 6 (.v 15))) (.v 13))
private noncomputable def fr580:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.neg (.k 8)) (.mul 4 (.v 8))) (.mul 4 (.v 2))) (.mul 8 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 2))) (.v 1)) (.mul 2 (.v 8))) (.mul 2 (.v 11)))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.add (.sub (.v 6) (.mul 2 (.v 7))) (.v 1))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 2) (.v 1)) (.v 0)) (.mul 2 (.v 9))) (.mul 2 (.v 13))) (.v 3))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 9)) (.v 12))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 4)) (.mul 4 (.v 7))) (.v 11)) (.v 5))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 12)) (.v 10))
private noncomputable def fr587:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 9)) (.mul 6 (.v 5)))
private noncomputable def fr588:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 4))) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr589:FQ.R:=.le (.k 0) (.mul (-4) (.v 5))
private noncomputable def fr590:FQ.R:=.le (.k 0) (.add (.add (.mul 8 (.v 7)) (.mul 6 (.v 12))) (.v 10))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 12)) (.mul 6 (.v 6)))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.k 4) (.mul 4 (.v 8))) (.mul 4 (.v 2))) (.mul 8 (.v 12))) (.mul 2 (.v 14)))
private noncomputable def fr593:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 0))) (.v 12))
private noncomputable def fr594:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 9))) (.mul 2 (.v 11)))
private noncomputable def fr595:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 12)) (.v 13))
private noncomputable def fr596:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 10)) (.v 12))
private noncomputable def fr597:FQ.R:=.le (.k 0) (.add (.sub (.mul 4 (.v 8)) (.v 11)) (.v 6))
private noncomputable def fr598:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (-2) (.v 5)) (.mul 4 (.v 2))) (.mul 3 (.v 11))) (.v 6))
private noncomputable def fr599:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 10)) (.mul 6 (.v 6)))
private noncomputable def fr600:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 4)) (.v 5)) (.mul 4 (.v 6))) (.mul 4 (.v 3))) (.mul 4 (.v 1))) (.mul 3 (.v 2))) (.mul 2 (.v 7))) (.mul 26 (.v 0))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.neg (.k 1))
private noncomputable def fr601:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr602:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 2)) (.mul 2 (.v 9))) (.mul 2 (.v 12)))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 10)) (.v 13)) (.v 11))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 14))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 4)) (.mul 4 (.v 6))) (.mul 2 (.v 10))) (.v 12))
private noncomputable def fr606:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 13)) (.v 11))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 8)) (.mul 8 (.v 1))) (.mul 2 (.v 13))) (.mul 7 (.v 11)))
private noncomputable def fr608:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr609:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.mul 8 (.v 17))) (.mul 2 (.v 1))) (.v 5))
private noncomputable def fr610:FQ.R:=.le (.k 0) (.add (.mul (-4) (.v 13)) (.mul 6 (.v 7)))
private noncomputable def fr611:FQ.R:=.le (.k 0) (.sub (.mul (-8) (.v 8)) (.mul 8 (.v 2)))
private noncomputable def fr612:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr613:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 18))
private noncomputable def fr614:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 13)) (.v 18))
private noncomputable def fr615:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.mul 2 (.v 8))) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.sub (.sub (.k 4) (.v 14)) (.v 6))
private noncomputable def fr617:FQ.R:=.le (.k 0) (.add (.sub (.mul 2 (.v 10)) (.mul 2 (.v 16))) (.v 8))
private noncomputable def fr618:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.mul 2 (.v 10))) (.mul 2 (.v 3)))
private noncomputable def fr619:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 10)) (.mul 2 (.v 3)))
private noncomputable def fr620:FQ.R:=.le (.k 0) (.neg (.v 19))
private noncomputable def fr621:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 19))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 7)) (.mul 12 (.v 10))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 30 (.v 0))) (.mul 2 (.v 2)))
private noncomputable def fr624:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.mul 4 (.v 14))) (.mul 6 (.v 8)))
private noncomputable def fr625:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr626:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 4)) (.mul 2 (.v 0))) (.v 3))
private noncomputable def fr627:FQ.R:=.le (.k 0) (.sub (.neg (.v 4)) (.mul 2 (.v 5)))
private noncomputable def fr628:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 2)) (.v 9)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr629:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr630:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 11)))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 6)) (.mul 2 (.v 9)))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 13)) (.v 18))
private noncomputable def fr633:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr634:FQ.R:=.le (.k 0) (.sub (.add (.sub (.k 4) (.mul 4 (.v 8))) (.mul 4 (.v 2))) (.mul 2 (.v 14)))
private noncomputable def fr635:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr636:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr637:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 11))
private noncomputable def fr638:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 10)) (.v 12))
private noncomputable def fr639:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 12))
private noncomputable def fr640:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 8)) (.mul 4 (.v 7))) (.mul 4 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 3))
private noncomputable def fr642:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 4)) (.v 2)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr643:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.v 9)) (.v 5))
private noncomputable def fr644:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 17))
private noncomputable def fr645:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 10)))
private noncomputable def fr646:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 18))) (.v 5))
private noncomputable def fr647:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 6)) (.mul 22 (.v 9))) (.mul 5 (.v 4))) (.mul 6 (.v 2))) (.mul 5 (.v 10))) (.mul 58 (.v 0))) (.mul 8 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.mul 5 (.v 1)))
private noncomputable def fr648:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 9)) (.v 18))
private noncomputable def fr649:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 4)) (.mul 20 (.v 6))) (.mul 3 (.v 3))) (.mul 6 (.v 1))) (.mul 2 (.v 2))) (.v 7)) (.mul 50 (.v 0))) (.mul 2 (.v 8)))
private noncomputable def fr650:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 10)) (.v 13)) (.v 11))
private noncomputable def fr651:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 10)) (.v 12))
private noncomputable def fr652:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 7))) (.mul 3 (.v 3))) (.mul 6 (.v 1))) (.mul 2 (.v 2))) (.v 8)) (.mul 50 (.v 0))) (.mul 2 (.v 9)))
private noncomputable def fr653:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 5)) (.mul 2 (.v 0))) (.v 4))
private noncomputable def fr654:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 11)) (.v 13)) (.v 12))
private noncomputable def fr655:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 8))
private noncomputable def fr656:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 7))
private noncomputable def fr657:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 1)) (.v 2)) (.v 7)) (.v 0))
private noncomputable def fr658:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 11))
private noncomputable def fr659:FQ.R:=.le (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 8 (.v 6)) (.v 7)) (.mul 4 (.v 8))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 9))) (.mul 26 (.v 0))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.neg (.k 1))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 9))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 4))
private noncomputable def fr662:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 7) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 6)) (.v 7)) (.mul 10 (.v 8))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.v 4)) (.mul 3 (.v 9))) (.mul 31 (.v 0))) (.mul 3 (.v 2)))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 6)) (.mul 2 (.v 7))) (.mul 7 (.v 8))) (.mul 3 (.v 5))) (.mul 5 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 9))) (.mul 33 (.v 0))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 2))) (.v 13))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 7)) (.mul 20 (.v 10))) (.mul 3 (.v 5))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 11)) (.mul 50 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr666:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 8))
private noncomputable def fr667:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 2)) (.v 3)) (.v 8)) (.v 0))
private noncomputable def fr668:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 7))) (.mul 3 (.v 4))) (.mul 6 (.v 2))) (.mul 2 (.v 3))) (.v 8)) (.mul 50 (.v 0))) (.mul 2 (.v 9)))
private noncomputable def fr669:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 5)) (.mul 12 (.v 7))) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 30 (.v 0))) (.mul 2 (.v 1)))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 9)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 19))) (.mul 2 (.v 6)))
private noncomputable def fr671:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 13)) (.v 16)) (.v 14))
private noncomputable def fr672:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 6)) (.mul 2 (.v 7))) (.mul 7 (.v 8))) (.mul 3 (.v 4))) (.mul 5 (.v 2))) (.mul 3 (.v 3))) (.mul 2 (.v 9))) (.mul 33 (.v 0))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 1))) (.v 13))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 5)) (.mul 22 (.v 8))) (.mul 5 (.v 4))) (.mul 6 (.v 2))) (.mul 5 (.v 9))) (.mul 58 (.v 0))) (.mul 8 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.mul 5 (.v 1)))
private noncomputable def fr674:FQ.R:=.le (.k 0) (.sub (.neg (.v 8)) (.v 3))
private noncomputable def fr675:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 1)) (.v 8)) (.v 3))
private noncomputable def fr676:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 1)) (.v 10)) (.v 4))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 4))
private noncomputable def fr678:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 13)) (.v 16))
private noncomputable def fr679:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 3))) (.v 0))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 6)) (.v 8)) (.mul 10 (.v 9))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.v 4)) (.mul 3 (.v 10))) (.mul 31 (.v 0))) (.mul 3 (.v 2)))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 2 (.v 16))) (.v 14))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.add (.neg (.k 8)) (.mul 4 (.v 6)))
private noncomputable def fr683:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 12))) (.v 6))
private noncomputable def fr684:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 8)) (.mul 4 (.v 14))) (.mul 2 (.v 8)))
private noncomputable def fr685:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 4) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr686:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 0))) (.v 9))
private noncomputable def fr687:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 10))
private noncomputable def fr688:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 4))) (.v 10))
private noncomputable def fr689:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 8)) (.v 9))
private noncomputable def fr690:FQ.R:=.le (.k 0) (.sub (.mul (-4) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def fr691:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 4) (.v 3)) (.v 0)) (.v 1)) (.v 4))
private noncomputable def fr692:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 0)))
private noncomputable def fr693:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.mul 2 (.v 3))) (.v 7))
private noncomputable def fr694:FQ.R:=.le (.k 0) (.sub (.mul (-4) (.v 13)) (.mul 2 (.v 7)))
private noncomputable def fr695:FQ.R:=.le (.k 0) (.add (.neg (.k 8)) (.mul 4 (.v 7)))
private noncomputable def fr696:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr697:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.mul 2 (.v 3))) (.v 8))
private noncomputable def fr698:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 16)) (.v 15))
private noncomputable def fr699:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 17)) (.v 15))
private noncomputable def fr700:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 8))
private noncomputable def fr701:FQ.R:=.le (.k 0) (.add (.v 16) (.v 8))
private noncomputable def fr702:FQ.R:=.le (.k 0) (.sub (.mul (-4) (.v 14)) (.mul 2 (.v 8)))
private noncomputable def fr703:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 19))) (.mul 3 (.v 6)))
private noncomputable def fr704:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 6) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 8))) (.mul 2 (.v 10)))
private noncomputable def fr705:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 9))) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr706:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 9))) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr707:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 7)) (.mul 4 (.v 8))) (.v 11))
private noncomputable def fr708:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 9)) (.v 10))
private noncomputable def fr709:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 8 (.v 4))) (.mul 4 (.v 8)))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 11))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.sub (.mul 8 (.v 4)) (.mul 4 (.v 8)))
private noncomputable def fr712:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 4)) (.v 16)) (.v 8))
private noncomputable def fr713:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 13)) (.v 16))
private noncomputable def fr714:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 4)) (.v 10))
private noncomputable def fr715:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 5)) (.v 11))
private noncomputable def fr716:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 17 (.v 7)) (.mul 22 (.v 9))) (.mul 5 (.v 5))) (.mul 6 (.v 3))) (.mul 5 (.v 10))) (.mul 58 (.v 0))) (.mul 8 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.mul 5 (.v 2)))
private noncomputable def fr717:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 10) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr718:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 6)) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr719:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 16)) (.v 8))
private noncomputable def fr720:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 12)) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr721:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 6)) (.mul 12 (.v 8))) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 30 (.v 0))) (.mul 2 (.v 1)))
private noncomputable def fr722:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr723:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr724:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 7)) (.mul 2 (.v 8))) (.mul 7 (.v 9))) (.mul 3 (.v 5))) (.mul 5 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 10))) (.mul 33 (.v 0))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 2))) (.v 14))
private noncomputable def fr725:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.v 6))
private noncomputable def fr726:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.v 6))
private noncomputable def fr727:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 13))) (.mul 8 (.v 16))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr728:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 16))) (.v 6))
private noncomputable def fr729:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 5)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr730:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 16))
private noncomputable def fr731:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 12)) (.v 16))
private noncomputable def fr732:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.mul 3 (.v 14))) (.v 6))
private noncomputable def fr733:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 2 (.v 1))) (.v 0))
private noncomputable def fr734:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 1)) (.v 0))
private noncomputable def fr735:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 17))) (.v 6))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 13)) (.v 17))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 13)) (.v 18))
private noncomputable def fr738:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 6)) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr739:FQ.R:=.le (.k 0) (.add (.v 2) (.v 0))
private noncomputable def fr740:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 12)) (.v 15))
private noncomputable def fr741:FQ.R:=.le (.k 0) (.add (.add (.mul 2 (.v 12)) (.v 13)) (.mul 2 (.v 6)))
private noncomputable def fr742:FQ.R:=.le (.k 0) (.mul (-4) (.v 12))
private noncomputable def fr743:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 12)) (.v 15))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 6)) (.mul 12 (.v 9))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 10))) (.mul 30 (.v 0))) (.mul 2 (.v 2)))
private noncomputable def fr745:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 8)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 7)))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 13)) (.v 16))
private noncomputable def fr747:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.mul 4 (.v 12)))
private noncomputable def fr748:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 11)) (.v 14))
private noncomputable def fr749:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 18))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 13)) (.v 16))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 7)))
private noncomputable def fr752:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 14))
private noncomputable def fr753:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 15))) (.mul 3 (.v 5)))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 13)) (.v 15))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 9)) (.mul 4 (.v 10))) (.v 14))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 15))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 11)) (.mul 2 (.v 7)))
private noncomputable def fr758:FQ.R:=.le (.k 0) (.sub (.neg (.v 10)) (.v 1))
private noncomputable def fr759:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 11)) (.v 13))
private noncomputable def fr760:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 16)) (.v 14))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 1)) (.v 12)) (.v 1))
private noncomputable def fr762:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 14)) (.v 16))
private noncomputable def fr763:FQ.R:=.le (.k 0) (.sub (.mul 8 (.v 16)) (.mul 4 (.v 8)))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 16))) (.mul 3 (.v 5)))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 8 (.v 16))) (.mul 4 (.v 8)))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 17))) (.mul 3 (.v 5)))
private noncomputable def fr768:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 11)) (.v 17))
private noncomputable def fr769:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 7)) (.mul 20 (.v 9))) (.mul 3 (.v 5))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 10)) (.mul 50 (.v 0))) (.mul 2 (.v 11)))
private noncomputable def fr770:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 17))) (.mul 3 (.v 6)))
private noncomputable def fr771:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 5 (.v 11))) (.v 15))
private noncomputable def fr772:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 12)) (.v 14))
private noncomputable def fr773:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 2))
private noncomputable def fr774:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 0))) (.v 12))
private noncomputable def fr775:FQ.R:=.le (.k 0) (.add (.v 4) (.mul 2 (.v 0)))
private noncomputable def fr776:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 11))
private noncomputable def fr777:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 10)) (.v 12))
private noncomputable def fr778:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 15))) (.v 4))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 2)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 15))) (.v 4))
private noncomputable def fr780:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 2)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 15))) (.v 4))
private noncomputable def fr781:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 11)) (.v 14))
private noncomputable def fr782:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 5 (.v 0))) (.v 1))
private noncomputable def fr783:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 2)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 14))) (.v 4))
private noncomputable def fr784:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 11)) (.v 13))
private noncomputable def fr785:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.v 4) (.mul 2 (.v 2))) (.v 0)) (.mul 4 (.v 15))) (.v 1)) (.v 5))
private noncomputable def fr786:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 4) (.v 10)) (.v 12)) (.v 11))
private noncomputable def fr787:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 12)) (.v 13))
private noncomputable def fr788:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr789:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 10)) (.v 13))
private noncomputable def fr790:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 10)) (.v 0))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 5 (.v 12))) (.v 16))
private noncomputable def fr792:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 13)) (.v 16))
private noncomputable def fr793:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 5 (.v 9))) (.v 13))
private noncomputable def fr794:FQ.R:=.le (.k 0) (.add (.v 10) (.v 13))
private noncomputable def fr795:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 15))) (.v 5))
private noncomputable def fr796:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 6)) (.v 7)) (.mul 10 (.v 8))) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.v 3)) (.mul 3 (.v 9))) (.mul 31 (.v 0))) (.mul 3 (.v 1)))
private noncomputable def fr797:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 7)) (.v 8))
private noncomputable def fr798:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 3 (.v 0))) (.v 11))
private noncomputable def fr799:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 9)) (.v 10))
private noncomputable def fr800:FQ.R:=.le (.k 0) (.add (.v 6) (.v 7))
private noncomputable def fr801:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 2)) (.v 3)) (.v 0)) (.v 1)) (.v 4))
private noncomputable def fr802:FQ.R:=.le (.k 0) (.sub (.neg (.v 5)) (.mul 2 (.v 6)))
private noncomputable def fr803:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 14))) (.mul 2 (.v 19))) (.v 6))
private noncomputable def fr804:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 14)) (.v 8))
private noncomputable def fr805:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 13)) (.v 19))
private noncomputable def fr806:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 17))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 2)) (.v 17))
private noncomputable def fr808:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 13))) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr809:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 2)) (.v 18))
private noncomputable def fr810:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 9)))
private noncomputable def fr811:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 4))) (.v 11))
private noncomputable def fr812:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 2)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 12))) (.v 4))
private noncomputable def fr813:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 2)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 12))) (.v 4))
private noncomputable def fr814:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 6)) (.mul 4 (.v 7))) (.v 11))
private noncomputable def fr815:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 8)) (.v 10))
private noncomputable def fr816:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 12))
private noncomputable def fr817:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 8)) (.v 9))
private noncomputable def fr818:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 8))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 14)) (.v 17))
private noncomputable def fr820:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 17))
private noncomputable def fr821:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 0))) (.v 10))
private noncomputable def fr822:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 6))) (.v 11))
private noncomputable def fr823:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 9))) (.mul 2 (.v 12))) (.v 6))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 9))) (.mul 2 (.v 12))) (.v 6))
private noncomputable def fr825:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 9))) (.mul 8 (.v 12))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr826:FQ.R:=.le (.k 0) (.sub (.mul (-4) (.v 9)) (.mul 2 (.v 8)))
private noncomputable def fr827:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 12))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.v 5))
private noncomputable def fr829:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 17))
private noncomputable def fr830:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 4) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 17))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 9) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.v 6))
private noncomputable def fr834:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 15))) (.v 6))
private noncomputable def fr835:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 14)) (.v 15))
private noncomputable def fr836:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.mul 8 (.v 15))) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr837:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 15))
private noncomputable def fr838:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 12)) (.v 13))
private noncomputable def fr839:FQ.R:=.le (.k 0) (.sub (.mul (-4) (.v 12)) (.mul 2 (.v 8)))
private noncomputable def fr840:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 3)) (.v 15))
private noncomputable def fr841:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 11))) (.v 4))
private noncomputable def fr842:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 2)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 11))) (.v 4))
private noncomputable def fr843:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 2)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 11))) (.v 4))
private noncomputable def fr844:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 10)) (.v 11))
private noncomputable def fr845:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 11))
private noncomputable def fr846:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 6)) (.v 3)) (.v 0)) (.v 1)) (.v 4))
private noncomputable def fr847:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 8)) (.v 10))
private noncomputable def fr848:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.v 5))
private noncomputable def fr849:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.v 5))
private noncomputable def fr850:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fr851:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 11)) (.v 12))
private noncomputable def fr852:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 0))) (.mul 4 (.v 9))) (.mul 8 (.v 12))) (.mul 2 (.v 1))) (.v 5))
private noncomputable def fr853:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 9)) (.v 11))
private noncomputable def fr854:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 2)) (.mul 2 (.v 14)))
private noncomputable def fr855:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 7) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 9))) (.mul 2 (.v 11)))
private noncomputable def fr856:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.v 6))
private noncomputable def fr857:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 10))) (.mul 2 (.v 13))) (.v 6))
private noncomputable def fr858:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 13))
private noncomputable def fr859:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 11)))
private noncomputable def fr860:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 10)) (.v 11))
private noncomputable def fr861:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 13))
private noncomputable def fr862:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 10)) (.v 12))
private noncomputable def fr863:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 11)) (.v 15))
private noncomputable def fr864:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 11)) (.v 15))
private noncomputable def fr865:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 5 (.v 12))) (.v 17))
private noncomputable def fr866:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 3)) (.mul 2 (.v 0))) (.mul 2 (.v 16))) (.mul 2 (.v 5)))
private noncomputable def fr867:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 16))) (.v 5))
private noncomputable def fr868:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 11)) (.v 16))
private noncomputable def fr869:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 3)) (.mul 2 (.v 0))) (.mul 2 (.v 17))) (.mul 2 (.v 5)))
private noncomputable def fr870:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.v 11)) (.v 6))
private noncomputable def fr871:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 14))) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr872:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 6))
private noncomputable def fr873:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.v 5))
private noncomputable def fr874:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.v 5))
private noncomputable def fr875:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr876:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 0)) (.mul 4 (.v 16))) (.v 1)) (.v 6))
private noncomputable def fr877:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 13)) (.v 15))
private noncomputable def fr878:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 12)) (.v 14))
private noncomputable def fr879:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 8)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 17))) (.mul 2 (.v 6)))
private noncomputable def fr880:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.v 10)) (.v 6))
private noncomputable def fr881:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 13)) (.v 15))
private noncomputable def fr882:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 0)) (.mul 4 (.v 18))) (.v 1)) (.v 6))
private noncomputable def fr883:FQ.R:=.le (.k 0) (.sub (.neg (.v 10)) (.v 4))
private noncomputable def fr884:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr885:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 7)))
private noncomputable def fr886:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 12))
private noncomputable def fr887:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 13))) (.mul 3 (.v 5)))
private noncomputable def fr888:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 9)) (.mul 4 (.v 10))) (.v 12))
private noncomputable def fr889:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 13))
private noncomputable def fr890:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 7))
private noncomputable def fr891:FQ.R:=.le (.k 0) (.sub (.v 7) (.mul 2 (.v 3)))
private noncomputable def fr892:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr893:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 7))
private noncomputable def fr894:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.v 8))
private noncomputable def fr895:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 13)) (.v 19))
private noncomputable def fr896:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 9) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr897:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 4)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr898:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 12))) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 17))
private noncomputable def fr900:FQ.R:=.le (.k 0) (.add (.sub (.mul (-4) (.v 10)) (.mul 4 (.v 11))) (.v 16))
private noncomputable def fr901:FQ.R:=.le (.k 0) (.add (.sub (.neg (.v 9)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr902:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 19))) (.v 6))
private noncomputable def fr903:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 2)) (.v 9)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr904:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 1))) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr905:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.mul 3 (.v 2))) (.mul 2 (.v 0))) (.mul 2 (.v 4))) (.v 14))
private noncomputable def fr906:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 5)) (.v 4)) (.v 0)) (.mul 2 (.v 14))) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr907:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 13)) (.v 17))
private noncomputable def fr908:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 4)) (.mul 2 (.v 6))) (.mul 4 (.v 2))) (.mul 4 (.v 9)))
private noncomputable def fr909:FQ.R:=.le (.k 0) (.add (.sub (.mul 2 (.v 7)) (.mul 4 (.v 3))) (.mul 4 (.v 11)))
private noncomputable def fr910:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 6))) (.v 5))
private noncomputable def fr911:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 7))
private noncomputable def fr912:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.v 6))
private noncomputable def fr913:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.mul 2 (.v 2))) (.mul 4 (.v 1))) (.mul 2 (.v 4)))
private noncomputable def fr914:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.v 3))
private noncomputable def fr915:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def fr916:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 10)) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 17)))
private noncomputable def fr917:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr918:FQ.R:=.le (.k 0) (.sub (.mul 4 (.v 3)) (.mul 2 (.v 8)))
private noncomputable def fr919:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 14)) (.v 1))
private noncomputable def fr920:FQ.R:=.le (.k 0) (.add (.v 14) (.v 1))
private noncomputable def fr921:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr922:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fr923:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr924:FQ.R:=.le (.k 0) (.add (.v 6) (.v 16))
private noncomputable def fr925:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.v 7))
private noncomputable def fr926:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 4 (.v 3))) (.mul 2 (.v 8)))
private noncomputable def fr927:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 11))
private noncomputable def fr928:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 3)) (.v 11))
private noncomputable def fr929:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 8 (.v 18))) (.mul 4 (.v 8)))
private noncomputable def fr930:FQ.R:=.le (.k 0) (.sub (.mul 8 (.v 18)) (.mul 4 (.v 8)))
private noncomputable def fr931:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 11)) (.v 0))
private noncomputable def fr932:FQ.R:=.le (.k 0) (.add (.mul (-5) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def fr933:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3)))
private noncomputable def fr934:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 0))
private noncomputable def fr935:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.v 5))
private noncomputable def fr936:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 8))) (.v 7))
private noncomputable def fr937:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 8))) (.mul 3 (.v 4))) (.mul 6 (.v 2))) (.mul 2 (.v 3))) (.v 9)) (.mul 50 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr938:FQ.R:=.le (.k 0) (.add (.mul 2 (.v 12)) (.v 6))
private noncomputable def fr939:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 16)) (.v 8))
private noncomputable def fr940:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 7)) (.v 8)) (.mul 10 (.v 9))) (.mul 2 (.v 5))) (.mul 4 (.v 3))) (.v 4)) (.mul 3 (.v 10))) (.mul 31 (.v 0))) (.mul 3 (.v 2)))
private noncomputable def fr941:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 12)) (.v 17))
private noncomputable def fr942:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 14)) (.v 6))
private noncomputable def fr943:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.mul 2 (.v 4))) (.v 8))
private noncomputable def fr944:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 11)) (.v 18))
private noncomputable def fr945:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr946:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 3)) (.v 6))
private noncomputable def fr947:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 8)) (.mul 2 (.v 15))) (.v 13))
private noncomputable def fr948:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 10) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr949:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 9)) (.v 1))
private noncomputable def fr950:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.mul 2 (.v 14))) (.v 6))
private noncomputable def fr951:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 0))) (.v 8))
private noncomputable def fr952:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr953:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 4))) (.v 9))
private noncomputable def fr954:FQ.R:=.le (.k 0) (.add (.sub (.mul (-2) (.v 5)) (.mul 2 (.v 7))) (.mul 3 (.v 6)))
private noncomputable def fr955:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 10) (.v 3)) (.v 0)) (.v 1)) (.v 4))
private noncomputable def fr956:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 7)) (.v 8))
private noncomputable def fr957:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 5)) (.mul 12 (.v 8))) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 30 (.v 0))) (.mul 2 (.v 1)))
private noncomputable def fr958:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 6))
private noncomputable def fr959:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 9))
private noncomputable def fr960:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 4)) (.mul 2 (.v 5))) (.mul 2 (.v 12))) (.mul 3 (.v 6)))
private noncomputable def fr961:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 0))
private noncomputable def fr962:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 1))
private noncomputable def fr963:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 14))
private noncomputable def fr964:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr965:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 8)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 18))) (.mul 2 (.v 6)))
private noncomputable def fr966:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 12) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr967:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 14)) (.v 17))
private noncomputable def fr968:FQ.R:=.le (.k 0) (.add (.mul 2 (.v 13)) (.v 15))
private noncomputable def fr969:FQ.R:=.le (.k 0) (.add (.add (.mul 2 (.v 14)) (.v 15)) (.mul 2 (.v 8)))
private noncomputable def fr970:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 12)) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr971:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 8)) (.mul 8 (.v 8))) (.mul 6 (.v 14))) (.v 13))
private noncomputable def fr972:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 9) (.mul 2 (.v 5))) (.v 4)) (.mul 2 (.v 13))) (.mul 2 (.v 15)))
private noncomputable def fr973:FQ.R:=.le (.k 0) (.add (.sub (.mul (-2) (.v 7)) (.mul 2 (.v 14))) (.mul 3 (.v 8)))
private noncomputable def fr974:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 14)) (.v 15))
private noncomputable def fr975:FQ.R:=.le (.k 0) (.mul (-4) (.v 14))
private noncomputable def fr976:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr977:FQ.R:=.le (.k 0) (.add (.sub (.mul (-2) (.v 5)) (.mul 2 (.v 12))) (.mul 3 (.v 6)))
private noncomputable def fr978:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr979:FQ.R:=.le (.k 0) (.add (.add (.mul 8 (.v 8)) (.mul 6 (.v 15))) (.v 13))
private noncomputable def fr980:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 4)) (.mul 2 (.v 7))) (.mul 2 (.v 14))) (.mul 3 (.v 8)))
private noncomputable def fr981:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 3))) (.v 2)) (.mul 2 (.v 9))) (.mul 2 (.v 12)))
private noncomputable def fr982:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr983:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 2 (.v 1)))
private noncomputable def fr984:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.mul 4 (.v 10)))
private noncomputable def fr985:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 12))
private noncomputable def fr986:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 8)) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 8)))
private noncomputable def fr987:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr988:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 14)) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr989:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 14)) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr990:FQ.R:=.le (.k 0) (.sub (.neg (.v 16)) (.v 8))
private noncomputable def fr991:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 9)) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 16)))
private noncomputable def fr992:FQ.R:=.le (.k 0) (.sub (.neg (.v 15)) (.v 7))
private noncomputable def fr993:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 9)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 16)))
private noncomputable def fr994:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 14)) (.v 16))
private noncomputable def fr995:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 7) (.v 9)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr996:FQ.R:=.le (.k 0) (.mul (-8) (.v 3))
private noncomputable def fr997:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr998:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 3))) (.v 6))
private noncomputable def fr999:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 4)) (.v 5))
private noncomputable def fr1000:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 4))
private noncomputable def fr1001:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 4) (.v 2)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr1002:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.mul 2 (.v 2))) (.v 6))
private noncomputable def fr1003:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.k 8)) (.mul 8 (.v 10))) (.mul 6 (.v 17))) (.v 15))
private noncomputable def fr1004:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 6))
private noncomputable def fr1005:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 12)) (.v 16))
private noncomputable def fr1006:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.mul 3 (.v 13))) (.v 19))
private noncomputable def fr1007:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 11)) (.v 16))
private noncomputable def fr1008:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 8)) (.mul 4 (.v 12))) (.mul 2 (.v 6)))
private noncomputable def fr1009:FQ.R:=.le (.k 0) (.sub (.neg (.v 14)) (.v 6))
private noncomputable def fr1010:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.k 4)) (.mul 2 (.v 8))) (.v 6))
private noncomputable def fr1011:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 2)) (.v 3))
private noncomputable def fr1012:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.mul 3 (.v 13))) (.v 18))
private noncomputable def fr1013:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 16))
private noncomputable def fr1014:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 17))
private noncomputable def fr1015:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 15))
private noncomputable def fr1016:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 7) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 9))) (.mul 2 (.v 11)))
private noncomputable def fr1017:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 8)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 12)))
private noncomputable def fr1018:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 2 (.v 10))) (.v 6))
private noncomputable def fr1019:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 9)) (.v 13))
private noncomputable def fr1020:FQ.R:=.le (.k 0) (.sub (.neg (.v 11)) (.v 6))
private noncomputable def fr1021:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 12))) (.v 5))
private noncomputable def fr1022:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 7)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 11)))
private noncomputable def fr1023:FQ.R:=.le (.k 0) (.sub (.mul (-3) (.v 8)) (.v 12))
private noncomputable def fr1024:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 10)) (.v 13))
private noncomputable def fr1025:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.k 14) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr1026:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 6)) (.v 2)) (.v 0)) (.v 1)) (.v 3))
private noncomputable def fr1027:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 16)) (.v 5)) (.v 0)) (.v 1)) (.v 6))
private noncomputable def fr1028:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.k 16)) (.v 4)) (.v 0)) (.v 1)) (.v 5))
private noncomputable def fr1029:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.v 4) (.mul 2 (.v 2))) (.v 0)) (.mul 4 (.v 16))) (.v 1)) (.v 5))
private noncomputable def fr1030:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 18))
private noncomputable def fr1031:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 4)) (.mul 2 (.v 7))) (.mul 4 (.v 3))) (.mul 4 (.v 11)))
private noncomputable def fr1032:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 3)) (.v 19))
private noncomputable def fr1033:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.mul 5 (.v 13))) (.v 18))
private noncomputable def fr1034:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 16))
private noncomputable def fr1035:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 14))) (.v 5))
private noncomputable def fr1036:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 14))) (.v 5))
private noncomputable def fr1037:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 14))) (.v 5))
private noncomputable def fr1038:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 13)) (.v 14))
private noncomputable def fr1039:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 14))
private noncomputable def fr1040:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 11)) (.v 12))
private noncomputable def fr1041:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 19))
private noncomputable def fr1042:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 18))
private noncomputable def fr1043:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 2)) (.v 9))
private noncomputable def fr1044:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 10)) (.v 17))
private noncomputable def fr1045:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 7))
private noncomputable def fr1046:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr1047:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 10))
private noncomputable def fr1048:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr1049:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr1050:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 8))) (.mul 2 (.v 11)))
private noncomputable def fr1051:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 2)) (.v 6))
private noncomputable def fr1052:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 7)) (.v 11))
private noncomputable def fr1053:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.v 6) (.mul 2 (.v 4))) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 12)))
private noncomputable def fr1054:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 3)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr1055:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 3)) (.v 0)) (.mul 2 (.v 11))) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr1056:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul (-4) (.v 7)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 13)))
private noncomputable def fr1057:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 0))) (.mul 4 (.v 11))) (.mul 8 (.v 15))) (.mul 2 (.v 1))) (.v 5))
private noncomputable def fr1058:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 2)) (.v 8))
private noncomputable def fr1059:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 1)) (.v 9)) (.v 15))
private noncomputable def fr1060:FQ.R:=.le (.k 0) (.sub (.mul 5 (.v 13)) (.v 18))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9],[4,4,4,6,2,1,1,1,2,8]⟩,⟨[fr0,fr39,fr12,fr13,fr40,fr41,fr42,fr43,fr44,fr24],[1,4,1,1,1,1,1,1,2,2]⟩,⟨[fr0,fr1,fr384,fr385,fr184,fr190,fr386,fr387,fr213],[4,3,1,1,4,0,4,4,4]⟩,⟨[fr5,fr872,fr0,fr199,fr873,fr874,fr875,fr56,fr738],[1,1,1,1,0,1,1,4,1]⟩,⟨[fr23,fr124,fr87,fr152,fr48,fr935,fr76,fr773,fr936],[12,8,12,4,1,1,1,16,2]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr9,fr409,fr553],[8,6,8,6,2,2,2,8,2,1]⟩]
private theorem frk0:FQ.allOk 9 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25],[2,2,20,23,6,3,3,1,8,16,14,4,2,4,5,2]⟩,⟨[fr10,fr82,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr20,fr21,fr22,fr23,fr47,fr25],[2,16,2,12,15,6,3,3,1,8,14,4,2,4,3,2]⟩,⟨[fr10,fr83,fr82,fr11,fr84,fr13,fr14,fr15,fr16,fr85,fr17,fr18,fr20,fr21,fr22,fr86],[2,20,16,6,26,3,6,3,3,4,1,8,14,4,2,13]⟩,⟨[fr124,fr47,fr48,fr49,fr74,fr187,fr188,fr189,fr190,fr191,fr192,fr81,fr168,fr178,fr193],[4,2,2,6,1,1,1,0,2,4,2,1,2,2,1]⟩,⟨[fr10,fr11,fr107,fr84,fr13,fr14,fr203,fr15,fr16,fr204,fr205,fr206,fr19,fr185],[1,2,8,2,2,2,6,1,2,6,8,4,8,2]⟩,⟨[fr179,fr83,fr124,fr87,fr152,fr84,fr14,fr207,fr208,fr209,fr18,fr210,fr21,fr19,fr211,fr185],[10,6,16,2,2,4,22,1,9,8,24,2,12,48,18,14]⟩,⟨[fr10,fr82,fr107,fr235,fr13,fr14,fr204,fr236,fr210,fr237,fr183,fr206,fr23,fr178,fr238],[1,10,8,6,4,4,4,1,2,4,2,2,4,2,4]⟩,⟨[fr10,fr107,fr84,fr13,fr14,fr16,fr204,fr236,fr249,fr213,fr19,fr250,fr206,fr23,fr185],[1,6,2,8,2,1,4,3,4,1,8,1,2,2,2]⟩,⟨[fr10,fr82,fr107,fr84,fr14,fr16,fr204,fr236,fr249,fr213,fr259,fr250,fr206,fr23,fr185],[1,8,14,2,2,1,4,7,8,17,8,1,2,2,10]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr47,fr48,fr49,fr240,fr51,fr150,fr101,fr267,fr103],[2,16,12,12,1,4,4,8,4,8,2,4,12,3,8]⟩,⟨[fr10,fr84,fr12,fr13,fr14,fr203,fr15,fr16,fr291,fr292,fr183,fr293,fr166,fr19],[1,2,2,4,8,4,1,2,0,2,6,2,2,8]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr49,fr240,fr150,fr200,fr357,fr270,fr358,fr359,fr184,fr304],[2,16,20,20,24,4,4,16,4,18,12,4,5,20,28,4]⟩,⟨[fr10,fr11,fr107,fr84,fr13,fr14,fr203,fr15,fr16,fr19,fr205,fr390,fr293,fr47,fr166],[1,2,6,2,2,2,4,1,2,8,6,6,2,2,6]⟩,⟨[fr10,fr83,fr82,fr11,fr84,fr426,fr12,fr13,fr14,fr15,fr17,fr18,fr20,fr21,fr427],[2,4,16,10,2,2,16,16,10,5,3,8,18,4,3]⟩,⟨[fr10,fr82,fr430,fr68,fr426,fr12,fr13,fr14,fr15,fr204,fr431,fr432,fr206,fr433,fr49],[3,24,4,4,6,24,24,14,3,12,2,2,6,10,18]⟩,⟨[fr10,fr83,fr82,fr84,fr426,fr12,fr13,fr14,fr15,fr17,fr18,fr21,fr20,fr439,fr440],[2,4,16,2,2,16,16,10,5,3,8,4,20,2,3]⟩,⟨[fr10,fr83,fr82,fr11,fr84,fr426,fr12,fr13,fr14,fr15,fr17,fr18,fr20,fr21,fr427],[2,4,16,10,2,2,16,16,10,5,3,8,18,4,3]⟩,⟨[fr10,fr83,fr11,fr235,fr426,fr12,fr13,fr476,fr16,fr477,fr19,fr478,fr20,fr479],[2,6,8,2,6,5,8,8,3,2,16,4,8,2]⟩,⟨[fr10,fr82,fr426,fr12,fr13,fr14,fr476,fr15,fr17,fr480,fr20,fr440],[1,8,2,6,6,4,2,2,1,2,8,1]⟩,⟨[fr10,fr83,fr82,fr84,fr426,fr12,fr13,fr14,fr15,fr16,fr17,fr481,fr478,fr20,fr440],[2,2,16,2,2,15,16,8,4,1,2,8,4,16,2]⟩,⟨[fr10,fr83,fr11,fr68,fr426,fr14,fr203,fr15,fr16,fr485,fr19,fr205,fr293,fr185,fr486],[4,4,8,4,8,8,32,4,1,1,32,16,8,8,16]⟩,⟨[fr45,fr46,fr23,fr124,fr87,fr99,fr173,fr48,fr49,fr240,fr51,fr150,fr232,fr388,fr270],[3,24,22,22,6,2,4,4,24,20,3,4,18,8,6]⟩,⟨[fr511,fr83,fr11,fr107,fr68,fr426,fr14,fr512,fr15,fr204,fr19,fr205,fr513,fr514],[2,4,4,12,4,4,4,16,2,4,16,12,6,1]⟩,⟨[fr375,fr83,fr124,fr87,fr12,fr173,fr49,fr476,fr51,fr376,fr35,fr388,fr157,fr270,fr515],[20,264,128,40,104,40,40,128,20,32,160,48,4,40,15]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr230,fr49,fr51,fr101,fr231,fr35,fr267,fr510,fr529,fr530],[2,8,6,1,18,12,4,2,20,6,16,3,16,16,22]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr230,fr49,fr51,fr101,fr231,fr35,fr267,fr510,fr529,fr530],[2,8,6,1,18,12,4,2,20,6,16,3,16,16,22]⟩,⟨[fr600,fr83,fr430,fr107,fr230,fr512,fr601,fr602,fr603,fr56,fr604,fr20,fr605,fr606,fr607],[1,2,2,26,6,8,3,2,6,8,26,2,4,11,1]⟩,⟨[fr10,fr82,fr11,fr13,fr14,fr476,fr15,fr16,fr652,fr17,fr172,fr478,fr47,fr56,fr211,fr20],[38,296,64,9,96,152,48,9,4,10,102,76,83,72,20,168]⟩,⟨[fr179,fr124,fr87,fr666,fr14,fr476,fr207,fr208,fr669,fr210,fr480,fr19,fr211,fr185],[3,4,2,2,12,6,4,3,2,2,6,24,6,4]⟩,⟨[fr45,fr46,fr0,fr152,fr230,fr173,fr48,fr49,fr240,fr51,fr150,fr492,fr504,fr400,fr5,fr674],[3,24,5,4,9,15,8,6,6,3,3,10,5,6,10,18]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr230,fr173,fr48,fr49,fr240,fr51,fr101,fr504,fr56,fr388],[1,8,6,4,2,4,6,2,2,6,1,2,2,6,4]⟩,⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr476,fr51,fr376,fr35,fr56,fr270,fr170,fr471,fr682],[4,56,8,40,8,8,16,4,16,32,24,8,64,4,9]⟩]
private theorem frk1:FQ.allOk 15 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr2,fr12,fr13,fr26,fr27,fr28],[2,2,4,1,1,1,2,2]⟩,⟨[fr0,fr1,fr2,fr12,fr13,fr26,fr27,fr28],[2,2,4,1,1,1,2,2]⟩,⟨[fr0,fr1,fr2,fr12,fr13,fr26,fr27,fr28],[2,2,4,1,1,1,2,2]⟩,⟨[fr0,fr1,fr2,fr12,fr13,fr26,fr27,fr28],[2,2,4,1,1,1,2,2]⟩,⟨[fr0,fr1,fr12,fr298,fr299,fr300,fr172,fr162],[4,2,4,1,1,4,4,4]⟩,⟨[fr0,fr1,fr12,fr298,fr299,fr300,fr172,fr162],[4,2,4,1,1,4,4,4]⟩,⟨[fr124,fr5,fr457,fr68,fr161,fr458,fr47,fr354],[4,2,2,2,2,1,2,3]⟩,⟨[fr124,fr5,fr457,fr68,fr161,fr458,fr47,fr354],[4,2,2,2,2,1,2,3]⟩,⟨[fr0,fr39,fr68,fr5,fr13,fr801,fr802,fr389],[1,2,1,2,1,1,1,2]⟩,⟨[fr0,fr12,fr910,fr227,fr176,fr504,fr162],[1,1,1,4,2,1,4]⟩,⟨[fr997,fr998,fr999,fr170,fr1000,fr162,fr1001],[1,1,4,3,4,4,4]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr5,fr6,fr31,fr32,fr7,fr33,fr34,fr35,fr36,fr37,fr38],[2,16,6,6,12,4,21,21,4,2,3,8,2,12,6,4,2]⟩,⟨[fr45,fr46,fr0,fr1,fr47,fr48,fr49,fr50,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58,fr2,fr59],[2,16,12,6,6,18,8,3,4,2,8,3,4,16,4,4,8,2]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr4,fr5,fr6,fr62,fr63,fr64,fr65,fr66,fr34,fr19,fr67,fr68,fr69],[6,48,9,14,14,5,36,54,12,9,6,24,9,11,36,12,16,6]⟩,⟨[fr72,fr61,fr23,fr73,fr47,fr48,fr62,fr74,fr75,fr76,fr77,fr31,fr19,fr78,fr79,fr80,fr2,fr81],[2,16,4,2,18,18,8,4,2,1,8,12,16,4,2,4,8,1]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr32,fr7,fr33,fr34,fr35,fr36,fr37],[2,16,2,2,12,4,4,19,19,4,2,3,8,2,12,6,4]⟩,⟨[fr45,fr46,fr0,fr99,fr47,fr48,fr50,fr104,fr105,fr53,fr106,fr55,fr56,fr57,fr107,fr2],[2,16,3,3,10,16,3,1,2,8,3,6,8,4,4,3]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr109,fr5,fr6,fr31,fr32,fr7,fr33,fr35,fr36,fr37],[2,16,2,2,12,4,2,2,19,19,4,2,3,8,12,6,4]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr32,fr7,fr33,fr35,fr36,fr37,fr110],[1,8,2,2,8,2,2,10,10,2,1,2,6,7,4,4,1]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr47,fr48,fr49,fr50,fr51,fr52,fr53,fr111,fr57,fr112,fr113],[18,144,114,64,14,36,144,144,58,50,29,11,76,50,40,2,11]⟩,⟨[fr72,fr61,fr23,fr87,fr90,fr47,fr48,fr62,fr74,fr76,fr65,fr111,fr128,fr125,fr67,fr129,fr130],[4,32,20,8,8,27,27,32,4,5,12,6,6,10,4,16,10]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr48,fr49,fr50,fr51,fr150,fr53,fr54,fr57,fr58,fr151,fr56],[2,16,16,10,4,4,16,4,3,2,4,8,3,4,8,8,12]⟩,⟨[fr45,fr46,fr0,fr1,fr152,fr48,fr50,fr104,fr105,fr53,fr106,fr57,fr58,fr2,fr151,fr56],[1,8,10,6,2,8,4,2,1,4,4,2,3,2,5,4]⟩,⟨[fr45,fr46,fr0,fr99,fr47,fr48,fr50,fr104,fr105,fr53,fr106,fr55,fr57,fr107,fr2,fr56],[2,16,3,3,10,16,3,1,2,8,3,6,4,4,3,8]⟩,⟨[fr45,fr0,fr173,fr47,fr48,fr49,fr100,fr51,fr101,fr174,fr175,fr176,fr177,fr103,fr35,fr59,fr178],[4,6,4,37,37,32,6,4,16,12,0,8,6,8,32,5,6]⟩,⟨[fr194,fr83,fr0,fr2,fr3,fr90,fr62,fr63,fr64,fr195,fr65,fr196,fr128,fr67,fr79,fr91,fr197],[2,37,3,4,4,38,16,3,2,1,8,6,3,4,2,16,17]⟩,⟨[fr45,fr0,fr199,fr152,fr48,fr50,fr150,fr104,fr105,fr53,fr200,fr106,fr201,fr202,fr57,fr35,fr151,fr184],[32,92,7,10,256,92,30,64,74,128,68,113,26,21,64,256,148,92]⟩,⟨[fr29,fr0,fr1,fr2,fr4,fr49,fr6,fr32,fr198,fr7,fr212,fr33,fr37,fr8,fr68,fr213,fr214,fr168],[2,304,304,192,120,16,1,2,1,53,4,8,4,106,224,364,16,76]⟩,⟨[fr194,fr61,fr0,fr39,fr3,fr90,fr62,fr63,fr64,fr217,fr65,fr196,fr128,fr218,fr67,fr219,fr220],[2,57,13,40,4,4,16,13,2,10,8,16,3,20,4,41,6]⟩,⟨[fr194,fr61,fr0,fr2,fr3,fr14,fr62,fr63,fr64,fr195,fr65,fr196,fr128,fr67,fr79,fr219,fr89],[2,37,3,4,4,30,16,3,2,1,8,6,3,4,2,21,17]⟩,⟨[fr72,fr87,fr244,fr90,fr48,fr62,fr88,fr76,fr245,fr65,fr246,fr247,fr91,fr248,fr67,fr79,fr2,fr178],[10,8,40,16,61,16,11,1,2,36,19,25,72,5,18,2,4,12]⟩,⟨[fr72,fr61,fr23,fr87,fr90,fr273,fr48,fr62,fr268,fr76,fr245,fr65,fr246,fr274,fr248,fr269,fr79,fr165],[88,512,100,20,80,1,37,80,236,49,48,20,8,38,36,108,98,628]⟩,⟨[fr72,fr61,fr23,fr87,fr90,fr273,fr48,fr62,fr268,fr76,fr245,fr65,fr246,fr274,fr248,fr269,fr79,fr165],[88,512,100,20,80,1,37,80,236,49,48,20,8,38,36,108,98,628]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr136,fr32,fr7,fr107,fr284,fr8,fr35],[1,8,4,4,8,2,2,8,8,2,2,1,2,4,2,4,6]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr32,fr7,fr107,fr285,fr272,fr8,fr35],[1,8,2,2,8,2,2,10,10,2,1,2,6,4,2,4,6]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr136,fr32,fr7,fr286,fr272,fr8,fr35],[1,8,8,8,8,2,2,4,4,2,6,1,2,2,2,4,6]⟩,⟨[fr194,fr61,fr0,fr1,fr2,fr90,fr62,fr268,fr64,fr195,fr65,fr175,fr295,fr296,fr306,fr79,fr302],[1,8,12,12,8,2,8,10,1,2,2,0,2,6,8,3,1]⟩,⟨[fr194,fr0,fr1,fr2,fr244,fr90,fr62,fr268,fr64,fr195,fr175,fr295,fr310,fr269,fr79,fr91,fr302],[1,4,4,8,6,2,2,10,1,2,0,2,6,2,3,8,1]⟩,⟨[fr45,fr46,fr0,fr1,fr244,fr49,fr240,fr100,fr282,fr51,fr102,fr175,fr176,fr323,fr270,fr308,fr324,fr304],[4,32,32,25,24,8,28,2,3,4,5,0,8,24,8,4,16,20]⟩,⟨[fr45,fr46,fr0,fr1,fr199,fr244,fr49,fr240,fr100,fr282,fr51,fr234,fr323,fr270,fr324,fr301,fr304],[2,16,16,15,2,12,4,16,1,1,2,2,12,4,4,1,4]⟩,⟨[fr29,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr32,fr7,fr132,fr342,fr272,fr36,fr90,fr343],[1,2,2,8,2,2,14,14,4,1,2,2,4,2,4,4,4]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr136,fr32,fr7,fr132,fr272,fr36],[1,8,6,6,8,2,2,6,6,8,4,1,2,6,2,4]⟩,⟨[fr194,fr61,fr0,fr2,fr3,fr90,fr62,fr63,fr320,fr64,fr195,fr196,fr296,fr269,fr5,fr166,fr302],[1,8,1,4,2,2,8,1,1,1,1,2,6,2,9,13,2]⟩]
private theorem frk3:FQ.allOk 17 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr70,fr71],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr70,fr71],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩,⟨[fr165,fr166],[1,1]⟩]
private theorem frk4:FQ.allOk 1 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr72,fr61,fr23,fr87,fr47,fr48,fr62,fr74,fr88,fr76,fr65,fr19,fr67,fr79,fr89],[2,16,4,4,12,15,4,2,3,1,8,12,4,2,2]⟩,⟨[fr72,fr23,fr87,fr90,fr47,fr48,fr62,fr74,fr88,fr76,fr65,fr91,fr19,fr67,fr79,fr92],[2,4,4,16,20,23,4,2,3,1,8,16,12,4,2,6]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr47,fr48,fr49,fr100,fr51,fr101,fr102,fr55,fr56,fr103],[2,16,8,2,4,4,4,16,4,3,2,8,3,8,12,4]⟩,⟨[fr72,fr61,fr23,fr87,fr73,fr47,fr48,fr62,fr74,fr76,fr65,fr31,fr19,fr67,fr79],[1,8,4,2,2,9,9,2,1,1,4,6,6,2,2]⟩,⟨[fr72,fr61,fr23,fr124,fr87,fr90,fr47,fr48,fr62,fr74,fr76,fr65,fr125,fr67,fr126,fr127],[1,8,24,16,2,2,17,17,2,1,2,6,4,4,7,6]⟩,⟨[fr153,fr46,fr12,fr13,fr49,fr154,fr155,fr156,fr53,fr157,fr57,fr28,fr23,fr158,fr56],[1,8,8,8,6,3,2,2,4,1,2,1,6,4,10]⟩,⟨[fr72,fr61,fr23,fr87,fr47,fr48,fr62,fr74,fr88,fr76,fr65,fr67,fr79,fr89,fr19],[2,16,4,4,12,15,4,2,3,1,8,4,2,2,12]⟩,⟨[fr72,fr23,fr87,fr90,fr47,fr48,fr62,fr74,fr159,fr76,fr65,fr91,fr67,fr79,fr92,fr19],[2,4,4,16,17,23,4,2,6,1,8,16,4,2,6,12]⟩,⟨[fr179,fr0,fr1,fr87,fr180,fr181,fr18,fr182,fr174,fr183,fr21,fr19,fr25,fr184,fr185,fr186],[1,22,6,14,16,6,4,5,16,10,2,8,4,6,16,6]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr49,fr51,fr150,fr101,fr102,fr223,fr177,fr103,fr224],[2,16,12,9,4,4,16,2,3,8,3,15,3,4,1]⟩,⟨[fr45,fr46,fr0,fr87,fr230,fr48,fr49,fr51,fr101,fr102,fr231,fr232,fr177,fr103,fr168,fr233],[1,15,1,2,10,2,8,1,4,1,2,2,1,2,7,6]⟩,⟨[fr45,fr46,fr0,fr230,fr48,fr49,fr100,fr101,fr200,fr234,fr201,fr231,fr177,fr103,fr2,fr168,fr233],[6,89,5,60,12,24,5,24,6,8,12,4,3,12,8,41,36]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr239,fr230,fr48,fr49,fr240,fr51,fr150,fr101,fr241,fr103,fr233],[1,8,2,2,2,6,2,2,2,4,1,2,6,6,4,2]⟩,⟨[fr45,fr46,fr0,fr1,fr239,fr99,fr49,fr150,fr101,fr200,fr260,fr223,fr261,fr103,fr2,fr184],[2,16,14,14,10,4,4,2,8,5,7,16,2,4,4,2]⟩,⟨[fr72,fr61,fr23,fr87,fr90,fr47,fr48,fr62,fr268,fr74,fr88,fr76,fr269,fr79,fr165,fr19],[2,16,12,4,4,10,11,4,8,2,1,3,4,6,12,12]⟩,⟨[fr45,fr46,fr0,fr87,fr99,fr47,fr48,fr49,fr240,fr100,fr51,fr174,fr177,fr270,fr165,fr184],[2,16,1,4,4,8,8,32,8,1,2,8,7,4,27,16]⟩,⟨[fr72,fr61,fr23,fr87,fr90,fr47,fr62,fr268,fr74,fr76,fr65,fr278,fr279,fr269,fr79,fr165],[6,48,32,3,12,4,12,56,6,8,4,4,9,8,16,68]⟩,⟨[fr72,fr23,fr87,fr73,fr47,fr48,fr62,fr268,fr74,fr88,fr76,fr91,fr269,fr79,fr166,fr19],[2,4,4,4,8,9,4,8,2,1,1,16,4,2,8,12]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr47,fr48,fr49,fr240,fr100,fr51,fr174,fr55,fr270,fr56],[2,16,7,6,4,4,8,8,4,8,1,2,1,7,4,12]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr47,fr48,fr49,fr100,fr282,fr51,fr102,fr55,fr270,fr56],[2,16,8,4,4,4,4,16,4,1,2,2,3,8,4,12]⟩,⟨[fr45,fr46,fr0,fr1,fr99,fr47,fr48,fr49,fr240,fr100,fr282,fr51,fr234,fr55,fr270,fr2,fr56],[6,48,16,13,12,20,28,12,20,3,1,6,4,16,12,16,36]⟩,⟨[fr72,fr61,fr23,fr87,fr90,fr48,fr62,fr268,fr74,fr88,fr76,fr283,fr269,fr79,fr166,fr19],[2,16,12,4,4,1,4,8,2,1,3,10,4,6,8,12]⟩,⟨[fr194,fr0,fr1,fr2,fr4,fr268,fr195,fr287,fr288,fr289,fr269,fr79,fr290,fr68,fr213,fr178],[3,216,216,154,88,8,42,2,2,1,4,84,4,166,268,48]⟩,⟨[fr45,fr46,fr0,fr1,fr199,fr99,fr48,fr49,fr240,fr100,fr51,fr234,fr232,fr270,fr301],[1,8,6,4,4,2,4,8,4,2,1,2,6,2,1]⟩,⟨[fr45,fr46,fr0,fr199,fr99,fr49,fr240,fr100,fr51,fr234,fr283,fr232,fr270,fr166,fr301,fr304],[1,8,2,4,2,8,4,2,1,2,4,6,2,4,1,4]⟩,⟨[fr45,fr46,fr0,fr1,fr173,fr47,fr48,fr49,fr240,fr51,fr307,fr176,fr270,fr308,fr184,fr309],[1,8,2,2,4,1,1,2,6,1,0,2,2,1,2,2]⟩,⟨[fr45,fr0,fr1,fr87,fr99,fr47,fr48,fr49,fr240,fr100,fr51,fr174,fr232,fr270,fr344,fr345],[1,14,10,2,2,8,8,16,4,4,1,4,14,2,8,4]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr47,fr48,fr240,fr100,fr51,fr174,fr232,fr270,fr184,fr219],[1,8,14,10,2,2,4,4,4,4,1,4,14,2,8,16]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr49,fr240,fr51,fr150,fr356,fr190,fr241,fr357,fr270,fr184,fr304],[1,8,10,10,2,2,2,8,1,2,10,0,10,6,2,4,2]⟩,⟨[fr375,fr46,fr124,fr87,fr99,fr49,fr52,fr376,fr200,fr201,fr365,fr366,fr28,fr47,fr166,fr158,fr377],[1,8,4,2,2,8,3,1,2,6,4,2,1,7,10,3,3]⟩,⟨[fr179,fr82,fr0,fr1,fr87,fr84,fr14,fr203,fr380,fr207,fr381,fr356,fr190,fr382,fr383,fr293,fr185],[1,8,18,18,2,2,2,8,4,1,4,18,0,18,2,2,12]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr99,fr49,fr282,fr51,fr150,fr102,fr223,fr232,fr270,fr5],[1,8,2,1,2,2,8,1,1,2,1,6,6,2,2]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr39,fr94,fr12,fr13,fr95,fr41,fr96,fr43,fr97,fr98],[1,4,4,1,1,1,1,1,1,2,2]⟩,⟨[fr0,fr39,fr94,fr12,fr13,fr95,fr41,fr96,fr43,fr97,fr98],[1,4,4,1,1,1,1,1,1,2,2]⟩,⟨[fr83,fr1,fr39,fr68,fr951,fr952,fr41,fr953,fr954,fr955,fr956],[36,9,48,12,4,3,12,3,8,12,16]⟩,⟨[fr0,fr2,fr3,fr4,fr230,fr7,fr995,fr170,fr996,fr409,fr56],[6,8,6,2,2,2,2,6,1,2,4]⟩]
private theorem frk6:FQ.allOk 10 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr1,fr70,fr108],[2,1,1]⟩,⟨[fr1,fr70,fr108],[2,1,1]⟩,⟨[fr23,fr164,fr71],[2,1,1]⟩,⟨[fr1,fr70,fr108],[2,1,1]⟩,⟨[fr23,fr164,fr71],[2,1,1]⟩,⟨[fr23,fr164,fr71],[2,1,1]⟩,⟨[fr23,fr164,fr71],[2,1,1]⟩,⟨[fr0,fr170,fr166],[1,1,1]⟩,⟨[fr1,fr311,fr0],[1,1,1]⟩,⟨[fr170,fr71,fr346],[2,1,1]⟩,⟨[fr23,fr165,fr494],[1,1,1]⟩,⟨[fr23,fr165,fr494],[1,1,1]⟩,⟨[fr23,fr165,fr494],[1,1,1]⟩,⟨[fr23,fr165,fr494],[1,1,1]⟩,⟨[fr23,fr165,fr494],[1,1,1]⟩,⟨[fr23,fr165,fr494],[1,1,1]⟩,⟨[fr83,fr733,fr734],[1,1,2]⟩,⟨[fr83,fr170,fr782],[5,1,1]⟩,⟨[fr165,fr331,fr961],[1,1,1]⟩,⟨[fr0,fr170,fr166],[1,1,1]⟩]
private theorem frk7:FQ.allOk 2 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr87,fr114,fr115,fr116,fr117,fr118,fr119,fr120,fr121,fr122,fr123],[6,6,2,10,1,4,1,2,4,2,4,2,1]⟩,⟨[fr235,fr0,fr1,fr87,fr333,fr334,fr182,fr118,fr335,fr185,fr336,fr19],[4,6,4,2,2,1,1,2,2,2,1,2]⟩,⟨[fr1,fr635,fr636,fr182,fr637,fr167,fr176,fr638,fr639,fr523,fr640],[3,1,2,2,1,0,4,4,4,4,2]⟩,⟨[fr235,fr207,fr704,fr637,fr705,fr706,fr167,fr176,fr707,fr331,fr708],[8,2,2,1,0,4,8,0,1,1,4]⟩,⟨[fr600,fr83,fr11,fr68,fr656,fr230,fr774,fr601,fr775,fr56,fr227,fr776,fr777],[1,4,2,2,2,2,6,1,2,8,6,2,2]⟩,⟨[fr0,fr39,fr12,fr235,fr635,fr207,fr798,fr705,fr706,fr504,fr638,fr707,fr799,fr800,fr389],[4,11,3,4,4,4,5,0,4,4,8,1,8,4,11]⟩,⟨[fr635,fr601,fr810,fr811,fr812,fr813,fr814,fr815,fr816,fr817,fr818,fr27,fr691],[1,6,6,4,0,12,3,4,24,12,4,4,4]⟩,⟨[fr83,fr0,fr39,fr821,fr635,fr7,fr822,fr823,fr824,fr825,fr799,fr27,fr826,fr409,fr827],[169,73,192,12,9,12,9,0,40,20,48,80,12,24,240]⟩,⟨[fr83,fr0,fr199,fr12,fr235,fr207,fr704,fr705,fr706,fr851,fr852,fr167,fr708,fr530,fr853],[4,7,2,3,4,2,2,0,4,4,1,12,4,5,4]⟩,⟨[fr600,fr83,fr11,fr68,fr656,fr230,fr774,fr601,fr775,fr56,fr227,fr596,fr776],[1,4,2,2,2,2,6,1,2,8,6,2,2]⟩,⟨[fr83,fr0,fr199,fr12,fr1021,fr235,fr207,fr704,fr705,fr706,fr1022,fr708,fr1023,fr738,fr853],[2,3,1,1,1,28,2,2,0,2,1,4,8,3,4]⟩]
private theorem frk8:FQ.allOk 13 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr32,fr7,fr33,fr131,fr132,fr133,fr36,fr134],[2,16,8,8,12,4,4,19,19,16,2,3,4,2,4,2,6,4]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr135,fr93,fr5,fr6,fr31,fr136,fr32,fr7,fr33,fr137,fr36,fr37],[1,8,6,6,8,2,6,2,6,6,2,4,1,2,6,6,4,4]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr109,fr5,fr6,fr31,fr32,fr7,fr33,fr138,fr133,fr36,fr37],[2,16,14,11,12,4,2,2,7,19,16,2,3,8,3,3,6,4]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr5,fr6,fr31,fr139,fr7,fr140,fr33,fr141,fr133,fr36,fr37],[8,48,40,38,20,3,8,25,31,12,2,7,4,24,3,1,14,12]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr6,fr31,fr139,fr32,fr143,fr33,fr138,fr34,fr146,fr37,fr8,fr35],[13,104,50,16,26,26,100,26,25,13,4,52,25,60,11,26,3,78]⟩,⟨[fr29,fr0,fr2,fr3,fr5,fr6,fr31,fr139,fr32,fr7,fr33,fr131,fr133,fr37,fr8,fr167,fr91,fr168],[8,12,4,16,65,65,88,12,8,1,32,30,18,16,2,64,16,24]⟩,⟨[fr29,fr83,fr0,fr2,fr3,fr93,fr6,fr31,fr139,fr32,fr198,fr7,fr33,fr138,fr133,fr37,fr8,fr167],[2,1,5,8,4,4,18,16,1,2,2,2,8,4,3,4,4,16]⟩,⟨[fr29,fr30,fr0,fr39,fr225,fr4,fr93,fr31,fr139,fr143,fr33,fr141,fr226,fr227,fr133,fr146,fr37,fr228,fr214],[2,87,19,64,15,2,4,12,19,16,8,21,2,42,2,32,4,36,71]⟩,⟨[fr29,fr30,fr0,fr39,fr225,fr4,fr93,fr31,fr139,fr32,fr143,fr33,fr141,fr226,fr229,fr133,fr146,fr37,fr228],[20,160,48,72,5,26,40,132,48,6,18,80,71,14,142,23,36,40,76]⟩,⟨[fr29,fr0,fr2,fr93,fr6,fr31,fr198,fr262,fr7,fr33,fr256,fr263,fr167,fr264,fr37,fr8,fr168],[2,4,4,4,15,4,1,2,1,8,6,8,16,2,4,2,4]⟩,⟨[fr29,fr0,fr2,fr93,fr5,fr6,fr31,fr198,fr7,fr33,fr256,fr263,fr167,fr264,fr37,fr8,fr168],[2,4,4,4,2,17,4,1,1,8,6,8,16,2,4,2,4]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr31,fr139,fr32,fr143,fr33,fr138,fr227,fr34,fr133,fr146,fr37,fr168],[6,48,176,192,12,12,260,57,6,48,24,119,476,120,62,96,12,212]⟩,⟨[fr29,fr30,fr0,fr2,fr135,fr93,fr31,fr198,fr7,fr33,fr256,fr263,fr227,fr266,fr264,fr37,fr8,fr168],[2,16,4,4,18,4,4,1,1,8,15,17,33,17,2,4,2,22]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr93,fr5,fr31,fr198,fr7,fr33,fr256,fr263,fr229,fr264,fr37,fr8,fr168],[2,16,20,16,4,4,2,4,1,1,8,6,8,17,2,4,2,4]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr6,fr31,fr136,fr32,fr7,fr138,fr271,fr133,fr272,fr8,fr165],[2,16,3,12,4,4,11,16,8,2,3,3,1,3,4,6,21]⟩,⟨[fr29,fr30,fr0,fr93,fr6,fr31,fr136,fr139,fr277,fr198,fr7,fr140,fr256,fr141,fr272,fr8,fr68,fr165,fr168],[146,816,3,116,184,116,148,3,65,48,44,88,30,68,204,88,8,965,92]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr6,fr31,fr136,fr32,fr7,fr140,fr33,fr280,fr281,fr264,fr272,fr8,fr165],[38,240,12,104,11,44,18,44,160,6,34,16,12,24,13,6,48,68,320]⟩,⟨[fr194,fr61,fr0,fr39,fr90,fr62,fr63,fr64,fr217,fr196,fr294,fr295,fr34,fr296,fr297,fr269,fr218,fr166],[1,8,11,32,2,8,11,1,8,11,0,2,9,6,4,2,16,28]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr93,fr5,fr6,fr31,fr136,fr32,fr7,fr294,fr295,fr132,fr272,fr36],[1,8,6,6,8,2,6,6,8,4,1,2,0,2,6,2,4]⟩,⟨[fr194,fr61,fr0,fr2,fr90,fr62,fr63,fr64,fr195,fr196,fr294,fr295,fr283,fr296,fr297,fr269,fr166,fr302],[1,8,2,4,2,8,2,1,1,2,0,2,9,6,4,2,14,2]⟩,⟨[fr194,fr61,fr0,fr39,fr135,fr62,fr63,fr320,fr64,fr217,fr196,fr294,fr295,fr321,fr269,fr290,fr218,fr322,fr166],[6,48,37,136,36,12,37,15,6,34,52,0,12,36,12,14,68,40,125]⟩,⟨[fr194,fr61,fr0,fr1,fr2,fr135,fr62,fr268,fr320,fr64,fr195,fr196,fr294,fr295,fr321,fr269,fr290,fr125,fr322],[18,144,144,144,36,108,36,148,8,18,9,8,0,36,108,36,5,18,46]⟩,⟨[fr194,fr61,fr0,fr39,fr90,fr62,fr63,fr320,fr64,fr217,fr196,fr294,fr295,fr296,fr269,fr79,fr166,fr325],[1,8,19,32,2,8,19,1,1,8,20,0,2,6,2,18,9,34]⟩,⟨[fr72,fr61,fr124,fr135,fr90,fr62,fr320,fr74,fr88,fr188,fr111,fr294,fr176,fr321,fr269,fr79,fr166,fr304,fr325],[4,32,128,24,8,8,10,4,35,32,10,0,8,24,8,2,100,35,66]⟩,⟨[fr29,fr30,fr0,fr39,fr225,fr4,fr93,fr31,fr139,fr277,fr32,fr143,fr212,fr141,fr272,fr166,fr328,fr227,fr329],[44,256,164,652,524,4,28,76,164,44,44,148,12,208,88,588,93,416,296]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr31,fr139,fr277,fr32,fr198,fr143,fr131,fr132,fr272,fr166,fr227,fr329],[1,8,1,32,2,2,8,1,1,1,9,8,2,6,2,27,9,16]⟩,⟨[fr29,fr30,fr0,fr1,fr39,fr3,fr6,fr32,fr198,fr360,fr7,fr212,fr132,fr361,fr8,fr362,fr363,fr149,fr227],[17,72,140,140,20,10,2,63,31,22,5,8,18,34,10,3,68,44,29]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr5,fr6,fr32,fr360,fr7,fr212,fr368,fr361,fr8,fr362,fr363,fr369,fr370],[17,72,142,142,68,10,24,24,54,13,27,8,18,34,10,3,50,18,44]⟩,⟨[fr29,fr0,fr1,fr2,fr3,fr93,fr6,fr31,fr136,fr32,fr7,fr33,fr167,fr397,fr137,fr264,fr286,fr8],[4,28,14,36,2,8,5,8,36,4,9,8,32,8,24,3,4,18]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr31,fr277,fr32,fr198,fr7,fr398,fr229,fr133,fr272,fr8,fr114],[4,32,6,6,4,8,8,32,4,4,2,1,10,22,6,8,2,11]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr31,fr277,fr32,fr198,fr7,fr398,fr229,fr281,fr272,fr8,fr114],[4,32,6,6,4,2,8,8,10,4,2,1,10,22,6,8,2,11]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr3,fr90,fr62,fr320,fr64,fr403,fr404,fr405,fr229,fr321,fr406,fr306,fr269,fr407],[2,16,1,11,11,1,4,4,6,2,6,0,3,16,12,3,4,4,5]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr5,fr6,fr31,fr142,fr32,fr143,fr144,fr145,fr146,fr147,fr148,fr149,fr35],[1,8,10,12,2,2,5,5,2,10,1,3,4,10,6,2,11,11,6]⟩,⟨[fr29,fr30,fr0,fr39,fr255,fr93,fr31,fr139,fr143,fr33,fr256,fr131,fr257,fr227,fr34,fr258,fr146,fr37,fr68,fr168],[1,8,9,32,30,2,2,9,8,4,15,9,16,32,9,1,16,2,2,26]⟩,⟨[fr29,fr30,fr0,fr39,fr255,fr93,fr31,fr139,fr143,fr33,fr256,fr138,fr257,fr227,fr34,fr258,fr146,fr37,fr68,fr168],[1,8,18,32,30,2,2,9,8,4,15,9,16,68,18,1,16,2,2,26]⟩,⟨[fr29,fr30,fr0,fr39,fr255,fr4,fr93,fr31,fr139,fr143,fr33,fr256,fr141,fr257,fr227,fr34,fr146,fr37,fr68,fr168],[6,48,57,192,190,53,12,12,57,48,24,89,57,95,304,59,96,12,16,154]⟩,⟨[fr29,fr30,fr0,fr39,fr255,fr93,fr31,fr139,fr143,fr33,fr256,fr131,fr257,fr227,fr34,fr265,fr146,fr37,fr168],[2,16,21,64,50,4,4,17,16,8,31,17,33,64,19,2,32,4,54]⟩,⟨[fr29,fr30,fr0,fr39,fr255,fr4,fr93,fr31,fr139,fr143,fr33,fr256,fr141,fr257,fr227,fr34,fr146,fr37,fr68,fr168],[6,48,57,192,190,53,12,12,57,48,24,89,57,95,304,59,96,12,16,154]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr6,fr31,fr136,fr32,fr7,fr275,fr33,fr138,fr276,fr133,fr265,fr272,fr8,fr165],[10,80,7,28,8,8,18,32,36,6,10,4,4,3,8,3,2,16,20,105]⟩,⟨[fr29,fr30,fr0,fr2,fr93,fr31,fr139,fr277,fr32,fr7,fr138,fr303,fr295,fr266,fr132,fr272,fr8,fr166,fr227],[1,8,5,8,2,8,2,1,1,2,3,0,2,10,6,2,4,11,12]⟩,⟨[fr29,fr1,fr2,fr3,fr31,fr136,fr277,fr32,fr198,fr7,fr140,fr33,fr138,fr167,fr395,fr258,fr396,fr272,fr8],[28,25,40,8,32,88,7,4,4,16,12,8,7,176,36,18,32,36,32]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr255,fr93,fr31,fr277,fr32,fr7,fr138,fr402,fr229,fr395,fr258,fr286,fr272,fr8],[5,40,54,41,24,6,14,10,10,13,5,6,13,2,46,30,4,2,10,12]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr408,fr31,fr277,fr32,fr198,fr7,fr33,fr138,fr229,fr395,fr258,fr8,fr409],[4,32,40,26,16,2,8,3,8,8,4,1,4,8,8,36,24,6,8,6]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr255,fr93,fr31,fr277,fr32,fr7,fr138,fr229,fr395,fr265,fr272,fr8],[2,16,24,17,12,2,4,4,4,5,2,3,5,19,12,1,4,6]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr5,fr6,fr31,fr142,fr360,fr143,fr144,fr145,fr434,fr147,fr235,fr58,fr435],[2,16,32,44,8,4,5,5,8,32,2,11,8,34,2,4,22,108,2]⟩,⟨[fr29,fr83,fr30,fr0,fr39,fr109,fr6,fr31,fr142,fr360,fr143,fr144,fr447,fr387,fr434,fr147,fr452,fr453],[2,20,16,4,16,4,12,8,1,2,4,8,3,16,2,4,8,2]⟩,⟨[fr29,fr30,fr0,fr39,fr47,fr109,fr31,fr142,fr198,fr360,fr143,fr144,fr447,fr229,fr434,fr147,fr452,fr453],[4,32,8,12,12,8,16,2,5,4,3,16,6,29,4,8,6,4]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr5,fr6,fr31,fr32,fr454,fr143,fr144,fr447,fr132,fr434,fr147,fr452,fr455],[21,168,30,32,142,42,40,160,368,71,50,8,84,30,106,30,42,16,50]⟩,⟨[fr194,fr61,fr39,fr90,fr62,fr462,fr64,fr217,fr77,fr131,fr303,fr295,fr296,fr78,fr114,fr165,fr463,fr464,fr178],[1,8,32,2,76,20,1,8,4,20,0,2,74,2,16,10,5,5,68]⟩,⟨[fr29,fr30,fr0,fr39,fr225,fr109,fr6,fr142,fr482,fr446,fr360,fr143,fr256,fr483,fr271,fr132,fr361,fr235,fr149,fr168],[31,248,112,216,67,34,194,112,31,28,136,54,105,143,92,210,62,108,272,296]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr138,fr271,fr227,fr395,fr272,fr235,fr168,fr487],[6,48,98,192,12,102,12,12,98,6,48,98,3,389,368,12,96,700,368]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr138,fr271,fr229,fr395,fr272,fr235,fr168,fr487],[54,432,104,172,108,140,108,108,104,54,43,104,27,389,200,108,86,76,200]⟩,⟨[fr72,fr61,fr124,fr12,fr73,fr48,fr371,fr277,fr488,fr424,fr188,fr489,fr278,fr490,fr373,fr114,fr463,fr178,fr491],[154,1176,972,136,280,217,352,224,28,154,243,224,231,632,308,486,308,1208,632]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr255,fr93,fr6,fr31,fr136,fr139,fr32,fr143,fr138,fr271,fr132,fr272,fr235,fr497],[4,32,12,36,8,60,8,7,92,16,6,4,9,6,17,84,8,18,60]⟩,⟨[fr29,fr30,fr0,fr1,fr39,fr3,fr255,fr109,fr6,fr500,fr198,fr360,fr143,fr256,fr276,fr132,fr498,fr235,fr149],[2,16,8,8,4,4,16,4,11,4,3,4,1,2,8,4,4,2,8]⟩,⟨[fr29,fr0,fr39,fr3,fr255,fr93,fr6,fr31,fr136,fr32,fr143,fr138,fr271,fr167,fr133,fr284,fr235,fr497,fr58],[2,4,4,4,4,4,11,20,4,2,1,4,5,16,4,4,2,4,12]⟩,⟨[fr29,fr0,fr39,fr3,fr255,fr47,fr109,fr31,fr136,fr277,fr32,fr143,fr138,fr271,fr167,fr281,fr284,fr235,fr497],[112,28,48,31,100,24,224,224,884,28,112,12,28,112,896,193,224,24,100]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr255,fr47,fr109,fr31,fr277,fr32,fr198,fr143,fr138,fr227,fr395,fr284,fr235,fr497],[1,8,16,32,2,118,16,2,2,16,1,1,8,16,65,62,2,16,56]⟩,⟨[fr29,fr30,fr0,fr1,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr198,fr143,fr138,fr229,fr395,fr265,fr284,fr235],[4,32,20,6,8,2,4,8,8,8,4,1,2,8,30,24,3,8,4]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr255,fr109,fr6,fr14,fr31,fr139,fr32,fr198,fr143,fr138,fr395,fr285,fr272,fr235],[10,80,28,28,20,64,20,73,4,20,14,10,17,7,14,64,104,20,14]⟩,⟨[fr60,fr83,fr39,fr47,fr14,fr6,fr277,fr412,fr413,fr77,fr138,fr549,fr91,fr550,fr540,fr463,fr409],[6,15,4,14,9,13,3,6,2,12,3,16,48,4,17,12,6]⟩,⟨[fr29,fr1,fr39,fr277,fr32,fr143,fr138,fr167,fr395,fr265,fr286,fr564,fr272,fr166,fr91,fr565,fr407,fr553],[8,90,256,38,8,64,38,64,48,8,72,16,16,440,16,22,144,1]⟩,⟨[fr29,fr2,fr39,fr49,fr136,fr277,fr32,fr7,fr33,fr138,fr167,fr395,fr265,fr396,fr564,fr409,fr553],[2,30,6,10,8,2,2,6,4,2,16,12,2,14,4,8,3]⟩,⟨[fr29,fr0,fr2,fr500,fr360,fr7,fr144,fr167,fr397,fr566,fr265,fr551,fr303,fr165,fr91,fr567,fr568,fr553],[2,12,16,28,2,4,11,16,4,8,4,7,24,32,4,1,4,2]⟩]
private theorem frk10:FQ.allOk 19 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr160,fr68,fr161,fr162,fr163],[2,2,2,1,1,2,1]⟩,⟨[fr0,fr1,fr12,fr221,fr162,fr222,fr172],[4,3,4,1,4,1,4]⟩,⟨[fr0,fr1,fr326,fr221,fr253,fr162,fr327],[4,2,1,1,2,4,2]⟩,⟨[fr68,fr2,fr420,fr421,fr422,fr423],[2,1,2,2,1,1]⟩,⟨[fr0,fr1,fr2,fr47,fr626,fr393,fr627],[3,2,1,2,1,1,1]⟩]
private theorem frk11:FQ.allOk 6 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr169,fr170,fr171,fr172],[2,1,2,1,2]⟩,⟨[fr0,fr1,fr242,fr253,fr389],[2,2,1,1,1]⟩,⟨[fr393,fr394],[1,1]⟩,⟨[fr0,fr641,fr642],[1,1,1]⟩,⟨[fr393,fr394],[1,1]⟩,⟨[fr172,fr764,fr641,fr162],[1,0,1,1]⟩,⟨[fr393,fr394],[1,1]⟩,⟨[fr0,fr2,fr27,fr393],[1,1,1,1]⟩,⟨[fr0,fr393,fr641],[1,1,1]⟩,⟨[fr393,fr394],[1,1]⟩,⟨[fr393,fr394],[1,1]⟩,⟨[fr0,fr2,fr27,fr393],[1,1,1,1]⟩,⟨[fr0,fr393,fr641],[1,1,1]⟩,⟨[fr393,fr394],[1,1]⟩,⟨[fr394,fr642],[1,1]⟩,⟨[fr394,fr642],[1,1]⟩,⟨[fr2,fr172,fr764,fr1011],[3,1,0,1]⟩,⟨[fr394,fr1026],[1,1]⟩,⟨[fr394,fr1026],[1,1]⟩,⟨[fr0,fr2,fr27,fr393],[1,1,1,1]⟩,⟨[fr0,fr393,fr641],[1,1,1]⟩]
private theorem frk12:FQ.allOk 4 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr68,fr161,fr215,fr216],[2,2,1,1,2,1]⟩,⟨[fr0,fr1,fr12,fr2,fr242,fr243],[2,2,2,1,1,1]⟩,⟨[fr83,fr251,fr252,fr170,fr253,fr254],[4,2,1,4,2,1]⟩,⟨[fr83,fr251,fr252,fr170,fr253,fr254],[4,2,1,4,2,1]⟩,⟨[fr0,fr1,fr12,fr2,fr242,fr243],[2,2,2,1,1,1]⟩,⟨[fr83,fr251,fr252,fr170,fr253,fr254],[4,2,1,4,2,1]⟩,⟨[fr83,fr251,fr252,fr170,fr253,fr254],[4,2,1,4,2,1]⟩,⟨[fr83,fr312,fr252,fr313,fr253,fr314],[4,2,1,1,2,2]⟩,⟨[fr0,fr12,fr677,fr27,fr393],[1,1,1,1,1]⟩,⟨[fr83,fr124,fr913,fr914,fr389,fr915],[4,4,1,1,2,1]⟩]
private theorem frk13:FQ.allOk 5 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr23,fr2,fr305,fr166],[1,1,1,1]⟩,⟨[fr162,fr330,fr331,fr332],[0,4,4,1]⟩,⟨[fr347,fr165,fr348,fr349],[2,2,1,1]⟩,⟨[fr23,fr2,fr305,fr166],[1,1,1,1]⟩,⟨[fr165,fr459,fr460],[4,1,1]⟩,⟨[fr124,fr492,fr773,fr331],[1,1,2,1]⟩,⟨[fr389,fr764,fr162],[1,0,1]⟩,⟨[fr389,fr764,fr162],[1,0,1]⟩]
private theorem frk14:FQ.allOk 3 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr0,fr1,fr2,fr14,fr94,fr315,fr316,fr235,fr317,fr24,fr318,fr319],[9,9,12,4,6,3,3,1,4,6,6,1]⟩,⟨[fr0,fr2,fr686,fr687,fr26,fr688,fr689,fr318,fr170,fr20,fr690,fr691],[12,16,4,3,4,3,16,20,21,20,4,12]⟩,⟨[fr1,fr2,fr686,fr687,fr26,fr688,fr689,fr318,fr165,fr20,fr690,fr691],[9,16,4,3,4,3,16,20,12,20,4,12]⟩,⟨[fr1,fr2,fr686,fr687,fr26,fr688,fr689,fr318,fr165,fr20,fr690,fr691],[9,16,4,3,4,3,16,20,12,20,4,12]⟩,⟨[fr0,fr1,fr2,fr94,fr13,fr687,fr26,fr688,fr689,fr1010,fr318,fr691],[3,5,4,5,1,1,1,1,4,2,5,3]⟩]
private theorem frk15:FQ.allOk 11 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr124,fr47,fr48,fr14,fr74,fr337,fr188,fr338,fr190,fr339,fr340,fr166,fr178,fr341],[4,1,1,6,1,1,1,0,2,4,2,2,2,1]⟩,⟨[fr10,fr11,fr84,fr13,fr14,fr203,fr15,fr16,fr19,fr183,fr293,fr47,fr166],[1,2,2,2,8,4,1,2,8,6,2,2,6]⟩,⟨[fr31,fr161,fr581,fr582,fr583,fr584,fr165,fr585,fr586,fr587,fr56,fr588,fr589,fr590],[16,8,4,4,8,24,24,4,3,8,8,4,11,3]⟩,⟨[fr23,fr87,fr31,fr593,fr594,fr391,fr200,fr595,fr596,fr165,fr597,fr598,fr599,fr19,fr563],[32,16,16,24,8,8,8,16,8,72,8,8,2,16,7]⟩,⟨[fr600,fr11,fr68,fr230,fr512,fr601,fr649,fr602,fr56,fr650,fr20,fr651],[5,4,4,20,10,10,2,5,36,10,8,10]⟩,⟨[fr10,fr82,fr11,fr68,fr12,fr14,fr203,fr15,fr16,fr653,fr654,fr47,fr56,fr20],[1,8,2,2,4,2,2,1,1,5,2,1,2,6]⟩,⟨[fr600,fr83,fr655,fr11,fr656,fr230,fr512,fr601,fr657,fr602,fr658,fr12,fr185,fr651,fr227],[2,8,16,6,6,6,8,3,4,1,4,8,6,2,14]⟩,⟨[fr600,fr94,fr230,fr774,fr601,fr657,fr649,fr786,fr56,fr787,fr788,fr23,fr789,fr777],[15,8,30,90,15,20,2,30,116,50,27,14,4,10]⟩,⟨[fr600,fr83,fr11,fr656,fr230,fr774,fr601,fr786,fr56,fr787,fr185,fr793,fr794],[1,2,2,4,12,8,1,2,8,6,2,2,4]⟩,⟨[fr83,fr0,fr39,fr3,fr47,fr661,fr855,fr856,fr857,fr595,fr858,fr859,fr860,fr409,fr861,fr862],[9,7,2,1,8,3,3,0,7,6,6,2,10,7,2,6]⟩,⟨[fr0,fr39,fr48,fr74,fr884,fr885,fr886,fr887,fr504,fr888,fr889,fr227,fr890,fr578],[52,56,4,32,32,14,16,32,36,16,128,18,64,9]⟩,⟨[fr600,fr83,fr11,fr68,fr656,fr512,fr981,fr603,fr982,fr56,fr983,fr19,fr984,fr985],[1,20,8,8,2,2,3,2,2,8,6,4,4,6]⟩,⟨[fr0,fr199,fr12,fr230,fr51,fr1016,fr887,fr1017,fr860,fr1018,fr1019,fr1020,fr738,fr862],[6,1,2,28,2,2,2,1,3,1,8,1,6,4]⟩,⟨[fr600,fr230,fr512,fr601,fr657,fr602,fr603,fr56,fr317,fr23,fr651,fr1024],[1,16,8,3,2,2,2,8,10,6,4,6]⟩]
private theorem frk16:FQ.allOk 14 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr0,fr39,fr350,fr351,fr352,fr43,fr353,fr354,fr166],[1,4,1,1,1,1,2,1,2]⟩,⟨[fr0,fr1,fr117,fr378,fr185,fr190,fr379,fr213],[2,2,1,1,2,0,2,2]⟩,⟨[fr83,fr0,fr199,fr848,fr849,fr850,fr20,fr530],[1,1,1,0,1,1,4,1]⟩]
private theorem frk17:FQ.allOk 8 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr45,fr46,fr0,fr1,fr99,fr48,fr49,fr240,fr100,fr51,fr234,fr355,fr190,fr232,fr270,fr301],[1,8,6,4,2,4,8,4,2,1,2,0,4,6,2,1]⟩,⟨[fr45,fr46,fr0,fr1,fr99,fr268,fr51,fr150,fr105,fr355,fr190,fr364,fr365,fr366,fr2,fr172,fr367,fr151,fr304],[1,8,12,12,2,8,6,3,1,16,0,16,6,2,4,2,6,2,3]⟩,⟨[fr194,fr0,fr1,fr39,fr4,fr62,fr371,fr64,fr372,fr217,fr287,fr373,fr290,fr228,fr28,fr374],[2,16,16,74,2,34,8,18,16,16,2,4,3,22,45,32]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr31,fr136,fr32,fr198,fr7,fr132,fr286,fr272,fr8,fr227],[3,24,34,34,16,6,6,24,28,3,2,4,18,16,6,8,2]⟩,⟨[fr45,fr46,fr0,fr1,fr99,fr49,fr240,fr282,fr51,fr234,fr355,fr190,fr323,fr388,fr270,fr172,fr184,fr304],[1,8,10,10,2,2,8,2,1,2,10,0,10,2,2,4,4,4]⟩,⟨[fr29,fr0,fr1,fr2,fr3,fr93,fr6,fr31,fr136,fr32,fr198,fr7,fr33,fr167,fr132,fr286,fr8],[1,2,2,4,2,2,1,8,8,1,1,1,2,8,6,6,2]⟩,⟨[fr375,fr23,fr87,fr244,fr99,fr49,fr282,fr51,fr391,fr174,fr35,fr323,fr388,fr270,fr28,fr47,fr166],[2,4,4,12,4,4,6,2,1,6,16,12,4,4,2,17,34]⟩,⟨[fr45,fr1,fr87,fr244,fr99,fr49,fr240,fr282,fr51,fr102,fr35,fr392,fr323,fr388,fr270,fr166],[1,3,2,6,2,2,8,1,1,1,8,4,6,2,2,2]⟩,⟨[fr72,fr23,fr152,fr90,fr48,fr62,fr320,fr76,fr245,fr65,fr246,fr106,fr91,fr306,fr79,fr172,fr5,fr166],[22,4,10,20,48,20,24,7,12,32,2,24,128,64,14,10,15,22]⟩,⟨[fr45,fr46,fr0,fr1,fr244,fr99,fr49,fr282,fr51,fr102,fr223,fr323,fr399,fr400,fr172],[1,8,6,4,2,2,2,2,1,2,8,6,2,2,2]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr244,fr99,fr49,fr100,fr51,fr150,fr102,fr223,fr323,fr401,fr270,fr184],[2,16,16,10,4,16,4,4,3,2,4,3,16,16,24,4,4]⟩,⟨[fr60,fr83,fr61,fr0,fr39,fr3,fr90,fr410,fr5,fr6,fr411,fr412,fr413,fr77,fr78,fr414,fr415],[6,10,48,48,4,56,6,2,15,30,15,6,2,24,12,32,12]⟩,⟨[fr72,fr83,fr61,fr124,fr90,fr73,fr48,fr88,fr424,fr188,fr77,fr19,fr78,fr325,fr425],[4,32,32,44,4,4,21,21,4,11,16,16,8,22,4]⟩,⟨[fr72,fr61,fr124,fr87,fr14,fr73,fr47,fr48,fr88,fr424,fr188,fr77,fr19,fr78,fr114,fr428],[6,48,4,12,8,20,38,47,9,6,1,24,36,12,2,12]⟩,⟨[fr375,fr46,fr124,fr99,fr173,fr49,fr51,fr52,fr376,fr53,fr111,fr202,fr57,fr5,fr184,fr441,fr442],[6,48,192,10,2,430,15,9,48,24,100,100,12,96,340,6,9]⟩,⟨[fr45,fr83,fr46,fr0,fr87,fr173,fr48,fr49,fr50,fr150,fr105,fr53,fr54,fr202,fr57,fr418,fr443],[2,4,16,20,8,4,16,8,1,4,2,8,3,2,4,4,2]⟩,⟨[fr45,fr83,fr0,fr173,fr48,fr49,fr50,fr150,fr105,fr53,fr54,fr35,fr202,fr57,fr451],[2,4,4,4,16,8,1,4,2,8,3,16,2,4,2]⟩,⟨[fr72,fr83,fr61,fr124,fr87,fr244,fr73,fr48,fr230,fr62,fr74,fr88,fr188,fr65,fr310,fr67,fr456],[2,28,16,28,4,52,4,9,40,4,2,9,7,60,52,56,14]⟩,⟨[fr45,fr83,fr46,fr0,fr47,fr48,fr49,fr50,fr150,fr104,fr416,fr105,fr53,fr106,fr202,fr57,fr389,fr418],[42,74,324,410,43,246,48,74,31,78,6,42,168,86,12,84,38,84]⟩,⟨[fr72,fr83,fr61,fr124,fr244,fr90,fr48,fr230,fr62,fr74,fr88,fr188,fr65,fr175,fr176,fr310,fr67,fr114],[1,10,8,12,14,2,5,8,2,1,5,3,18,0,2,14,16,6]⟩,⟨[fr45,fr46,fr87,fr99,fr173,fr47,fr48,fr50,fr105,fr53,fr111,fr57,fr165,fr151,fr461,fr466,fr467],[8,64,64,4,28,56,56,20,8,32,20,16,28,21,5,8,32]⟩,⟨[fr45,fr46,fr87,fr173,fr48,fr50,fr150,fr105,fr53,fr54,fr57,fr165,fr151,fr461,fr466,fr467],[4,32,32,16,28,6,4,4,16,6,8,16,11,3,4,16]⟩,⟨[fr45,fr46,fr87,fr173,fr47,fr48,fr50,fr150,fr104,fr416,fr105,fr53,fr106,fr57,fr165,fr151,fr461],[80,608,20,32,52,400,148,52,112,16,80,320,148,160,640,197,37]⟩,⟨[fr72,fr61,fr124,fr87,fr14,fr48,fr88,fr424,fr188,fr468,fr77,fr78,fr114,fr165,fr463,fr469,fr467],[14,112,32,152,24,35,35,14,3,10,56,28,6,156,28,16,96]⟩,⟨[fr45,fr83,fr46,fr1,fr99,fr173,fr47,fr48,fr49,fr51,fr52,fr53,fr355,fr190,fr56,fr57,fr461,fr470],[2,4,16,24,2,2,16,16,10,5,3,8,0,14,18,4,6,12]⟩,⟨[fr375,fr83,fr46,fr1,fr173,fr49,fr51,fr52,fr53,fr355,fr190,fr232,fr57,fr5,fr47,fr461,fr471,fr470],[1,18,8,8,2,12,2,1,4,0,4,8,2,5,8,2,5,4]⟩,⟨[fr72,fr83,fr61,fr124,fr87,fr90,fr48,fr230,fr62,fr74,fr88,fr188,fr65,fr355,fr190,fr310,fr67,fr114],[1,10,8,12,2,2,5,8,2,1,5,3,18,14,0,14,16,6]⟩,⟨[fr72,fr61,fr124,fr87,fr48,fr62,fr74,fr88,fr474,fr75,fr188,fr245,fr77,fr78,fr165,fr475,fr325],[6,32,20,4,5,12,2,5,4,4,3,4,16,8,12,8,6]⟩,⟨[fr72,fr61,fr124,fr87,fr244,fr73,fr48,fr62,fr74,fr88,fr188,fr65,fr310,fr67,fr114,fr5,fr166],[1,8,8,2,6,2,3,2,1,3,2,10,6,8,4,3,14]⟩,⟨[fr72,fr61,fr124,fr87,fr73,fr47,fr48,fr371,fr88,fr424,fr188,fr228,fr373,fr114,fr19,fr438],[6,48,20,24,12,10,19,24,9,6,5,16,12,10,24,6]⟩,⟨[fr72,fr61,fr124,fr87,fr14,fr73,fr47,fr371,fr88,fr424,fr188,fr223,fr373,fr114,fr19,fr438],[6,48,20,24,16,28,10,24,9,6,5,19,12,10,24,6]⟩,⟨[fr194,fr61,fr0,fr39,fr3,fr90,fr62,fr268,fr63,fr320,fr64,fr217,fr196,fr296,fr269,fr114,fr178],[11,88,146,208,22,22,584,36,146,2,11,52,148,562,22,104,496]⟩]
private theorem frk18:FQ.allOk 17 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr45,fr46,fr0,fr173,fr47,fr48,fr150,fr104,fr416,fr105,fr53,fr57,fr162,fr417,fr418],[10,76,80,4,25,50,25,14,2,10,40,20,132,58,20]⟩,⟨[fr72,fr83,fr61,fr12,fr73,fr48,fr62,fr74,fr88,fr188,fr65,fr19,fr67,fr114,fr170,fr419],[2,24,16,24,4,3,4,2,3,13,8,12,4,28,52,2]⟩,⟨[fr72,fr61,fr124,fr90,fr47,fr48,fr62,fr74,fr88,fr76,fr65,fr19,fr67,fr331,fr419],[2,16,4,4,14,17,4,2,3,1,8,12,4,8,2]⟩,⟨[fr72,fr83,fr61,fr124,fr199,fr90,fr48,fr230,fr62,fr74,fr88,fr188,fr65,fr279,fr67,fr114],[2,20,16,24,3,4,10,16,4,2,10,6,36,7,32,12]⟩,⟨[fr72,fr83,fr61,fr124,fr87,fr90,fr48,fr62,fr74,fr88,fr188,fr65,fr296,fr67,fr114,fr325],[1,10,8,12,2,2,5,8,1,5,3,4,6,2,2,4]⟩,⟨[fr375,fr46,fr87,fr235,fr49,fr51,fr52,fr391,fr472,fr473,fr53,fr57,fr5,fr47,fr165,fr158,fr471],[22,160,10,26,66,17,15,11,12,4,80,40,8,39,92,30,30]⟩,⟨[fr72,fr61,fr124,fr87,fr73,fr48,fr62,fr74,fr88,fr188,fr65,fr19,fr67,fr114,fr5,fr166],[2,16,4,4,4,3,4,2,3,1,8,12,4,2,12,28]⟩,⟨[fr72,fr61,fr124,fr87,fr73,fr48,fr62,fr74,fr88,fr188,fr65,fr296,fr67,fr114,fr5,fr166],[1,8,8,2,2,3,8,1,3,2,4,6,2,4,3,14]⟩,⟨[fr72,fr61,fr124,fr87,fr14,fr73,fr47,fr48,fr62,fr268,fr74,fr188,fr306,fr269,fr114,fr19],[3,24,8,6,10,16,4,4,6,18,3,2,6,6,4,18]⟩,⟨[fr72,fr83,fr61,fr124,fr87,fr90,fr48,fr62,fr74,fr88,fr501,fr188,fr296,fr502,fr269,fr114],[1,2,8,4,2,2,3,8,1,3,4,1,6,4,2,2]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr240,fr51,fr102,fr231,fr35,fr504,fr177,fr400],[2,3,5,4,2,4,12,16,4,2,3,2,16,2,3,4]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr48,fr49,fr51,fr101,fr231,fr35,fr241,fr528,fr510,fr529,fr530],[4,22,42,2,36,24,8,4,40,9,32,24,3,8,32,44]⟩,⟨[fr10,fr83,fr84,fr426,fr13,fr476,fr16,fr477,fr18,fr19,fr536,fr537,fr478,fr538],[3,4,4,2,2,22,2,3,2,24,12,6,4,6]⟩,⟨[fr45,fr87,fr12,fr173,fr48,fr49,fr240,fr282,fr51,fr101,fr102,fr231,fr35,fr267,fr510,fr532],[10,5,8,16,4,20,72,4,10,12,4,8,80,15,4,8]⟩,⟨[fr375,fr23,fr49,fr559,fr51,fr105,fr391,fr53,fr35,fr560,fr366,fr165,fr19,fr561,fr62,fr562,fr563],[14,120,24,142,20,2,30,10,112,24,18,62,28,1,38,4,16]⟩,⟨[fr375,fr23,fr124,fr87,fr49,fr559,fr51,fr391,fr35,fr521,fr366,fr19,fr615,fr591,fr616,fr563],[4,48,16,8,8,40,4,8,32,24,8,8,12,4,24,1]⟩,⟨[fr45,fr46,fr0,fr87,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr231,fr170,fr223,fr177,fr270],[10,80,84,20,4,20,80,7,10,12,22,8,62,80,15,8]⟩,⟨[fr45,fr46,fr0,fr87,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr231,fr170,fr223,fr267,fr270],[10,80,84,5,4,20,20,22,10,12,22,8,62,80,15,8]⟩,⟨[fr45,fr46,fr0,fr199,fr99,fr49,fr51,fr52,fr223,fr504,fr521,fr366,fr166,fr633,fr634],[1,8,8,10,2,14,10,6,8,8,2,2,2,3,6]⟩,⟨[fr179,fr124,fr666,fr14,fr476,fr207,fr667,fr668,fr208,fr669,fr307,fr176,fr480,fr19,fr211],[4,2,3,16,8,8,2,1,4,1,0,4,8,30,8]⟩,⟨[fr45,fr46,fr0,fr87,fr230,fr173,fr48,fr49,fr268,fr51,fr52,fr504,fr56,fr507,fr158,fr675],[1,8,6,2,6,8,6,4,2,2,1,6,10,2,2,2]⟩,⟨[fr45,fr0,fr87,fr173,fr48,fr49,fr240,fr51,fr150,fr492,fr104,fr416,fr35,fr504,fr241,fr261,fr400],[36,18,16,17,25,72,188,36,7,8,50,5,278,18,116,58,72]⟩,⟨[fr72,fr61,fr124,fr87,fr12,fr73,fr47,fr48,fr62,fr268,fr74,fr188,fr65,fr19,fr306,fr114],[3,24,8,6,10,6,4,4,6,18,3,2,6,18,12,4]⟩,⟨[fr179,fr82,fr0,fr87,fr239,fr12,fr666,fr14,fr203,fr380,fr207,fr381,fr170,fr382,fr383,fr293],[1,8,9,2,6,1,2,2,8,1,1,1,9,6,2,2]⟩,⟨[fr375,fr83,fr87,fr239,fr12,fr173,fr49,fr51,fr376,fr101,fr35,fr241,fr170,fr471,fr529,fr682],[2,52,4,12,36,4,4,2,16,20,16,12,64,12,16,11]⟩,⟨[fr375,fr83,fr87,fr173,fr49,fr559,fr51,fr52,fr376,fr56,fr35,fr366,fr2,fr178,fr158,fr170,fr682],[2,28,2,22,6,8,3,1,8,14,16,4,4,18,2,32,4]⟩,⟨[fr375,fr87,fr12,fr173,fr49,fr282,fr51,fr376,fr174,fr35,fr177,fr388,fr270,fr5,fr170,fr683],[6,12,56,12,48,43,6,48,52,48,9,148,12,28,192,68]⟩,⟨[fr45,fr173,fr48,fr49,fr240,fr492,fr104,fr721,fr672,fr101,fr722,fr723,fr35,fr261,fr165,fr170,fr532],[48,26,30,48,96,11,18,2,24,48,30,0,288,30,11,52,24]⟩,⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr559,fr51,fr52,fr376,fr673,fr53,fr35,fr158,fr170,fr732,fr555],[19,32,20,44,8,50,38,28,9,12,6,38,104,90,78,24,116]⟩,⟨[fr45,fr0,fr152,fr173,fr48,fr49,fr268,fr51,fr492,fr52,fr35,fr232,fr366,fr158,fr738],[1,4,2,2,4,24,4,5,4,4,8,14,2,8,4]⟩,⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr51,fr52,fr376,fr472,fr35,fr366,fr158,fr170,fr683,fr62,fr740],[5,37,4,33,1,16,5,3,13,3,40,10,6,61,26,70,20]⟩,⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr559,fr51,fr52,fr376,fr473,fr35,fr158,fr170,fr741,fr742,fr743],[19,80,8,60,14,32,6,4,9,26,12,104,18,128,26,17,6]⟩]
private theorem frk19:FQ.allOk 16 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr29,fr30,fr0,fr39,fr225,fr93,fr5,fr6,fr31,fr139,fr32,fr143,fr33,fr131,fr37,fr235,fr429,fr58],[1,8,10,12,4,2,5,5,2,10,1,3,4,10,2,6,6,34]⟩,⟨[fr72,fr61,fr124,fr87,fr12,fr73,fr47,fr48,fr62,fr424,fr188,fr77,fr436,fr437,fr78,fr114,fr31,fr438],[6,48,4,24,20,12,47,47,24,6,1,24,6,6,12,2,60,6]⟩,⟨[fr29,fr83,fr30,fr0,fr39,fr3,fr93,fr31,fr139,fr32,fr143,fr33,fr138,fr271,fr133,fr37,fr235,fr444],[2,47,16,7,64,4,4,16,2,2,16,8,5,20,3,4,70,38]⟩,⟨[fr45,fr46,fr12,fr173,fr47,fr48,fr49,fr50,fr51,fr53,fr111,fr294,fr176,fr56,fr57,fr165,fr151,fr461],[8,64,4,16,64,64,16,12,8,32,12,0,16,48,16,20,3,3]⟩,⟨[fr45,fr46,fr12,fr173,fr47,fr48,fr49,fr50,fr51,fr53,fr54,fr294,fr176,fr56,fr57,fr165,fr151,fr461],[4,32,8,8,8,32,8,6,4,16,6,0,8,24,8,16,3,3]⟩,⟨[fr45,fr46,fr173,fr47,fr48,fr50,fr150,fr104,fr105,fr53,fr106,fr294,fr176,fr56,fr57,fr165,fr151,fr461],[16,128,16,68,128,20,20,16,16,64,20,0,20,64,32,64,37,5]⟩,⟨[fr45,fr46,fr173,fr47,fr48,fr49,fr50,fr51,fr150,fr53,fr111,fr294,fr176,fr57,fr165,fr151,fr461,fr56],[4,32,8,30,32,8,4,4,2,16,4,0,8,8,8,1,1,24]⟩,⟨[fr45,fr46,fr99,fr173,fr48,fr49,fr50,fr51,fr150,fr53,fr54,fr294,fr176,fr232,fr57,fr165,fr151,fr461],[6,48,4,8,48,48,10,6,8,24,10,0,12,36,12,44,5,5]⟩,⟨[fr45,fr46,fr173,fr48,fr50,fr465,fr104,fr416,fr105,fr53,fr106,fr294,fr176,fr57,fr165,fr151,fr461],[80,608,32,400,148,104,112,16,80,320,148,0,20,160,640,197,37]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr93,fr6,fr31,fr136,fr139,fr32,fr143,fr138,fr271,fr132,fr272,fr235,fr168],[4,32,12,36,8,8,7,92,16,6,4,9,6,17,84,8,18,60]⟩,⟨[fr72,fr61,fr124,fr87,fr12,fr73,fr62,fr320,fr74,fr88,fr188,fr111,fr278,fr321,fr269,fr114,fr178,fr484],[12,96,384,24,8,24,24,196,12,3,96,196,3,736,24,192,1400,736]⟩,⟨[fr72,fr61,fr124,fr87,fr14,fr73,fr48,fr371,fr492,fr424,fr188,fr493,fr373,fr114,fr463,fr178,fr484],[1,8,4,1,3,5,3,4,1,1,1,3,2,2,2,2,6]⟩,⟨[fr194,fr61,fr0,fr39,fr3,fr135,fr90,fr62,fr268,fr63,fr64,fr217,fr196,fr296,fr495,fr269,fr114,fr496],[3,24,40,56,6,134,6,158,10,40,3,14,40,152,2,4,28,134]⟩,⟨[fr194,fr61,fr0,fr39,fr3,fr135,fr47,fr410,fr62,fr63,fr320,fr64,fr217,fr196,fr321,fr269,fr114,fr496],[6,48,3,192,12,700,7,12,12,3,98,6,48,101,368,12,96,332]⟩,⟨[fr29,fr83,fr1,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr138,fr167,fr133,fr286,fr272,fr162,fr407,fr516],[2,52,18,4,12,4,16,3,2,16,6,16,3,4,4,64,24,8]⟩,⟨[fr29,fr39,fr3,fr49,fr6,fr31,fr136,fr32,fr7,fr33,fr138,fr167,fr397,fr133,fr396,fr389,fr517,fr518],[2,9,4,7,9,16,4,2,8,4,3,16,8,3,11,41,8,24]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr271,fr167,fr133,fr286,fr519,fr520],[16,532,36,512,32,32,136,10,16,128,32,36,144,128,26,8,130,1]⟩,⟨[fr29,fr83,fr1,fr39,fr3,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr167,fr133,fr146,fr407,fr524,fr520],[4,232,54,128,8,8,72,2,4,32,8,18,32,16,84,72,184,5]⟩,⟨[fr45,fr83,fr12,fr173,fr48,fr320,fr150,fr105,fr53,fr54,fr35,fr526,fr527,fr510,fr366,fr151],[6,19,3,1,37,11,4,6,4,11,48,24,12,11,8,12]⟩,⟨[fr45,fr83,fr0,fr12,fr48,fr320,fr105,fr53,fr200,fr54,fr533,fr35,fr202,fr534,fr510,fr151,fr530],[2,6,4,6,12,1,4,4,2,2,8,16,1,2,4,8,2]⟩,⟨[fr29,fr83,fr1,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr138,fr167,fr281,fr286,fr272,fr162,fr407,fr516],[2,52,18,1,12,4,4,6,2,16,6,16,3,4,4,64,24,8]⟩,⟨[fr60,fr83,fr47,fr14,fr6,fr136,fr412,fr413,fr77,fr404,fr91,fr539,fr540,fr463,fr162,fr409],[3,4,7,3,2,6,3,1,6,8,24,2,7,6,2,3]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr271,fr167,fr281,fr286,fr519,fr520],[16,532,36,512,6,32,32,36,16,128,32,36,144,128,26,8,130,1]⟩,⟨[fr29,fr83,fr1,fr39,fr47,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr167,fr281,fr146,fr407,fr524,fr520],[4,232,30,128,32,8,8,10,4,32,8,10,32,8,68,40,152,1]⟩,⟨[fr45,fr83,fr12,fr173,fr48,fr320,fr150,fr105,fr53,fr54,fr35,fr526,fr527,fr510,fr366,fr151],[6,19,3,1,37,11,4,6,4,11,48,24,12,11,8,12]⟩,⟨[fr72,fr83,fr0,fr62,fr371,fr75,fr246,fr91,fr504,fr609,fr373,fr294,fr35,fr610,fr611,fr612,fr578],[4,56,24,16,16,4,8,32,8,8,8,64,8,10,2,8,15]⟩,⟨[fr45,fr46,fr0,fr1,fr99,fr173,fr320,fr150,fr105,fr53,fr54,fr223,fr526,fr527,fr521,fr151],[6,48,40,29,8,4,11,4,6,12,11,48,24,12,8,12]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr3,fr410,fr62,fr320,fr64,fr65,fr403,fr546,fr644,fr622,fr229,fr321,fr269,fr645],[6,48,13,35,35,12,14,12,13,6,8,13,5,36,0,47,36,4,1]⟩,⟨[fr45,fr46,fr0,fr1,fr173,fr320,fr105,fr53,fr54,fr533,fr223,fr526,fr560,fr534,fr366,fr631,fr151],[6,48,48,28,14,10,6,8,10,12,47,16,2,5,4,1,12]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr109,fr31,fr139,fr277,fr143,fr256,fr141,fr226,fr625,fr284,fr235,fr114,fr214],[2,56,4,16,1,4,4,2,1,4,4,3,6,6,4,8,12,40]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr109,fr6,fr31,fr500,fr32,fr198,fr454,fr143,fr397,fr132,fr498,fr235,fr369,fr676],[6,48,16,20,12,12,31,72,12,10,15,4,5,16,52,12,10,8,8]⟩,⟨[fr60,fr61,fr1,fr39,fr3,fr135,fr90,fr62,fr545,fr320,fr64,fr65,fr403,fr625,fr321,fr306,fr389],[1,8,3,6,2,6,2,2,8,1,1,2,1,4,6,4,6]⟩]
private theorem frk20:FQ.allOk 18 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr29,fr83,fr30,fr0,fr39,fr445,fr93,fr6,fr198,fr446,fr360,fr7,fr212,fr144,fr447,fr448,fr434,fr147,fr444,fr449,fr450],[92,148,608,740,52,904,20,471,3,84,92,7,16,368,4,452,4,184,14,184,89]⟩,⟨[fr29,fr30,fr0,fr39,fr225,fr445,fr93,fr109,fr6,fr142,fr482,fr360,fr143,fr256,fr483,fr271,fr132,fr498,fr235,fr149,fr499],[44,352,192,300,126,504,64,24,277,192,22,214,75,170,214,151,340,88,150,428,504]⟩,⟨[fr29,fr30,fr0,fr39,fr109,fr482,fr198,fr446,fr360,fr143,fr447,fr229,fr508,fr509,fr498,fr235,fr149,fr499],[19,152,30,64,26,30,16,12,19,16,30,136,82,44,38,32,38,6]⟩,⟨[fr29,fr83,fr3,fr47,fr49,fr6,fr482,fr32,fr360,fr143,fr212,fr144,fr447,fr448,fr167,fr541,fr396,fr146,fr149,fr162,fr542],[210,273,50,344,177,566,147,20,190,37,40,252,147,500,1360,125,397,74,380,348,168]⟩,⟨[fr29,fr1,fr2,fr500,fr482,fr360,fr7,fr447,fr167,fr397,fr508,fr509,fr396,fr551,fr361,fr149,fr552,fr499,fr553],[15,15,80,110,5,15,20,5,120,10,56,30,30,14,30,22,4,4,9]⟩,⟨[fr29,fr2,fr6,fr31,fr500,fr32,fr360,fr7,fr144,fr447,fr167,fr434,fr541,fr556,fr165,fr91,fr557,fr107,fr407,fr558,fr553],[14,48,96,120,28,44,10,12,28,36,112,36,4,32,20,28,5,40,44,20,11]⟩,⟨[fr29,fr2,fr225,fr445,fr6,fr31,fr500,fr482,fr32,fr454,fr7,fr144,fr447,fr271,fr167,fr397,fr508,fr396,fr617,fr553,fr618],[6,8,4,36,6,28,32,4,14,8,2,12,4,6,48,8,36,12,8,3,16]⟩,⟨[fr29,fr0,fr2,fr3,fr445,fr500,fr482,fr360,fr7,fr144,fr447,fr271,fr170,fr167,fr397,fr508,fr396,fr149,fr553,fr619],[2,16,16,8,16,16,1,2,4,4,1,4,15,16,4,16,4,4,2,4]⟩,⟨[fr29,fr2,fr445,fr500,fr482,fr360,fr7,fr144,fr447,fr271,fr620,fr295,fr167,fr397,fr508,fr396,fr361,fr165,fr149,fr553,fr619],[25,176,200,194,16,25,44,42,16,48,0,100,200,34,200,50,8,176,50,22,50]⟩,⟨[fr29,fr1,fr39,fr445,fr482,fr360,fr143,fr447,fr620,fr295,fr167,fr508,fr396,fr551,fr361,fr235,fr166,fr149,fr617,fr407,fr619],[3,45,72,26,15,3,18,15,0,12,24,26,6,22,6,35,138,8,1,54,6]⟩,⟨[fr29,fr2,fr39,fr3,fr6,fr31,fr500,fr482,fr32,fr144,fr447,fr271,fr621,fr622,fr167,fr508,fr396,fr149,fr617,fr553],[4,8,8,8,16,8,8,8,4,8,8,8,32,0,32,32,8,8,4,1]⟩,⟨[fr29,fr1,fr2,fr39,fr3,fr445,fr6,fr482,fr198,fr360,fr7,fr623,fr144,fr447,fr448,fr167,fr396,fr361,fr149,fr553],[12,8,40,8,16,64,54,8,6,12,10,4,16,8,32,96,16,8,24,5]⟩,⟨[fr29,fr30,fr0,fr1,fr39,fr109,fr482,fr360,fr143,fr144,fr256,fr447,fr448,fr229,fr434,fr541,fr235,fr630,fr149],[2,16,8,2,4,6,1,4,1,4,2,2,8,14,1,2,2,1,8]⟩,⟨[fr29,fr1,fr39,fr3,fr6,fr31,fr482,fr198,fr446,fr454,fr143,fr256,fr447,fr670,fr621,fr622,fr625,fr498,fr167,fr369,fr168,fr516],[28,46,8,84,222,84,14,14,56,14,2,64,14,106,212,0,60,56,224,28,16,1]⟩,⟨[fr29,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr703,fr620,fr295,fr167,fr434,fr361,fr331,fr369,fr162,fr329,fr685],[6,12,256,5,58,52,48,4,40,52,208,12,48,35,8,36,104,192,96,4]⟩,⟨[fr29,fr83,fr1,fr109,fr482,fr198,fr360,fr143,fr623,fr447,fr621,fr622,fr167,fr361,fr68,fr162,fr702,fr701,fr685,fr709],[12,152,76,16,12,40,12,60,4,12,0,280,96,24,592,248,34,24,88,41]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr93,fr31,fr482,fr32,fr454,fr143,fr447,fr703,fr167,fr434,fr556,fr361,fr369,fr519,fr175],[2,71,15,64,4,4,16,2,22,20,16,15,20,16,13,80,4,34,16,6]⟩,⟨[fr29,fr83,fr1,fr39,fr109,fr31,fr482,fr32,fr143,fr447,fr620,fr295,fr167,fr434,fr361,fr763,fr369,fr519,fr407,fr520],[4,232,54,128,8,64,4,4,32,18,0,8,32,14,8,21,168,82,72,4]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr703,fr167,fr434,fr556,fr361,fr766,fr369,fr355],[4,151,27,128,8,8,32,3,40,36,32,4,27,36,32,24,144,4,16,6,62]⟩,⟨[fr29,fr83,fr3,fr109,fr31,fr482,fr32,fr454,fr7,fr144,fr447,fr448,fr803,fr167,fr434,fr396,fr556,fr630,fr369,fr389,fr804,fr407],[2,26,4,1,16,1,26,24,2,4,16,0,48,16,15,13,96,5,48,8,4,3]⟩,⟨[fr29,fr83,fr39,fr3,fr482,fr32,fr454,fr143,fr447,fr448,fr803,fr167,fr434,fr396,fr551,fr556,fr361,fr369,fr329,fr805,fr407,fr516],[4,184,96,8,12,112,108,24,72,0,216,32,60,8,32,424,8,216,12,8,64,9]⟩,⟨[fr29,fr83,fr39,fr3,fr109,fr31,fr32,fr454,fr143,fr144,fr447,fr448,fr803,fr167,fr508,fr434,fr369,fr684,fr58,fr387,fr685,fr819],[7,406,224,14,14,56,16,9,56,14,6,0,18,56,36,6,18,56,146,120,6,50]⟩,⟨[fr29,fr30,fr0,fr39,fr47,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr226,fr620,fr295,fr229,fr434,fr361,fr369,fr516],[146,1168,252,640,364,292,1168,95,22,124,160,204,252,248,0,292,1008,157,88,248,80]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr226,fr621,fr622,fr229,fr508,fr361,fr369,fr516],[73,584,126,320,146,182,146,270,126,11,62,80,102,126,124,314,0,504,314,44,124,40]⟩,⟨[fr29,fr30,fr0,fr39,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr703,fr620,fr295,fr229,fr434,fr870,fr369,fr409,fr516],[32,256,98,56,110,384,16,64,32,14,64,80,32,128,64,196,64,46,64,18,7]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr109,fr31,fr482,fr454,fr143,fr144,fr256,fr447,fr670,fr703,fr621,fr622,fr229,fr870,fr369,fr409,fr516],[32,256,26,88,64,118,128,16,32,22,64,64,16,128,32,128,0,180,54,64,10,11]⟩,⟨[fr29,fr83,fr0,fr2,fr3,fr500,fr32,fr454,fr7,fr447,fr703,fr167,fr397,fr434,fr396,fr551,fr556,fr361,fr891,fr369,fr553],[14,35,27,160,84,68,18,4,40,23,32,112,32,23,28,12,128,28,56,8,20]⟩,⟨[fr29,fr0,fr39,fr3,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr703,fr167,fr434,fr556,fr166,fr369,fr893,fr894],[2,12,56,4,4,16,1,18,16,14,4,12,16,16,11,64,72,4,2,28]⟩,⟨[fr29,fr0,fr2,fr3,fr93,fr109,fr31,fr500,fr482,fr32,fr454,fr7,fr144,fr447,fr703,fr167,fr508,fr895,fr172,fr369,fr553],[27,12,24,32,12,42,260,222,12,54,27,6,54,12,16,216,216,152,44,54,3]⟩,⟨[fr29,fr2,fr902,fr6,fr500,fr32,fr454,fr7,fr275,fr447,fr448,fr803,fr167,fr434,fr509,fr396,fr556,fr361,fr369,fr553],[12,12,2,6,48,20,12,6,4,12,0,28,96,12,16,12,96,24,24,3]⟩,⟨[fr29,fr0,fr2,fr6,fr31,fr500,fr32,fr454,fr7,fr144,fr447,fr448,fr803,fr167,fr434,fr396,fr556,fr361,fr452,fr369,fr903,fr553],[8,40,96,48,64,24,96,72,24,8,56,0,160,64,56,16,320,8,28,144,16,19]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr31,fr482,fr32,fr454,fr7,fr447,fr703,fr170,fr229,fr508,fr434,fr361,fr369,fr553],[4,32,48,24,8,8,32,6,6,2,6,11,2,37,38,8,5,8,4,3]⟩]
private theorem frk21:FQ.allOk 20 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr45,fr83,fr87,fr244,fr173,fr48,fr49,fr240,fr51,fr102,fr35,fr392,fr177,fr400,fr503,fr62],[1,2,2,2,2,6,10,2,1,2,8,2,2,2,2,4]⟩,⟨[fr45,fr83,fr124,fr87,fr244,fr12,fr173,fr48,fr49,fr268,fr51,fr150,fr105,fr505,fr506,fr35,fr507,fr151],[4,4,5,5,10,1,3,7,5,8,3,2,1,1,5,24,8,2]⟩,⟨[fr45,fr83,fr1,fr87,fr244,fr99,fr48,fr49,fr282,fr51,fr102,fr35,fr323,fr392,fr388,fr270],[1,2,1,2,6,2,8,2,3,1,3,8,6,4,2,2]⟩,⟨[fr45,fr83,fr1,fr87,fr244,fr48,fr49,fr282,fr51,fr102,fr35,fr392,fr323,fr510,fr388,fr270],[1,4,3,2,6,6,2,3,1,3,8,4,6,2,2,2]⟩,⟨[fr45,fr83,fr1,fr87,fr244,fr99,fr48,fr268,fr105,fr200,fr506,fr35,fr521,fr366,fr151,fr522,fr523],[3,6,12,6,40,6,6,18,9,6,18,24,6,6,18,4,12]⟩,⟨[fr45,fr83,fr1,fr87,fr99,fr240,fr51,fr102,fr35,fr323,fr177,fr388,fr270,fr525,fr523],[1,2,3,2,2,8,1,1,8,2,1,2,2,2,4]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr240,fr51,fr101,fr102,fr231,fr35,fr323,fr177,fr531,fr532],[20,22,30,14,8,40,56,160,20,24,4,3,160,104,4,13,16]⟩,⟨[fr29,fr83,fr39,fr3,fr47,fr109,fr31,fr136,fr32,fr143,fr167,fr397,fr396,fr286,fr272,fr535],[4,52,24,8,24,6,8,24,4,6,32,2,2,8,8,3]⟩,⟨[fr45,fr83,fr1,fr87,fr244,fr240,fr282,fr51,fr102,fr35,fr267,fr510,fr388,fr270,fr543,fr523],[2,8,9,1,4,12,3,2,3,16,3,4,4,4,4,8]⟩,⟨[fr29,fr39,fr3,fr31,fr136,fr32,fr7,fr33,fr167,fr397,fr281,fr396,fr272,fr389,fr517,fr518],[2,10,1,4,18,2,6,2,16,4,3,4,2,34,6,18]⟩,⟨[fr45,fr83,fr1,fr87,fr244,fr99,fr48,fr268,fr105,fr200,fr506,fr35,fr521,fr366,fr151,fr91,fr523],[1,2,4,2,12,2,2,6,3,2,6,8,2,2,6,4,4]⟩,⟨[fr45,fr83,fr1,fr87,fr240,fr282,fr51,fr102,fr35,fr323,fr510,fr388,fr270,fr544,fr219,fr523],[2,8,9,4,12,3,2,3,16,12,4,4,4,12,16,8]⟩,⟨[fr60,fr0,fr39,fr3,fr47,fr410,fr62,fr545,fr320,fr64,fr65,fr403,fr546,fr91,fr547,fr389,fr548],[10,2,2,5,4,20,20,80,2,10,12,2,8,80,15,2,8]⟩,⟨[fr45,fr0,fr240,fr282,fr51,fr102,fr35,fr323,fr531,fr388,fr554,fr270,fr165,fr19,fr555,fr523],[4,3,32,3,4,3,32,24,4,4,8,8,1,8,12,8]⟩,⟨[fr199,fr244,fr14,fr48,fr572,fr246,fr506,fr504,fr573,fr521,fr165,fr574,fr575,fr576,fr91,fr577,fr578,fr579],[4,24,4,12,4,4,12,4,4,24,44,8,1,8,8,8,12,1]⟩,⟨[fr45,fr0,fr48,fr105,fr53,fr200,fr231,fr35,fr504,fr364,fr531,fr175,fr165,fr19,fr574,fr91,fr580],[1,94,8,18,46,17,29,8,56,42,19,110,48,2,44,34,18]⟩,⟨[fr375,fr23,fr244,fr49,fr559,fr51,fr52,fr391,fr35,fr364,fr521,fr366,fr165,fr19,fr591,fr592,fr563],[8,32,32,32,72,16,8,8,64,32,8,16,8,16,14,8,25]⟩,⟨[fr45,fr46,fr0,fr1,fr99,fr49,fr282,fr51,fr101,fr102,fr231,fr175,fr176,fr223,fr177,fr167,fr530],[2,16,36,24,4,16,1,2,4,4,8,0,4,16,3,24,8]⟩,⟨[fr45,fr46,fr0,fr1,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr175,fr176,fr223,fr177,fr214],[2,16,12,8,4,4,16,1,2,4,4,0,4,16,3,8]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr173,fr49,fr282,fr51,fr101,fr102,fr231,fr355,fr190,fr223,fr323,fr270,fr631],[6,48,48,35,12,14,12,13,6,8,13,5,36,0,47,36,4,1]⟩,⟨[fr45,fr46,fr0,fr244,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr231,fr175,fr176,fr223,fr323,fr270,fr165],[5,40,11,30,2,10,10,11,5,6,11,4,0,10,40,30,4,31]⟩,⟨[fr45,fr46,fr0,fr1,fr244,fr99,fr49,fr282,fr51,fr101,fr102,fr231,fr175,fr176,fr223,fr323,fr167,fr530],[1,8,18,12,6,2,2,2,1,2,2,4,0,2,8,6,12,4]⟩,⟨[fr45,fr0,fr244,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr231,fr175,fr176,fr223,fr323,fr35,fr166,fr530],[1,3,6,1,2,2,2,1,2,2,1,0,2,8,6,8,2,1]⟩,⟨[fr45,fr46,fr0,fr244,fr173,fr49,fr282,fr51,fr101,fr102,fr175,fr176,fr223,fr323,fr643,fr214],[1,8,2,6,4,2,2,1,2,2,0,2,6,6,2,4]⟩,⟨[fr659,fr0,fr39,fr3,fr99,fr660,fr49,fr50,fr320,fr661,fr662,fr663,fr664,fr196,fr507,fr35,fr158,fr184],[82,3,160,6,3,1,190,3,30,27,57,24,44,33,120,480,114,166]⟩,⟨[fr72,fr87,fr90,fr73,fr48,fr62,fr371,fr74,fr88,fr75,fr76,fr245,fr671,fr5,fr91,fr475,fr178,fr578],[25,10,16,2,5,42,34,5,5,12,8,16,34,9,136,24,2,4]⟩,⟨[fr45,fr124,fr87,fr48,fr49,fr268,fr320,fr51,fr150,fr104,fr416,fr52,fr672,fr106,fr507,fr35,fr158,fr184],[83,92,35,64,166,20,25,37,14,66,8,46,46,25,120,464,92,76]⟩,⟨[fr375,fr46,fr124,fr87,fr173,fr49,fr320,fr51,fr52,fr376,fr673,fr111,fr201,fr507,fr5,fr47,fr168,fr158],[60,538,108,72,40,208,30,56,52,7,16,30,56,120,14,201,186,104]⟩,⟨[fr45,fr83,fr0,fr87,fr173,fr49,fr268,fr51,fr150,fr416,fr52,fr35,fr504,fr364,fr531,fr507,fr158],[13,12,16,8,24,36,74,18,2,2,5,100,4,48,6,26,10]⟩,⟨[fr45,fr46,fr0,fr87,fr244,fr12,fr173,fr49,fr282,fr51,fr150,fr174,fr223,fr504,fr323,fr270,fr5],[4,32,17,8,24,11,8,8,10,4,2,10,19,17,24,8,13]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr230,fr173,fr49,fr282,fr51,fr150,fr102,fr223,fr504,fr323,fr531,fr400],[4,32,34,18,2,2,10,8,8,4,1,8,32,2,24,3,8]⟩,⟨[fr45,fr46,fr0,fr1,fr12,fr152,fr173,fr273,fr49,fr282,fr51,fr150,fr234,fr223,fr504,fr323,fr400,fr675],[6,48,53,27,1,1,12,10,12,13,6,6,13,48,26,40,12,4]⟩]
private theorem frk22:FQ.allOk 17 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr29,fr0,fr2,fr3,fr31,fr136,fr277,fr32,fr7,fr138,fr167,fr265,fr272,fr303,fr165,fr91,fr553,fr569],[8,9,48,8,16,76,1,8,12,1,64,4,22,32,23,16,6,6]⟩,⟨[fr29,fr83,fr0,fr2,fr255,fr31,fr500,fr32,fr454,fr7,fr144,fr271,fr167,fr397,fr566,fr361,fr91,fr570,fr571,fr553],[28,120,40,32,112,112,176,56,28,8,48,40,224,40,112,8,56,28,28,11]⟩,⟨[fr29,fr0,fr2,fr3,fr255,fr136,fr277,fr32,fr7,fr138,fr167,fr395,fr265,fr272,fr165,fr91,fr338,fr553],[8,9,48,8,16,76,1,8,12,1,64,48,4,16,23,16,16,6]⟩,⟨[fr29,fr0,fr2,fr3,fr255,fr31,fr136,fr277,fr32,fr7,fr138,fr167,fr395,fr265,fr165,fr91,fr608,fr553],[8,9,48,8,16,16,76,1,8,12,1,64,48,4,23,16,16,6]⟩,⟨[fr29,fr1,fr39,fr31,fr277,fr32,fr143,fr138,fr167,fr395,fr265,fr286,fr272,fr303,fr166,fr91,fr565,fr407,fr553],[8,90,256,16,38,8,64,38,64,48,8,72,16,16,440,16,22,144,1]⟩,⟨[fr29,fr2,fr3,fr6,fr136,fr277,fr32,fr7,fr138,fr167,fr395,fr265,fr286,fr564,fr272,fr613,fr91,fr407,fr553],[12,24,20,78,24,28,12,6,28,96,72,2,16,24,24,80,24,32,3]⟩,⟨[fr29,fr2,fr39,fr49,fr136,fr277,fr32,fr7,fr33,fr138,fr167,fr395,fr265,fr396,fr564,fr409,fr553],[2,30,6,10,8,2,2,6,4,2,16,12,2,14,4,8,3]⟩,⟨[fr29,fr1,fr2,fr3,fr31,fr136,fr277,fr32,fr198,fr7,fr33,fr138,fr167,fr395,fr396,fr614,fr553],[4,7,16,8,32,28,1,4,4,4,8,1,32,24,8,24,2]⟩,⟨[fr29,fr1,fr2,fr3,fr31,fr136,fr277,fr32,fr7,fr33,fr138,fr167,fr397,fr395,fr265,fr396,fr272,fr219,fr553],[16,33,144,8,32,52,23,16,36,16,23,128,32,96,12,112,16,80,18]⟩,⟨[fr29,fr2,fr39,fr255,fr49,fr31,fr136,fr277,fr32,fr33,fr138,fr271,fr303,fr295,fr167,fr395,fr396,fr565,fr409,fr553],[6,28,28,36,20,12,16,8,6,12,8,24,0,12,48,36,32,18,24,27]⟩,⟨[fr29,fr2,fr3,fr255,fr47,fr6,fr31,fr136,fr277,fr32,fr7,fr33,fr138,fr167,fr397,fr395,fr396,fr235,fr624],[3,16,6,18,8,6,6,16,2,3,4,6,2,24,4,18,6,10,3]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr255,fr47,fr109,fr31,fr277,fr32,fr143,fr138,fr227,fr395,fr286,fr272,fr235,fr497],[3,24,50,96,6,346,54,6,6,50,3,24,50,200,182,6,6,48,164]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr255,fr93,fr109,fr31,fr277,fr32,fr143,fr138,fr229,fr625,fr395,fr286,fr272,fr235],[7,56,13,24,14,42,8,6,14,21,7,6,21,50,34,42,14,14,12]⟩,⟨[fr29,fr30,fr1,fr39,fr93,fr109,fr31,fr277,fr143,fr256,fr138,fr303,fr295,fr229,fr286,fr272,fr235,fr628,fr407],[7,56,13,24,8,6,14,21,6,14,21,0,14,50,14,14,12,21,34]⟩,⟨[fr29,fr30,fr1,fr39,fr93,fr31,fr32,fr143,fr138,fr303,fr295,fr229,fr133,fr286,fr272,fr235,fr629,fr291,fr407],[14,112,35,48,28,208,62,12,45,0,28,100,45,40,28,24,48,12,80]⟩,⟨[fr29,fr30,fr0,fr39,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr303,fr295,fr229,fr133,fr235,fr630,fr189,fr407],[10,80,8,16,36,80,5,10,4,20,20,0,20,68,15,8,8,40,12]⟩,⟨[fr29,fr30,fr39,fr255,fr109,fr277,fr32,fr143,fr33,fr138,fr271,fr303,fr295,fr229,fr395,fr272,fr235,fr630,fr632,fr407],[9,72,36,72,22,22,9,9,2,22,5,0,18,61,54,16,18,2,18,22]⟩,⟨[fr29,fr30,fr39,fr109,fr31,fr277,fr143,fr256,fr138,fr271,fr303,fr295,fr229,fr265,fr272,fr235,fr630,fr628,fr407],[12,96,48,28,24,30,12,24,30,5,8,22,82,1,24,24,2,36,32]⟩,⟨[fr72,fr61,fr124,fr255,fr12,fr73,fr646,fr48,fr277,fr74,fr88,fr424,fr188,fr647,fr489,fr490,fr373,fr114,fr463,fr648],[174,1136,804,416,24,188,46,687,252,16,229,158,161,32,252,312,348,322,316,288]⟩,⟨[fr29,fr83,fr39,fr3,fr109,fr31,fr482,fr32,fr665,fr454,fr143,fr623,fr447,fr170,fr625,fr498,fr167,fr369,fr168,fr516],[26,244,148,16,32,104,13,52,8,26,34,6,13,39,52,52,192,52,24,17]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr109,fr31,fr482,fr32,fr454,fr143,fr212,fr447,fr226,fr625,fr498,fr235,fr114,fr214,fr369],[30,404,45,144,36,20,104,15,28,26,26,8,15,28,60,60,52,78,228,52]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr255,fr109,fr408,fr31,fr500,fr454,fr143,fr256,fr257,fr625,fr498,fr235,fr114,fr214,fr369],[2,66,14,28,4,8,4,2,8,4,2,7,4,8,14,4,14,5,50,4]⟩,⟨[fr29,fr30,fr0,fr1,fr39,fr3,fr93,fr109,fr408,fr31,fr277,fr32,fr198,fr143,fr138,fr229,fr395,fr258,fr284,fr235],[4,32,14,6,8,2,2,6,3,8,8,4,1,2,8,30,24,6,8,4]⟩,⟨[fr29,fr30,fr1,fr3,fr255,fr109,fr31,fr136,fr277,fr32,fr143,fr33,fr138,fr625,fr395,fr286,fr235,fr162],[2,16,9,4,12,4,4,12,3,2,4,4,3,12,12,8,8,16]⟩,⟨[fr29,fr83,fr225,fr109,fr31,fr454,fr143,fr144,fr256,fr257,fr167,fr265,fr697,fr170,fr219,fr369,fr162,fr699,fr516,fr685],[10,233,10,107,32,6,80,40,20,36,80,9,12,45,87,12,320,20,43,63]⟩,⟨[fr29,fr83,fr3,fr109,fr360,fr143,fr144,fr256,fr447,fr167,fr434,fr700,fr170,fr219,fr369,fr162,fr699,fr701,fr516,fr685],[4,104,24,88,8,32,16,4,2,32,2,16,6,80,12,128,8,28,5,8]⟩,⟨[fr29,fr0,fr3,fr93,fr109,fr31,fr500,fr482,fr32,fr454,fr7,fr275,fr447,fr167,fr170,fr369,fr162,fr542,fr702,fr685],[40,28,32,4,4,128,108,13,40,24,4,24,13,320,67,48,56,80,4,52]⟩,⟨[fr29,fr83,fr3,fr109,fr6,fr31,fr32,fr143,fr144,fr613,fr622,fr167,fr566,fr331,fr219,fr369,fr162,fr699,fr409,fr701],[1,11,2,15,5,2,1,3,10,6,0,8,6,5,13,6,12,8,5,6]⟩,⟨[fr29,fr1,fr3,fr93,fr109,fr31,fr500,fr482,fr32,fr454,fr7,fr275,fr447,fr167,fr165,fr369,fr162,fr542,fr702,fr685],[40,39,32,4,4,128,108,13,40,24,4,24,13,320,28,48,56,80,4,52]⟩,⟨[fr29,fr1,fr3,fr47,fr109,fr31,fr482,fr32,fr143,fr144,fr447,fr167,fr434,fr166,fr369,fr162,fr701,fr516,fr685],[2,12,4,20,4,16,1,2,16,4,4,16,3,52,4,64,4,7,16]⟩,⟨[fr29,fr1,fr93,fr31,fr482,fr32,fr446,fr454,fr143,fr140,fr447,fr167,fr551,fr361,fr68,fr710,fr162,fr712,fr516,fr685],[45,126,128,126,42,29,48,52,20,34,42,224,56,56,58,154,148,104,36,168]⟩,⟨[fr29,fr83,fr1,fr49,fr408,fr31,fr277,fr32,fr198,fr143,fr33,fr138,fr167,fr395,fr258,fr68,fr715,fr162,fr516,fr685],[6,151,33,41,4,12,12,6,1,48,12,12,48,36,10,4,53,192,24,45]⟩]
private theorem frk23:FQ.allOk 19 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr72,fr61,fr124,fr14,fr73,fr47,fr48,fr62,fr74,fr88,fr492,fr75,fr188,fr245,fr678,fr373,fr114,fr475],[18,96,68,10,22,7,13,36,6,6,6,12,11,12,48,24,22,24]⟩,⟨[fr29,fr30,fr0,fr1,fr39,fr3,fr109,fr31,fr136,fr32,fr198,fr143,fr33,fr625,fr132,fr286,fr235],[5,40,8,14,16,10,10,40,36,5,6,4,10,6,30,26,8]⟩,⟨[fr375,fr46,fr124,fr244,fr12,fr173,fr49,fr476,fr282,fr51,fr376,fr174,fr175,fr176,fr323,fr388,fr270,fr5],[25,200,144,150,88,50,50,164,34,25,36,34,0,50,150,50,50,72]⟩,⟨[fr375,fr46,fr124,fr87,fr12,fr173,fr49,fr476,fr282,fr51,fr376,fr174,fr355,fr190,fr323,fr388,fr270,fr5],[25,200,144,50,88,50,50,164,34,25,36,34,150,0,150,50,50,72]⟩,⟨[fr194,fr0,fr1,fr3,fr47,fr410,fr62,fr371,fr64,fr372,fr195,fr680,fr77,fr91,fr475,fr162,fr302,fr681],[5,5,5,4,5,1,16,14,5,3,1,3,6,40,6,5,2,4]⟩,⟨[fr375,fr12,fr173,fr49,fr320,fr51,fr492,fr52,fr376,fr111,fr35,fr202,fr521,fr366,fr158,fr170,fr683,fr682],[4,32,8,48,24,8,8,4,32,32,32,8,80,8,8,128,44,5]⟩,⟨[fr194,fr0,fr410,fr62,fr371,fr372,fr217,fr289,fr692,fr91,fr373,fr693,fr170,fr475,fr162,fr694,fr695],[4,8,8,48,16,20,16,8,32,32,8,8,8,40,64,18,19]⟩,⟨[fr194,fr0,fr410,fr62,fr371,fr372,fr217,fr289,fr692,fr91,fr373,fr693,fr170,fr475,fr162,fr694,fr695],[4,8,8,48,16,20,16,8,32,32,8,8,8,40,64,18,19]⟩,⟨[fr72,fr83,fr48,fr62,fr371,fr74,fr88,fr75,fr188,fr91,fr296,fr713,fr373,fr2,fr714,fr475,fr170,fr695],[2,8,2,24,12,4,2,2,2,16,16,4,4,8,4,4,8,1]⟩,⟨[fr72,fr12,fr152,fr48,fr62,fr320,fr74,fr492,fr474,fr188,fr106,fr91,fr128,fr306,fr269,fr170,fr325,fr695],[42,74,86,284,336,79,42,70,84,52,142,336,63,148,84,208,32,18]⟩,⟨[fr60,fr83,fr0,fr3,fr47,fr410,fr6,fr62,fr545,fr413,fr724,fr65,fr725,fr726,fr91,fr727,fr162,fr548],[24,4,10,6,6,22,15,24,48,1,12,24,20,0,144,5,26,12]⟩,⟨[fr60,fr0,fr1,fr3,fr47,fr410,fr728,fr6,fr545,fr64,fr411,fr716,fr65,fr91,fr729,fr730,fr162,fr548],[264,14,14,90,14,168,3,32,856,264,35,72,200,1536,222,456,360,328]⟩,⟨[fr60,fr0,fr1,fr3,fr47,fr410,fr728,fr6,fr62,fr545,fr64,fr716,fr724,fr65,fr725,fr91,fr731,fr162],[11,1,1,9,1,9,4,13,31,18,3,1,4,18,17,64,18,13]⟩,⟨[fr45,fr83,fr0,fr12,fr173,fr273,fr48,fr51,fr150,fr52,fr53,fr35,fr364,fr158,fr574,fr525,fr739,fr738],[4,14,37,7,8,10,32,18,5,14,68,32,52,28,60,12,16,37]⟩,⟨[fr194,fr0,fr1,fr2,fr3,fr62,fr371,fr64,fr372,fr195,fr744,fr77,fr91,fr35,fr475,fr31,fr745,fr746],[5,11,11,10,4,16,17,8,3,4,3,14,40,4,6,17,4,3]⟩,⟨[fr60,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr545,fr64,fr65,fr196,fr91,fr397,fr128,fr306,fr389],[2,4,1,4,5,4,4,16,12,2,4,3,16,4,3,8,1]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr47,fr109,fr6,fr31,fr136,fr32,fr143,fr167,fr397,fr286,fr272,fr535],[4,52,2,24,8,22,8,2,8,24,4,6,32,2,8,8,3]⟩,⟨[fr45,fr83,fr0,fr87,fr244,fr230,fr48,fr49,fr51,fr53,fr35,fr504,fr364,fr324,fr158,fr189,fr574],[1,10,8,2,6,10,8,2,1,10,8,8,6,12,6,6,8]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr51,fr52,fr53,fr765,fr35,fr364,fr554,fr158,fr574,fr530],[1,10,26,2,16,2,8,8,7,6,22,6,8,18,6,12,20,26]⟩,⟨[fr60,fr0,fr39,fr62,fr545,fr64,fr790,fr65,fr725,fr726,fr91,fr310,fr727,fr68,fr389,fr791,fr792],[3,8,4,36,24,3,6,6,4,0,24,18,4,2,4,6,12]⟩,⟨[fr45,fr83,fr0,fr87,fr244,fr12,fr173,fr48,fr49,fr268,fr52,fr53,fr35,fr504,fr364,fr158,fr797],[1,6,4,2,2,4,2,4,4,4,1,2,8,4,2,2,2]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr320,fr52,fr53,fr54,fr201,fr223,fr202,fr35,fr158,fr530],[2,3,7,4,4,4,16,1,2,4,3,4,16,2,16,4,4]⟩,⟨[fr45,fr83,fr0,fr282,fr492,fr104,fr101,fr200,fr102,fr866,fr506,fr867,fr223,fr399,fr35,fr270,fr868],[10,1,7,7,6,20,12,20,7,30,0,8,80,24,80,8,4]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr282,fr101,fr200,fr102,fr866,fr223,fr531,fr35,fr270,fr868],[10,19,23,4,4,20,7,12,20,7,30,80,8,80,8,4]⟩,⟨[fr45,fr46,fr0,fr87,fr12,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr201,fr170,fr223,fr202,fr366,fr158],[6,48,52,12,4,12,48,5,2,4,4,12,8,40,48,7,8,8]⟩,⟨[fr45,fr46,fr0,fr87,fr244,fr99,fr49,fr282,fr200,fr102,fr866,fr170,fr223,fr388,fr270,fr523],[2,16,12,4,12,4,4,3,4,3,6,17,16,4,4,8]⟩,⟨[fr45,fr46,fr0,fr87,fr152,fr173,fr273,fr49,fr282,fr150,fr492,fr101,fr200,fr102,fr866,fr643,fr270,fr9],[6,48,4,54,46,60,9,12,4,5,4,8,12,4,18,48,4,114]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr225,fr90,fr410,fr62,fr64,fr411,fr65,fr725,fr726,fr229,fr310,fr876,fr718,fr877],[2,16,7,8,8,2,1,3,4,2,3,4,6,0,16,12,6,13,16]⟩,⟨[fr45,fr46,fr0,fr199,fr99,fr49,fr282,fr51,fr101,fr102,fr506,fr867,fr223,fr323,fr399,fr643,fr68,fr878],[12,96,26,4,47,24,26,12,24,26,0,8,73,72,28,23,20,8]⟩,⟨[fr29,fr30,fr0,fr39,fr47,fr4,fr109,fr6,fr31,fr136,fr32,fr679,fr143,fr397,fr286,fr272,fr235,fr883],[9,72,5,52,61,12,18,5,18,54,9,30,13,5,18,18,26,54]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr152,fr173,fr49,fr320,fr51,fr52,fr54,fr223,fr232,fr521,fr366,fr158],[1,8,8,6,4,2,2,16,2,3,2,2,8,10,4,2,4]⟩,⟨[fr45,fr46,fr0,fr99,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr223,fr202,fr643,fr908,fr158],[4,32,10,3,8,48,2,8,4,8,10,21,8,19,4,8]⟩]
private theorem frk24:FQ.allOk 17 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr29,fr30,fr1,fr39,fr47,fr4,fr109,fr6,fr31,fr277,fr32,fr679,fr665,fr143,fr33,fr141,fr625,fr286,fr235],[210,1554,128,932,135,133,357,502,420,315,210,49,63,233,420,315,128,840,466]⟩,⟨[fr29,fr83,fr1,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr138,fr167,fr133,fr272,fr162,fr684,fr58,fr685],[2,52,15,4,16,4,16,2,2,16,5,16,3,4,64,16,60,20]⟩,⟨[fr29,fr1,fr3,fr47,fr109,fr31,fr277,fr679,fr665,fr143,fr140,fr138,fr167,fr286,fr272,fr9,fr162,fr516,fr685],[80,270,124,176,78,80,90,660,2,210,40,90,476,120,120,1460,920,105,360]⟩,⟨[fr29,fr83,fr225,fr109,fr31,fr143,fr33,fr256,fr263,fr167,fr696,fr697,fr170,fr219,fr162,fr698,fr516,fr685],[4,104,16,32,8,32,16,8,12,32,12,12,24,24,128,8,19,24]⟩,⟨[fr29,fr83,fr1,fr3,fr109,fr31,fr277,fr32,fr143,fr138,fr167,fr133,fr286,fr272,fr162,fr329,fr407,fr516],[4,104,54,8,8,32,12,4,32,18,32,6,32,8,128,12,72,13]⟩,⟨[fr29,fr83,fr109,fr6,fr31,fr500,fr32,fr454,fr143,fr167,fr35,fr361,fr68,fr331,fr219,fr369,fr162,fr329,fr409],[2,7,13,7,8,8,4,2,1,16,16,4,8,7,9,4,4,2,7]⟩,⟨[fr29,fr2,fr93,fr6,fr31,fr500,fr32,fr454,fr7,fr167,fr132,fr361,fr68,fr710,fr165,fr331,fr369,fr409,fr711],[4,24,14,22,96,16,20,16,6,32,56,8,16,6,10,22,32,22,3]⟩,⟨[fr60,fr1,fr3,fr90,fr410,fr62,fr136,fr277,fr64,fr372,fr716,fr413,fr138,fr91,fr475,fr162,fr681,fr22,fr717],[26,27,24,12,4,76,68,9,40,14,4,8,9,176,28,36,52,12,36]⟩,⟨[fr29,fr0,fr47,fr4,fr6,fr31,fr277,fr32,fr198,fr679,fr446,fr143,fr212,fr141,fr167,fr162,fr608,fr516,fr718],[264,178,358,32,802,456,264,264,96,164,168,86,72,264,1536,704,528,43,178]⟩,⟨[fr29,fr0,fr2,fr3,fr109,fr6,fr31,fr500,fr454,fr7,fr623,fr144,fr226,fr167,fr165,fr369,fr542,fr719,fr720],[3,6,2,4,4,6,16,10,5,1,1,2,8,24,10,4,4,2,6]⟩,⟨[fr29,fr0,fr1,fr3,fr93,fr31,fr500,fr32,fr454,fr143,fr275,fr144,fr271,fr167,fr162,fr329,fr719,fr58,fr720],[5,35,21,4,1,16,10,5,3,3,3,10,14,40,21,8,2,20,14]⟩,⟨[fr29,fr83,fr0,fr225,fr735,fr31,fr32,fr446,fr143,fr275,fr33,fr167,fr696,fr162,fr329,fr698,fr736,fr516,fr718],[16,160,40,80,40,1112,8,8,56,8,64,128,100,248,52,32,360,15,40]⟩,⟨[fr29,fr83,fr0,fr47,fr109,fr6,fr31,fr500,fr32,fr679,fr454,fr143,fr167,fr35,fr361,fr369,fr162,fr329,fr718],[2,10,7,9,4,7,8,8,4,4,2,1,16,16,4,4,4,2,7]⟩,⟨[fr29,fr83,fr3,fr31,fr277,fr32,fr7,fr138,fr170,fr167,fr133,fr396,fr286,fr272,fr710,fr389,fr407,fr520],[4,28,8,56,6,4,6,18,54,32,12,38,8,8,30,24,34,3]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr268,fr320,fr51,fr52,fr53,fr54,fr767,fr35,fr526,fr768,fr366,fr158],[5,1,3,10,2,10,40,40,3,9,4,6,3,4,40,38,22,4,8]⟩,⟨[fr60,fr0,fr39,fr3,fr410,fr6,fr62,fr545,fr320,fr64,fr769,fr66,fr770,fr91,fr397,fr321,fr306,fr269,fr389],[48,18,2,19,86,46,96,188,47,48,10,47,22,364,18,88,96,96,2]⟩,⟨[fr60,fr83,fr410,fr6,fr545,fr64,fr411,fr679,fr769,fr65,fr403,fr404,fr405,fr91,fr128,fr406,fr540,fr806,fr389,fr807],[26,49,17,107,52,26,15,17,1,52,34,0,10,206,34,32,34,188,104,104]⟩,⟨[fr60,fr83,fr39,fr225,fr545,fr64,fr403,fr404,fr405,fr91,fr128,fr406,fr540,fr306,fr806,fr269,fr409,fr820],[2,28,20,5,12,2,3,0,9,16,3,9,4,4,16,4,1,20]⟩,⟨[fr45,fr83,fr199,fr48,fr51,fr52,fr54,fr533,fr828,fr35,fr202,fr510,fr829,fr366,fr389,fr158,fr830,fr740,fr831],[1,4,1,6,4,3,3,0,3,8,3,2,20,2,20,6,1,4,14]⟩,⟨[fr45,fr83,fr0,fr173,fr268,fr51,fr52,fr53,fr54,fr533,fr828,fr35,fr526,fr202,fr829,fr644,fr854,fr62,fr740],[2,7,3,4,16,10,8,4,3,0,12,16,16,3,32,24,8,36,4]⟩,⟨[fr60,fr0,fr39,fr47,fr4,fr6,fr320,fr64,fr679,fr790,fr66,fr404,fr405,fr91,fr397,fr128,fr306,fr806,fr269,fr389],[6,12,4,14,14,48,21,6,2,12,30,0,24,48,12,9,60,48,12,4]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr33,fr131,fr229,fr397,fr133,fr286,fr516],[12,96,82,56,24,98,24,96,18,12,14,24,36,82,82,18,48,7]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr229,fr397,fr35,fr286,fr516],[24,192,74,40,48,106,48,48,36,24,10,48,36,182,38,144,96,5]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr198,fr143,fr138,fr229,fr132,fr286,fr272,fr516],[38,304,52,136,76,20,76,304,52,38,62,34,52,270,228,56,76,17]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr33,fr35,fr138,fr229,fr397,fr286,fr516],[24,192,74,40,48,106,48,48,36,24,10,48,144,36,182,38,96,5]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr767,fr223,fr526,fr202,fr35,fr366,fr158],[10,22,26,20,4,20,80,15,18,8,12,26,8,80,32,11,80,8,16]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr410,fr62,fr320,fr64,fr411,fr413,fr65,fr403,fr404,fr405,fr229,fr91,fr865],[2,3,1,2,2,2,24,1,2,1,1,4,1,2,0,7,16,4]⟩,⟨[fr45,fr46,fr0,fr87,fr135,fr12,fr173,fr49,fr320,fr52,fr53,fr200,fr54,fr869,fr767,fr170,fr223,fr158,fr530],[2,16,18,4,8,2,4,8,1,2,4,4,1,8,2,15,16,4,2]⟩,⟨[fr45,fr46,fr0,fr173,fr320,fr51,fr52,fr53,fr54,fr533,fr828,fr223,fr202,fr534,fr643,fr829,fr158,fr530],[2,16,14,6,1,10,8,4,8,0,16,14,7,2,2,48,16,2]⟩,⟨[fr45,fr46,fr0,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr533,fr828,fr223,fr202,fr534,fr294,fr643,fr158,fr738],[2,16,14,6,48,1,10,8,4,8,0,16,14,7,2,48,2,16,2]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr3,fr410,fr62,fr320,fr65,fr289,fr403,fr879,fr404,fr405,fr229,fr539,fr880,fr12,fr881],[9,72,20,49,49,4,21,18,6,18,18,6,27,1,0,69,7,3,1,6]⟩,⟨[fr29,fr30,fr0,fr39,fr47,fr4,fr109,fr31,fr277,fr32,fr679,fr143,fr33,fr141,fr229,fr397,fr133,fr286,fr516],[36,288,26,184,58,84,72,288,54,36,48,46,72,108,242,26,54,144,23]⟩]
private theorem frk25:FQ.allOk 18 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr476,fr51,fr376,fr35,fr232,fr270,fr170,fr471,fr682],[1,14,2,10,2,8,4,1,4,8,6,2,16,4,3]⟩,⟨[fr375,fr83,fr87,fr12,fr49,fr476,fr51,fr376,fr35,fr56,fr388,fr270,fr324,fr170,fr682],[1,8,2,6,2,6,1,2,8,6,2,2,2,8,1]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr240,fr51,fr35,fr504,fr56,fr388,fr270],[1,4,2,2,4,2,2,2,6,1,8,2,6,2,2]⟩,⟨[fr10,fr11,fr426,fr13,fr14,fr476,fr15,fr16,fr85,fr17,fr19,fr183,fr748,fr478,fr211],[5,12,6,6,44,34,6,6,4,1,40,32,14,10,2]⟩,⟨[fr10,fr83,fr68,fr13,fr14,fr203,fr15,fr652,fr204,fr237,fr783,fr19,fr205,fr250,fr23,fr56,fr784],[21,12,12,16,42,62,21,6,42,16,0,156,6,19,10,36,14]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr240,fr51,fr35,fr504,fr56,fr388,fr270],[1,4,2,2,4,2,2,2,6,1,8,2,6,2,2]⟩,⟨[fr179,fr124,fr14,fr476,fr207,fr492,fr667,fr208,fr18,fr19,fr183,fr748,fr211,fr331],[1,3,16,8,3,3,2,2,2,8,10,6,4,3]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr240,fr51,fr35,fr504,fr56,fr388,fr270],[1,4,2,2,4,2,2,2,6,1,8,2,6,2,2]⟩,⟨[fr45,fr83,fr87,fr12,fr49,fr240,fr51,fr35,fr504,fr56,fr510,fr388,fr270],[1,4,2,6,2,6,1,8,2,6,2,2,2]⟩,⟨[fr375,fr83,fr87,fr49,fr476,fr51,fr391,fr35,fr267,fr270,fr19,fr331,fr62,fr921,fr772],[2,16,1,4,12,2,4,16,3,4,4,16,12,4,8]⟩,⟨[fr375,fr124,fr87,fr12,fr173,fr49,fr476,fr492,fr937,fr376,fr473,fr101,fr35,fr773,fr938,fr682],[80,440,124,296,78,80,120,740,2,90,40,120,476,1620,120,15]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr240,fr51,fr150,fr56,fr35,fr270,fr530],[2,10,7,4,9,4,8,4,8,2,1,12,16,4,7]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr51,fr101,fr35,fr267,fr529,fr214,fr530],[2,20,16,1,20,4,16,4,2,20,16,3,16,24,16]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr240,fr51,fr101,fr35,fr62,fr970,fr971],[4,11,3,8,11,8,3,8,29,4,11,32,19,3,3]⟩,⟨[fr0,fr2,fr1035,fr74,fr337,fr751,fr1036,fr1037,fr223,fr1038,fr1039,fr1040,fr530,fr578,fr759],[8,8,2,4,4,2,0,4,2,8,8,8,8,1,8]⟩]
private theorem frk26:FQ.allOk 15 frc26=true:=by decide +kernel
@[reducible] private noncomputable def frc27:List FQ.C:=[⟨[fr29,fr83,fr1,fr3,fr49,fr31,fr277,fr32,fr198,fr143,fr33,fr138,fr167,fr395,fr265,fr715,fr162,fr516,fr685],[4,94,16,2,34,8,8,4,1,32,8,8,32,24,3,42,128,16,30]⟩,⟨[fr29,fr0,fr2,fr3,fr109,fr6,fr31,fr500,fr454,fr7,fr212,fr144,fr257,fr402,fr167,fr165,fr369,fr542,fr719,fr720],[143,224,6,208,156,406,702,330,221,34,26,242,364,182,936,320,238,44,68,224]⟩,⟨[fr29,fr0,fr47,fr109,fr500,fr32,fr454,fr7,fr623,fr144,fr167,fr265,fr564,fr166,fr369,fr162,fr542,fr719,fr720],[55,66,16,44,146,88,33,3,33,74,440,22,176,2,48,54,36,6,22]⟩,⟨[fr29,fr83,fr0,fr225,fr109,fr31,fr32,fr454,fr143,fr275,fr144,fr167,fr265,fr369,fr162,fr329,fr699,fr737,fr58,fr718],[5,37,99,62,1,808,5,3,13,3,20,40,33,6,61,26,10,264,62,33]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr277,fr64,fr372,fr724,fr138,fr402,fr91,fr749,fr475,fr681,fr750],[234,359,103,304,88,48,164,352,352,103,64,134,152,103,20,1264,80,268,316,220]⟩,⟨[fr60,fr39,fr3,fr90,fr136,fr64,fr372,fr77,fr138,fr402,fr91,fr397,fr490,fr437,fr749,fr475,fr389,fr307,fr760,fr761],[9,114,18,18,72,53,44,26,20,44,72,52,62,20,114,22,114,66,8,72]⟩,⟨[fr29,fr39,fr6,fr31,fr32,fr7,fr138,fr303,fr295,fr167,fr397,fr133,fr396,fr272,fr710,fr389,fr517,fr520,fr762],[28,80,216,344,28,72,72,0,56,224,8,72,80,56,24,368,42,15,112]⟩,⟨[fr29,fr83,fr3,fr93,fr109,fr6,fr500,fr32,fr7,fr144,fr447,fr167,fr434,fr361,fr763,fr369,fr389,fr338,fr407],[36,42,72,2,70,162,136,36,10,8,54,288,54,64,5,40,40,288,54]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr62,fr136,fr64,fr372,fr413,fr77,fr138,fr402,fr91,fr437,fr749,fr475,fr746],[90,83,15,104,76,36,76,304,252,162,72,52,180,15,20,720,15,80,144,72]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr277,fr64,fr372,fr413,fr138,fr402,fr91,fr713,fr749,fr475,fr671],[30,47,21,38,22,12,22,69,88,21,54,24,19,21,5,240,24,20,48,60]⟩,⟨[fr60,fr83,fr3,fr410,fr136,fr64,fr679,fr769,fr372,fr77,fr138,fr549,fr808,fr91,fr437,fr550,fr540,fr749,fr475,fr389,fr809],[51,32,36,48,102,134,4,18,83,102,28,0,72,372,28,4,36,380,166,204,204]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr255,fr47,fr410,fr136,fr277,fr64,fr372,fr413,fr77,fr138,fr549,fr808,fr91,fr749,fr475,fr746],[10,17,5,16,4,16,4,4,8,5,28,18,8,20,5,0,20,80,56,36,8]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr62,fr136,fr277,fr64,fr372,fr413,fr138,fr549,fr808,fr91,fr713,fr749,fr475,fr671],[10,17,5,16,4,4,4,16,8,5,28,18,8,5,0,20,80,8,40,36,20]⟩,⟨[fr29,fr30,fr1,fr39,fr93,fr109,fr31,fr277,fr32,fr143,fr138,fr303,fr295,fr229,fr133,fr286,fr272,fr407,fr516],[14,112,26,48,16,12,112,21,14,12,42,0,28,100,21,28,28,68,6]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr93,fr109,fr31,fr277,fr143,fr256,fr138,fr257,fr613,fr622,fr229,fr286,fr272,fr407,fr516],[14,112,47,48,28,16,12,28,21,12,28,21,42,84,0,100,28,28,68,6]⟩,⟨[fr29,fr30,fr0,fr39,fr93,fr109,fr277,fr32,fr143,fr138,fr276,fr871,fr229,fr133,fr258,fr286,fr564,fr272,fr516,fr685],[12,96,2,40,14,10,18,12,10,36,0,24,86,18,24,24,96,24,5,34]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr93,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr276,fr871,fr229,fr395,fr614,fr12,fr516,fr685],[7,56,6,24,14,8,6,84,14,7,6,14,14,14,0,50,42,70,14,3,20]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr93,fr109,fr31,fr277,fr32,fr143,fr212,fr138,fr257,fr276,fr871,fr229,fr882,fr870,fr516,fr284],[4,24,2,13,1,1,4,7,2,3,2,1,2,1,7,0,11,4,2,1,8]⟩,⟨[fr29,fr0,fr2,fr3,fr47,fr109,fr6,fr31,fr277,fr32,fr7,fr33,fr138,fr402,fr167,fr397,fr395,fr286,fr27,fr553],[4,16,8,20,8,8,34,8,12,4,2,8,12,6,32,4,24,16,24,1]⟩,⟨[fr29,fr0,fr2,fr3,fr109,fr6,fr31,fr482,fr32,fr7,fr144,fr447,fr167,fr397,fr434,fr369,fr370,fr553],[2,8,16,4,4,20,16,1,2,4,4,4,16,4,3,4,4,1]⟩,⟨[fr29,fr2,fr255,fr31,fr500,fr32,fr454,fr7,fr144,fr167,fr397,fr566,fr396,fr165,fr892,fr369,fr553],[1,8,8,4,10,2,1,2,2,8,2,8,2,8,2,2,1]⟩,⟨[fr29,fr0,fr47,fr4,fr109,fr6,fr31,fr277,fr32,fr7,fr275,fr141,fr402,fr167,fr397,fr395,fr286,fr272,fr676,fr553],[24,70,30,20,24,126,48,52,16,6,8,52,16,192,70,64,48,48,16,3]⟩,⟨[fr29,fr0,fr1,fr2,fr3,fr93,fr6,fr31,fr482,fr32,fr454,fr7,fr275,fr140,fr144,fr447,fr167,fr369,fr542,fr553],[16,30,20,18,8,10,40,32,10,6,8,10,2,8,8,10,96,16,16,5]⟩,⟨[fr29,fr0,fr2,fr39,fr6,fr136,fr32,fr7,fr138,fr167,fr133,fr265,fr396,fr564,fr272,fr444,fr553],[4,6,18,2,12,16,4,4,6,32,6,4,8,32,8,4,1]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr482,fr32,fr454,fr143,fr447,fr229,fr397,fr35,fr361,fr235,fr369,fr676],[6,48,29,4,12,31,12,18,6,9,3,1,6,47,23,48,12,2,6,6]⟩,⟨[fr29,fr0,fr2,fr93,fr109,fr408,fr277,fr32,fr7,fr140,fr33,fr138,fr229,fr133,fr258,fr167,fr564,fr272,fr553],[98,88,88,96,4,2,73,2,46,48,4,88,350,15,76,592,160,144,23]⟩,⟨[fr29,fr0,fr2,fr3,fr93,fr109,fr31,fr277,fr32,fr7,fr33,fr138,fr229,fr133,fr265,fr167,fr564,fr272,fr553],[26,92,136,24,44,8,96,25,26,34,4,64,242,39,14,208,112,48,17]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr31,fr277,fr32,fr198,fr7,fr33,fr138,fr229,fr395,fr614,fr553],[2,16,20,16,8,4,4,16,4,2,2,2,4,4,18,12,12,1]⟩,⟨[fr29,fr83,fr1,fr39,fr31,fr482,fr32,fr454,fr143,fr447,fr167,fr916,fr361,fr91,fr369,fr684,fr58,fr407,fr917,fr918],[10,396,78,136,24,26,12,2,34,26,80,16,20,20,4,59,224,104,23,2]⟩,⟨[fr29,fr83,fr39,fr3,fr31,fr482,fr32,fr143,fr144,fr447,fr167,fr916,fr551,fr91,fr369,fr407,fr701,fr516,fr919],[8,464,256,4,16,40,8,64,16,40,64,12,96,16,28,160,28,25,120]⟩,⟨[fr29,fr83,fr1,fr39,fr31,fr500,fr482,fr32,fr454,fr143,fr140,fr447,fr167,fr551,fr361,fr91,fr923,fr407,fr516,fr918],[12,56,14,48,24,8,10,4,8,8,8,10,64,16,16,8,16,24,5,2]⟩,⟨[fr29,fr83,fr39,fr3,fr31,fr482,fr32,fr454,fr143,fr140,fr447,fr170,fr167,fr551,fr361,fr91,fr924,fr407,fr712,fr516],[38,516,304,16,64,39,8,18,64,24,39,133,208,52,52,28,16,172,52,45]⟩]
private theorem frk27:FQ.allOk 19 frc27=true:=by decide +kernel
@[reducible] private noncomputable def frc28:List FQ.C:=[⟨[fr375,fr87,fr173,fr49,fr559,fr51,fr52,fr376,fr472,fr53,fr35,fr178,fr158,fr170,fr683,fr62,fr743],[15,12,28,48,37,15,9,2,9,30,120,25,18,35,4,25,7]⟩,⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr559,fr51,fr52,fr376,fr673,fr53,fr35,fr158,fr170,fr683,fr747],[19,32,20,44,8,50,38,28,9,12,6,38,104,18,78,24,19]⟩,⟨[fr375,fr83,fr87,fr12,fr173,fr49,fr559,fr51,fr52,fr376,fr473,fr35,fr158,fr170,fr683,fr62,fr507],[19,20,8,20,14,32,26,4,9,6,12,104,18,48,12,40,26]⟩,⟨[fr0,fr48,fr14,fr74,fr337,fr751,fr752,fr753,fr504,fr754,fr755,fr756,fr389,fr757,fr167,fr758,fr759],[24,2,7,6,6,2,1,6,16,8,1,16,8,2,12,7,8]⟩,⟨[fr45,fr124,fr87,fr173,fr48,fr49,fr240,fr51,fr492,fr104,fr416,fr101,fr722,fr723,fr35,fr331,fr771,fr772],[20,21,24,12,50,540,20,20,9,22,6,40,50,0,148,21,100,20]⟩,⟨[fr10,fr83,fr84,fr426,fr778,fr13,fr14,fr476,fr15,fr17,fr779,fr780,fr19,fr183,fr478,fr23,fr211,fr781],[3,4,4,2,2,2,36,22,6,3,4,0,24,24,6,12,6,10]⟩,⟨[fr45,fr83,fr12,fr49,fr240,fr51,fr101,fr722,fr723,fr35,fr241,fr528,fr785,fr2,fr19,fr771],[5,4,6,60,40,5,10,6,0,40,30,2,4,4,10,10]⟩,⟨[fr45,fr83,fr124,fr87,fr12,fr173,fr795,fr48,fr49,fr240,fr51,fr796,fr722,fr723,fr35,fr771,fr400],[2,2,3,2,1,1,1,3,24,4,1,1,4,0,16,4,4]⟩,⟨[fr83,fr0,fr225,fr6,fr32,fr832,fr7,fr833,fr834,fr835,fr836,fr837,fr838,fr389,fr839,fr409,fr772,fr840],[12,36,20,3,14,14,3,0,18,28,5,28,28,12,3,26,28,20]⟩,⟨[fr45,fr83,fr124,fr87,fr173,fr48,fr240,fr51,fr150,fr721,fr101,fr722,fr723,fr35,fr863,fr864],[2,2,2,2,2,3,4,2,1,1,4,2,0,16,6,2]⟩,⟨[fr45,fr83,fr1,fr87,fr99,fr49,fr282,fr51,fr102,fr223,fr177,fr35,fr388,fr270,fr523],[2,4,2,4,4,16,3,2,6,16,3,16,4,4,8]⟩,⟨[fr72,fr23,fr87,fr90,fr73,fr48,fr62,fr268,fr74,fr88,fr76,fr91,fr296,fr306,fr269,fr578],[8,8,16,8,8,10,64,56,8,10,2,64,48,24,16,1]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr282,fr51,fr174,fr35,fr504,fr177,fr388,fr270],[2,2,16,4,14,4,16,16,3,2,6,16,16,3,4,4]⟩,⟨[fr10,fr11,fr426,fr778,fr13,fr14,fr476,fr15,fr85,fr17,fr779,fr780,fr19,fr183,fr748,fr478,fr211],[5,12,6,6,6,44,34,6,4,1,12,0,40,32,14,10,2]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr282,fr51,fr174,fr35,fr504,fr177,fr388,fr270],[2,2,16,4,14,4,16,16,3,2,6,16,16,3,4,4]⟩,⟨[fr10,fr904,fr426,fr13,fr203,fr380,fr15,fr905,fr779,fr780,fr19,fr382,fr383,fr756,fr293],[1,2,2,4,4,4,1,4,0,4,8,6,10,2,2]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr152,fr173,fr49,fr282,fr51,fr234,fr223,fr504,fr177,fr388,fr270,fr675],[10,80,88,72,16,28,20,88,15,10,32,80,16,17,20,20,8]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr48,fr49,fr282,fr51,fr174,fr35,fr504,fr267,fr388,fr270],[2,2,16,1,14,4,16,4,6,2,6,16,16,3,4,4]⟩,⟨[fr45,fr83,fr87,fr173,fr49,fr240,fr282,fr51,fr416,fr102,fr170,fr35,fr510,fr388,fr270,fr162,fr523],[10,16,26,6,20,24,9,10,3,9,27,74,11,20,20,30,25]⟩,⟨[fr60,fr39,fr3,fr47,fr62,fr545,fr64,fr91,fr397,fr547,fr540,fr306,fr269,fr389,fr911],[2,28,1,12,4,24,2,16,4,3,4,4,4,28,12]⟩,⟨[fr45,fr83,fr1,fr87,fr173,fr49,fr282,fr51,fr102,fr35,fr267,fr388,fr270,fr912,fr523,fr213],[2,52,18,1,4,4,6,2,6,16,3,4,4,16,24,20]⟩,⟨[fr45,fr83,fr1,fr87,fr48,fr49,fr282,fr51,fr101,fr102,fr35,fr267,fr19,fr523,fr878],[2,4,2,1,16,4,6,2,4,6,16,3,4,8,8]⟩,⟨[fr45,fr83,fr87,fr49,fr282,fr51,fr101,fr102,fr170,fr35,fr267,fr510,fr388,fr178,fr523],[2,20,1,4,6,2,4,6,18,16,3,16,8,12,8]⟩,⟨[fr45,fr83,fr12,fr49,fr268,fr51,fr52,fr53,fr35,fr504,fr56,fr510,fr178,fr389,fr158],[1,8,8,4,2,2,1,2,8,6,8,6,4,4,2]⟩,⟨[fr375,fr49,fr559,fr51,fr52,fr391,fr473,fr53,fr35,fr560,fr366,fr165,fr19,fr158,fr331,fr933,fr563],[136,242,350,39,67,82,82,78,760,12,112,220,108,134,164,22,41]⟩,⟨[fr45,fr83,fr87,fr49,fr282,fr51,fr101,fr102,fr35,fr267,fr510,fr388,fr170,fr178,fr523],[2,20,1,4,6,2,4,6,16,3,16,8,18,12,8]⟩,⟨[fr45,fr1,fr87,fr49,fr282,fr51,fr102,fr35,fr267,fr510,fr388,fr270,fr166,fr523,fr934],[2,18,1,4,6,2,6,16,3,16,4,4,32,8,12]⟩,⟨[fr45,fr83,fr0,fr12,fr173,fr48,fr49,fr268,fr51,fr52,fr53,fr35,fr56,fr301,fr158,fr530],[2,16,12,12,4,12,8,4,4,2,4,16,16,1,4,12]⟩,⟨[fr375,fr83,fr124,fr12,fr173,fr49,fr559,fr51,fr52,fr376,fr35,fr232,fr521,fr366,fr301,fr158,fr942],[6,40,16,8,12,72,44,12,6,4,48,48,20,12,3,20,8]⟩,⟨[fr375,fr83,fr87,fr99,fr49,fr51,fr391,fr53,fr35,fr560,fr158,fr331,fr574,fr942,fr921],[2,52,1,4,4,2,4,20,16,3,12,16,16,12,10]⟩,⟨[fr375,fr83,fr124,fr87,fr12,fr99,fr49,fr559,fr51,fr52,fr376,fr472,fr35,fr158,fr947,fr942,fr740],[15,56,47,12,34,3,48,34,15,9,5,9,120,28,30,10,26]⟩,⟨[fr375,fr83,fr124,fr87,fr12,fr173,fr559,fr937,fr105,fr376,fr35,fr366,fr358,fr158,fr942,fr740],[60,760,400,264,416,108,200,12,60,100,456,120,45,80,200,40]⟩]
private theorem frk28:FQ.allOk 16 frc28=true:=by decide +kernel
@[reducible] private noncomputable def frc29:List FQ.C:=[⟨[fr83,fr0,fr68,fr841,fr601,fr810,fr842,fr843,fr844,fr845,fr817,fr846,fr847],[2,3,1,1,2,2,0,2,4,4,4,3,4]⟩,⟨[fr1045,fr0,fr1,fr1046,fr687,fr1047,fr1048,fr1049,fr1050,fr689,fr1051,fr1052],[12,12,11,4,1,1,0,4,2,4,4,12]⟩]
private theorem frk29:FQ.allOk 12 frc29=true:=by decide +kernel
@[reducible] private noncomputable def frc30:List FQ.C:=[⟨[fr0,fr2,fr3,fr6,fr32,fr896,fr7,fr53,fr403,fr897,fr898,fr397,fr899,fr900,fr829,fr158,fr901,fr574,fr553],[6,8,1,2,3,4,2,2,1,0,7,5,2,1,12,8,1,2,1]⟩,⟨[fr29,fr0,fr1,fr2,fr3,fr4,fr93,fr6,fr31,fr136,fr32,fr7,fr140,fr33,fr280,fr906,fr167,fr137,fr907,fr553],[11,26,26,32,18,6,14,18,72,40,3,10,4,18,18,0,72,22,58,5]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr131,fr229,fr397,fr133,fr286,fr272,fr235],[6,48,41,28,12,49,12,48,9,6,7,18,41,41,9,12,12,14]⟩,⟨[fr45,fr46,fr0,fr87,fr99,fr173,fr320,fr51,fr52,fr53,fr54,fr767,fr644,fr190,fr223,fr202,fr643,fr829,fr366,fr158],[10,80,26,20,25,24,7,18,8,12,26,8,80,0,51,19,29,112,8,16]⟩,⟨[fr29,fr83,fr1,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr167,fr281,fr286,fr162,fr407,fr516],[2,52,18,1,12,4,4,6,2,16,4,6,16,3,8,64,24,8]⟩,⟨[fr60,fr39,fr3,fr47,fr410,fr62,fr545,fr320,fr64,fr403,fr770,fr644,fr622,fr91,fr321,fr540,fr306,fr269,fr27,fr389],[3,2,14,10,2,6,20,4,3,4,4,2,0,24,18,4,6,6,16,2]⟩,⟨[fr29,fr39,fr3,fr31,fr500,fr665,fr454,fr226,fr167,fr397,fr396,fr361,fr91,fr369,fr389,fr925,fr712,fr516],[20,64,28,120,80,4,40,60,152,12,12,40,24,20,64,8,60,15]⟩,⟨[fr29,fr83,fr1,fr39,fr3,fr31,fr277,fr32,fr143,fr33,fr138,fr167,fr281,fr286,fr91,fr172,fr407,fr917,fr926],[2,84,18,32,1,4,6,2,8,4,6,16,3,8,4,48,24,4,12]⟩,⟨[fr45,fr83,fr48,fr49,fr320,fr51,fr52,fr54,fr644,fr190,fr35,fr504,fr232,fr510,fr366,fr178,fr389,fr158],[1,7,3,24,1,5,4,1,0,6,8,4,14,5,2,3,16,8]⟩,⟨[fr29,fr1,fr2,fr3,fr47,fr31,fr136,fr277,fr7,fr623,fr140,fr33,fr138,fr167,fr396,fr286,fr27,fr407,fr553],[144,255,92,216,16,144,308,85,62,6,72,216,85,864,132,432,240,208,31]⟩,⟨[fr29,fr1,fr39,fr3,fr49,fr31,fr277,fr32,fr143,fr138,fr167,fr281,fr286,fr146,fr272,fr235,fr407,fr931],[2,30,64,1,112,4,10,2,16,10,16,3,20,8,4,24,40,116]⟩,⟨[fr29,fr83,fr3,fr31,fr277,fr32,fr143,fr138,fr167,fr281,fr396,fr286,fr272,fr235,fr170,fr162,fr58,fr407],[2,44,1,4,9,2,12,9,16,3,4,16,4,24,27,48,12,32]⟩,⟨[fr29,fr2,fr225,fr735,fr6,fr31,fr136,fr7,fr275,fr140,fr33,fr294,fr295,fr167,fr397,fr696,fr396,fr165,fr331,fr553],[52,124,44,18,62,56,80,46,4,24,80,232,0,320,124,80,44,96,80,23]⟩,⟨[fr29,fr2,fr3,fr4,fr6,fr31,fr500,fr32,fr454,fr7,fr167,fr397,fr35,fr396,fr361,fr165,fr331,fr369,fr553],[4,120,10,2,38,12,16,6,2,30,32,46,28,8,8,76,38,4,15]⟩,⟨[fr29,fr2,fr3,fr4,fr6,fr31,fr500,fr32,fr454,fr7,fr167,fr397,fr132,fr396,fr361,fr165,fr331,fr369,fr553],[1,16,6,4,6,24,4,5,4,4,8,8,14,2,2,12,6,8,2]⟩,⟨[fr45,fr83,fr1,fr87,fr49,fr268,fr320,fr51,fr52,fr54,fr35,fr526,fr510,fr768,fr366,fr389,fr158,fr523],[4,16,15,4,40,24,5,6,2,5,32,28,8,28,8,8,4,12]⟩,⟨[fr29,fr83,fr0,fr3,fr47,fr109,fr6,fr31,fr32,fr143,fr167,fr916,fr361,fr369,fr162,fr409,fr939,fr819],[2,32,10,1,26,4,10,4,2,6,16,3,4,12,24,10,12,20]⟩,⟨[fr60,fr83,fr0,fr39,fr135,fr410,fr6,fr136,fr64,fr769,fr372,fr940,fr77,fr91,fr328,fr475,fr941,fr409,fr750],[18,20,10,18,80,14,10,20,34,4,22,6,36,136,3,44,80,10,16]⟩,⟨[fr29,fr0,fr39,fr3,fr93,fr6,fr31,fr32,fr143,fr144,fr271,fr167,fr916,fr369,fr699,fr291,fr409,fr939],[2,40,28,1,4,9,4,2,7,20,31,16,3,14,16,128,40,14]⟩,⟨[fr29,fr83,fr0,fr39,fr225,fr47,fr109,fr31,fr32,fr454,fr143,fr140,fr280,fr906,fr369,fr291,fr409,fr945,fr829],[1,25,13,52,3,8,24,14,5,8,12,2,0,13,16,6,13,12,26]⟩,⟨[fr60,fr1,fr3,fr410,fr62,fr136,fr277,fr64,fr372,fr940,fr413,fr77,fr138,fr91,fr475,fr162,fr717,fr746],[20,15,16,12,64,52,5,28,12,4,8,40,5,160,24,28,20,32]⟩,⟨[fr60,fr83,fr1,fr39,fr3,fr62,fr136,fr277,fr64,fr372,fr413,fr77,fr138,fr91,fr322,fr35,fr475,fr717,fr746],[20,28,15,24,16,64,52,5,32,12,12,40,5,160,12,4,24,20,32]⟩,⟨[fr45,fr83,fr1,fr87,fr99,fr48,fr320,fr105,fr53,fr200,fr54,fr533,fr644,fr190,fr35,fr91,fr948,fr963,fr743],[2,4,5,4,4,16,3,6,4,4,3,12,24,0,16,8,8,12,8]⟩,⟨[fr60,fr83,fr1,fr39,fr3,fr410,fr6,fr277,fr64,fr372,fr940,fr413,fr77,fr138,fr91,fr475,fr214,fr717,fr746],[10,14,1,14,8,6,26,9,14,6,2,4,20,9,80,12,32,10,16]⟩,⟨[fr60,fr83,fr39,fr3,fr47,fr410,fr6,fr62,fr277,fr64,fr372,fr716,fr77,fr138,fr91,fr540,fr717,fr964,fr746],[38,53,60,40,9,15,99,100,33,56,18,12,76,33,208,1,32,36,56]⟩,⟨[fr60,fr0,fr2,fr39,fr3,fr47,fr410,fr6,fr62,fr277,fr372,fr77,fr289,fr138,fr692,fr91,fr475,fr22,fr720],[2,13,7,7,4,4,4,16,16,1,6,4,4,1,12,16,12,16,12]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr47,fr109,fr6,fr500,fr32,fr454,fr143,fr623,fr144,fr167,fr369,fr338,fr969,fr720],[15,86,9,50,12,37,12,9,22,24,9,8,9,22,120,18,48,8,9]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr277,fr64,fr372,fr413,fr77,fr138,fr91,fr31,fr720,fr987],[10,25,11,12,8,14,8,26,32,5,16,6,6,20,5,80,64,6,12]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr47,fr109,fr6,fr31,fr500,fr32,fr454,fr143,fr623,fr167,fr369,fr409,fr939,fr498],[5,22,1,14,4,9,4,1,16,10,8,3,2,3,40,10,1,4,10]⟩,⟨[fr29,fr0,fr2,fr3,fr47,fr109,fr6,fr31,fr32,fr454,fr7,fr140,fr167,fr916,fr361,fr804,fr409,fr990,fr819],[66,330,424,29,138,68,330,116,26,24,122,32,400,23,100,196,330,48,292]⟩,⟨[fr29,fr0,fr2,fr39,fr3,fr109,fr6,fr31,fr500,fr32,fr454,fr7,fr140,fr167,fr916,fr804,fr409,fr990,fr498],[9,12,44,12,4,10,12,16,30,4,3,10,4,56,4,14,12,6,14]⟩,⟨[fr72,fr0,fr12,fr73,fr48,fr62,fr277,fr74,fr474,fr75,fr77,fr436,fr91,fr993,fr713,fr2,fr325,fr530,fr992],[28,224,176,55,224,68,93,34,1,6,56,93,224,45,136,23,12,224,12]⟩]
private theorem frk30:FQ.allOk 18 frc30=true:=by decide +kernel
@[reducible] private noncomputable def frc31:List FQ.C:=[⟨[fr29,fr30,fr0,fr2,fr93,fr31,fr482,fr32,fr454,fr7,fr447,fr703,fr620,fr295,fr229,fr397,fr434,fr361,fr909,fr369,fr553],[16,128,192,392,328,160,16,24,8,98,44,82,328,180,78,148,28,32,74,16,49]⟩,⟨[fr29,fr30,fr0,fr2,fr93,fr902,fr482,fr32,fr454,fr7,fr447,fr448,fr803,fr229,fr434,fr509,fr556,fr361,fr369,fr553],[4,32,32,8,8,2,4,48,44,2,32,0,92,34,28,8,208,8,88,1]⟩,⟨[fr29,fr30,fr0,fr2,fr93,fr482,fr32,fr454,fr7,fr144,fr447,fr448,fr803,fr229,fr397,fr434,fr541,fr556,fr369,fr553],[2,16,36,24,4,1,42,40,6,4,24,0,80,22,8,23,2,176,80,3]⟩,⟨[fr29,fr0,fr39,fr225,fr31,fr500,fr482,fr32,fr454,fr143,fr144,fr447,fr703,fr620,fr295,fr167,fr397,fr916,fr235,fr91,fr369,fr712],[38,252,128,73,444,272,100,222,184,32,76,100,184,736,0,304,152,149,356,76,76,292]⟩,⟨[fr29,fr83,fr1,fr39,fr225,fr31,fr482,fr32,fr454,fr143,fr447,fr448,fr803,fr620,fr295,fr167,fr916,fr551,fr361,fr91,fr407,fr712,fr516],[2,116,28,64,1,12,12,6,4,16,12,0,8,16,0,16,5,20,4,4,40,8,10]⟩,⟨[fr29,fr83,fr1,fr39,fr31,fr482,fr454,fr143,fr623,fr144,fr447,fr670,fr621,fr622,fr167,fr551,fr91,fr172,fr407,fr712,fr516],[6,220,55,124,28,9,8,30,2,12,9,14,28,4,48,24,8,24,64,16,19]⟩,⟨[fr29,fr83,fr31,fr500,fr482,fr32,fr454,fr7,fr275,fr447,fr620,fr295,fr167,fr397,fr541,fr396,fr219,fr369,fr389,fr917,fr498],[5,9,16,2,2,5,3,3,3,2,16,0,40,2,2,8,7,6,3,3,10]⟩,⟨[fr29,fr1,fr2,fr3,fr500,fr482,fr32,fr454,fr7,fr275,fr447,fr621,fr622,fr167,fr508,fr396,fr556,fr361,fr165,fr369,fr407,fr553],[8,9,4,8,28,3,8,4,4,4,3,32,0,64,8,4,24,16,8,8,8,2]⟩,⟨[fr29,fr83,fr0,fr39,fr47,fr109,fr6,fr482,fr360,fr143,fr275,fr144,fr256,fr447,fr448,fr803,fr167,fr509,fr58,fr939,fr720],[6,59,7,30,18,6,24,3,6,6,2,12,2,3,8,0,48,8,8,12,4]⟩,⟨[fr29,fr0,fr3,fr500,fr482,fr32,fr454,fr7,fr144,fr447,fr703,fr167,fr508,fr396,fr361,fr170,fr369,fr389,fr1006,fr409,fr990],[5,28,10,36,7,15,10,6,6,7,10,40,50,10,4,19,8,24,10,12,12]⟩,⟨[fr29,fr0,fr3,fr500,fr482,fr665,fr454,fr7,fr447,fr226,fr448,fr803,fr167,fr397,fr396,fr361,fr170,fr369,fr389,fr329,fr1006,fr990],[40,116,56,144,4,8,50,16,4,90,30,0,304,26,72,80,158,39,64,29,60,61]⟩,⟨[fr29,fr39,fr225,fr93,fr902,fr31,fr500,fr482,fr32,fr454,fr143,fr275,fr144,fr447,fr620,fr295,fr167,fr541,fr331,fr329,fr409,fr990],[32,188,152,4,4,112,44,5,36,24,32,20,64,5,720,0,256,88,253,112,72,48]⟩,⟨[fr29,fr3,fr47,fr31,fr500,fr482,fr32,fr454,fr7,fr623,fr144,fr447,fr167,fr508,fr541,fr165,fr91,fr389,fr990,fr967,fr1025],[16,10,5,40,96,7,20,4,4,4,32,7,128,56,7,13,24,8,8,36,21]⟩,⟨[fr29,fr0,fr39,fr225,fr93,fr31,fr500,fr482,fr32,fr454,fr143,fr144,fr447,fr703,fr620,fr295,fr167,fr916,fr369,fr329,fr990,fr967],[38,72,80,29,76,268,284,72,134,96,20,76,72,96,384,0,304,105,135,97,57,76]⟩,⟨[fr29,fr0,fr39,fr31,fr500,fr482,fr32,fr454,fr7,fr212,fr140,fr144,fr447,fr448,fr803,fr620,fr295,fr167,fr166,fr369,fr990,fr967],[23,13,30,106,6,13,48,41,4,6,8,38,13,0,52,104,8,104,11,74,8,20]⟩,⟨[fr29,fr30,fr0,fr39,fr445,fr109,fr31,fr482,fr454,fr143,fr144,fr447,fr226,fr620,fr295,fr229,fr508,fr870,fr369,fr409,fr516],[32,256,102,40,128,138,128,48,32,10,64,48,64,0,64,172,128,74,64,54,5]⟩,⟨[fr29,fr30,fr0,fr39,fr445,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr226,fr620,fr295,fr229,fr508,fr870,fr361,fr369,fr516],[113,904,210,256,506,408,398,210,27,86,64,118,210,172,0,226,658,506,182,108,172,32]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr482,fr32,fr454,fr143,fr144,fr447,fr226,fr621,fr622,fr229,fr508,fr361,fr369,fr516],[73,584,126,320,146,182,146,270,126,11,62,80,102,126,124,314,0,504,314,44,124,40]⟩,⟨[fr29,fr30,fr1,fr39,fr445,fr109,fr31,fr482,fr454,fr143,fr256,fr447,fr670,fr703,fr620,fr295,fr229,fr551,fr361,fr369,fr407,fr516],[6,48,13,24,32,12,16,7,2,6,12,7,20,2,0,12,42,4,12,4,20,3]⟩,⟨[fr29,fr30,fr0,fr39,fr445,fr47,fr109,fr31,fr482,fr454,fr143,fr256,fr447,fr670,fr703,fr620,fr295,fr229,fr870,fr369,fr516,fr498],[4,32,2,16,16,5,11,16,2,4,4,8,2,16,4,0,8,25,3,8,2,8]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr109,fr31,fr482,fr454,fr143,fr144,fr256,fr447,fr670,fr703,fr621,fr622,fr229,fr870,fr361,fr369,fr516],[188,1504,104,552,376,672,732,104,178,138,336,376,104,742,178,772,0,1070,296,40,356,69]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr31,fr482,fr32,fr454,fr7,fr447,fr703,fr170,fr229,fr508,fr916,fr361,fr369,fr553],[4,32,48,24,3,8,12,11,6,2,6,11,2,37,38,8,5,8,4,3]⟩,⟨[fr29,fr30,fr0,fr2,fr445,fr93,fr31,fr482,fr32,fr454,fr7,fr144,fr447,fr703,fr620,fr295,fr229,fr508,fr870,fr369,fr553,fr967],[8,64,22,48,40,53,24,22,12,4,12,16,22,4,0,16,39,56,37,8,6,16]⟩,⟨[fr29,fr30,fr0,fr2,fr93,fr31,fr482,fr32,fr454,fr7,fr144,fr447,fr703,fr620,fr295,fr229,fr397,fr508,fr909,fr369,fr553],[8,64,144,280,200,32,20,16,8,70,16,20,54,152,108,42,124,64,46,16,35]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr31,fr482,fr32,fr454,fr7,fr144,fr447,fr703,fr621,fr622,fr229,fr508,fr870,fr369,fr553,fr1032],[12,96,30,48,8,69,48,30,24,12,12,24,30,4,112,0,63,96,45,24,6,32]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr482,fr32,fr454,fr7,fr212,fr144,fr447,fr448,fr803,fr229,fr870,fr556,fr369,fr1041,fr553,fr967],[12,36,10,12,12,31,10,20,8,8,4,24,10,0,4,9,27,36,16,28,4,16]⟩,⟨[fr29,fr30,fr0,fr2,fr39,fr3,fr93,fr31,fr482,fr32,fr454,fr7,fr212,fr144,fr447,fr448,fr803,fr229,fr556,fr369,fr542,fr553],[6,32,5,47,41,6,2,14,5,10,4,4,2,4,5,0,2,18,4,8,8,2]⟩]
private theorem frk31:FQ.allOk 20 frc31=true:=by decide +kernel
@[reducible] private noncomputable def frc32:List FQ.C:=[⟨[fr45,fr1,fr87,fr49,fr268,fr320,fr51,fr104,fr52,fr54,fr35,fr232,fr521,fr366,fr158,fr523],[4,9,12,40,32,3,6,8,2,3,32,28,28,8,4,12]⟩,⟨[fr45,fr83,fr1,fr87,fr49,fr240,fr282,fr51,fr102,fr506,fr867,fr35,fr323,fr510,fr388,fr270,fr162,fr523],[1,4,6,5,2,6,3,1,3,0,3,8,6,2,8,2,6,7]⟩,⟨[fr29,fr1,fr39,fr3,fr6,fr31,fr136,fr32,fr7,fr33,fr167,fr397,fr281,fr91,fr389,fr702,fr920],[2,32,20,1,8,4,16,2,8,4,16,8,3,4,52,8,40]⟩,⟨[fr72,fr83,fr87,fr48,fr62,fr320,fr74,fr54,fr91,fr279,fr35,fr31,fr523,fr228,fr695,fr922,fr495],[2,16,1,12,4,4,2,4,16,3,4,8,4,4,1,2,4]⟩,⟨[fr45,fr83,fr1,fr99,fr48,fr49,fr282,fr51,fr101,fr102,fr175,fr176,fr35,fr267,fr523,fr878],[2,4,2,4,16,4,6,2,4,6,0,1,16,3,8,8]⟩,⟨[fr29,fr2,fr3,fr31,fr136,fr32,fr7,fr33,fr167,fr397,fr281,fr396,fr272,fr165,fr107,fr553],[2,24,1,4,18,2,6,2,16,4,3,4,2,10,6,3]⟩,⟨[fr60,fr0,fr39,fr4,fr410,fr6,fr62,fr320,fr64,fr679,fr790,fr769,fr724,fr65,fr66,fr91,fr397,fr306],[133,62,36,64,142,434,230,186,97,38,58,30,18,248,186,932,62,496]⟩,⟨[fr375,fr83,fr124,fr12,fr173,fr559,fr105,fr376,fr200,fr35,fr364,fr366,fr301,fr158,fr544,fr946,fr942,fr740],[6,208,112,92,12,20,12,28,6,48,12,12,3,14,12,18,38,16]⟩,⟨[fr60,fr39,fr3,fr410,fr6,fr62,fr320,fr64,fr65,fr403,fr546,fr91,fr547,fr168,fr389,fr962,fr881],[10,4,5,24,80,20,22,10,20,22,8,80,15,26,4,22,8]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr136,fr64,fr372,fr413,fr77,fr91,fr80,fr720,fr968],[5,10,3,6,4,7,4,3,16,10,8,3,3,10,40,16,3,10]⟩,⟨[fr60,fr0,fr39,fr47,fr410,fr6,fr62,fr136,fr64,fr372,fr413,fr77,fr91,fr892,fr475,fr720],[3,2,4,2,2,2,12,6,6,3,2,6,24,2,6,2]⟩,⟨[fr60,fr83,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr136,fr64,fr372,fr940,fr77,fr91,fr239,fr720,fr964],[5,10,3,9,4,10,1,3,16,10,5,3,3,10,40,4,3,10]⟩,⟨[fr45,fr0,fr87,fr12,fr173,fr48,fr49,fr268,fr52,fr53,fr866,fr765,fr35,fr560,fr158,fr988],[1,1,1,1,2,2,4,6,1,2,2,1,8,1,2,1]⟩,⟨[fr194,fr0,fr1,fr2,fr3,fr90,fr62,fr371,fr64,fr372,fr195,fr680,fr77,fr91,fr991,fr302,fr992,fr746],[26,80,80,76,19,16,76,128,26,12,28,12,52,208,9,32,24,40]⟩,⟨[fr194,fr0,fr62,fr790,fr372,fr217,fr287,fr77,fr692,fr91,fr456,fr693,fr170,fr168,fr475,fr162,fr325,fr760],[11,32,162,38,71,54,2,44,82,72,16,35,32,26,142,226,127,22]⟩,⟨[fr194,fr0,fr62,fr790,fr372,fr217,fr287,fr77,fr692,fr91,fr456,fr693,fr170,fr168,fr475,fr162,fr325,fr760],[11,32,162,38,71,54,2,44,82,72,16,35,32,26,142,226,127,22]⟩,⟨[fr194,fr0,fr4,fr62,fr64,fr790,fr372,fr217,fr288,fr91,fr373,fr170,fr328,fr162,fr325,fr387,fr964,fr750],[78,8,20,228,54,36,96,24,60,384,96,8,11,216,48,8,192,192]⟩,⟨[fr29,fr83,fr3,fr31,fr32,fr143,fr275,fr167,fr396,fr272,fr452,fr996,fr162,fr329,fr409,fr387,fr762],[4,38,8,8,2,12,2,32,2,8,18,1,54,6,2,38,16]⟩,⟨[fr60,fr83,fr0,fr39,fr225,fr728,fr6,fr62,fr545,fr413,fr724,fr65,fr91,fr729,fr540,fr1005,fr22,fr409],[24,62,20,26,34,15,5,504,36,1,12,36,144,50,22,160,28,42]⟩,⟨[fr45,fr83,fr87,fr240,fr282,fr200,fr102,fr866,fr506,fr867,fr35,fr510,fr388,fr554,fr270,fr170,fr162,fr830],[1,4,6,6,2,2,2,3,0,4,8,2,10,2,2,8,8,8]⟩,⟨[fr45,fr83,fr268,fr52,fr53,fr866,fr506,fr867,fr35,fr364,fr510,fr170,fr389,fr158,fr525,fr830],[2,8,12,7,4,9,0,10,16,8,4,8,8,14,6,4]⟩,⟨[fr45,fr83,fr49,fr240,fr282,fr51,fr101,fr102,fr506,fr867,fr35,fr323,fr510,fr1007,fr2,fr170,fr830],[2,8,24,12,1,2,4,1,4,0,16,12,4,20,8,7,4]⟩,⟨[fr375,fr49,fr51,fr52,fr391,fr473,fr53,fr355,fr190,fr35,fr2,fr959,fr165,fr19,fr683,fr1008,fr1009,fr740],[76,272,72,124,32,64,88,0,160,352,304,200,136,224,26,79,248,88]⟩,⟨[fr45,fr83,fr173,fr48,fr49,fr320,fr51,fr52,fr53,fr54,fr35,fr56,fr2,fr331,fr178,fr158,fr530],[2,4,16,16,8,1,4,2,4,1,16,16,8,13,12,4,12]⟩,⟨[fr45,fr48,fr51,fr104,fr52,fr53,fr355,fr190,fr35,fr364,fr399,fr2,fr331,fr158,fr525,fr530,fr740],[1,8,3,2,2,2,0,8,8,10,4,14,8,4,2,8,12]⟩,⟨[fr45,fr152,fr48,fr49,fr320,fr51,fr52,fr54,fr35,fr232,fr366,fr2,fr324,fr331,fr158,fr530],[1,2,8,24,1,5,4,1,8,14,2,8,2,5,8,4]⟩,⟨[fr45,fr48,fr150,fr105,fr506,fr355,fr190,fr35,fr364,fr399,fr366,fr2,fr324,fr331,fr530,fr963,fr740],[2,16,4,2,1,0,3,16,8,5,4,4,4,11,11,4,16]⟩,⟨[fr60,fr83,fr39,fr4,fr14,fr6,fr62,fr64,fr372,fr724,fr77,fr91,fr68,fr322,fr331,fr409,fr964,fr750],[75,80,108,16,28,60,186,39,72,54,96,384,62,70,60,60,144,96]⟩,⟨[fr72,fr83,fr0,fr12,fr73,fr48,fr62,fr371,fr74,fr75,fr91,fr19,fr373,fr2,fr475,fr325,fr992,fr738],[2,12,8,8,4,8,8,8,4,2,16,16,4,8,3,1,1,8]⟩,⟨[fr45,fr83,fr0,fr12,fr173,fr273,fr48,fr51,fr150,fr52,fr53,fr35,fr364,fr2,fr158,fr525,fr738,fr740],[4,30,37,7,8,10,32,18,5,14,8,32,52,16,28,12,37,60]⟩,⟨[fr375,fr83,fr124,fr99,fr49,fr320,fr51,fr104,fr52,fr376,fr473,fr111,fr35,fr366,fr2,fr683,fr1009,fr743],[115,102,716,58,242,338,43,16,84,140,78,338,608,152,86,448,168,1048]⟩,⟨[fr60,fr83,fr0,fr3,fr47,fr410,fr6,fr62,fr545,fr940,fr724,fr65,fr725,fr91,fr727,fr162,fr881,fr1025],[52,4,21,14,17,44,32,56,108,4,24,80,44,320,11,60,28,1]⟩]
private theorem frk32:FQ.allOk 17 frc32=true:=by decide +kernel
@[reducible] private noncomputable def frc33:List FQ.C:=[⟨[fr29,fr83,fr93,fr408,fr31,fr277,fr32,fr7,fr275,fr138,fr303,fr295,fr167,fr397,fr396,fr286,fr272,fr389,fr917,fr927],[6,14,112,27,12,9,3,10,3,9,108,66,48,2,11,12,12,31,10,120]⟩,⟨[fr29,fr83,fr39,fr225,fr6,fr31,fr277,fr32,fr7,fr623,fr33,fr138,fr303,fr295,fr167,fr397,fr258,fr396,fr219,fr917,fr928],[6,19,2,12,9,12,3,6,1,3,12,3,24,0,48,8,12,11,17,1,12]⟩,⟨[fr29,fr83,fr225,fr31,fr277,fr32,fr7,fr138,fr303,fr295,fr167,fr397,fr281,fr265,fr396,fr272,fr219,fr389,fr917,fr762],[2,17,5,4,3,2,3,3,24,0,16,4,3,3,13,4,9,12,3,8]⟩,⟨[fr29,fr83,fr1,fr39,fr3,fr93,fr31,fr277,fr32,fr143,fr138,fr613,fr622,fr167,fr395,fr286,fr272,fr58,fr407,fr929],[1,58,15,32,2,2,2,5,1,8,5,38,0,8,6,10,2,8,20,4]⟩,⟨[fr29,fr83,fr1,fr39,fr3,fr93,fr31,fr277,fr32,fr143,fr33,fr138,fr613,fr622,fr167,fr395,fr286,fr444,fr407,fr516],[1,58,15,32,2,2,2,5,1,8,2,5,6,0,8,6,12,4,20,5]⟩,⟨[fr29,fr1,fr3,fr93,fr6,fr31,fr277,fr32,fr7,fr33,fr138,fr167,fr395,fr396,fr286,fr452,fr389,fr407,fr930],[20,10,40,8,152,40,54,20,24,40,54,160,120,32,56,12,96,32,15]⟩,⟨[fr29,fr83,fr3,fr93,fr6,fr31,fr277,fr32,fr7,fr33,fr138,fr613,fr622,fr167,fr395,fr396,fr389,fr107,fr407,fr917],[3,20,6,4,18,6,6,3,4,6,6,18,0,24,18,2,16,12,4,4]⟩,⟨[fr29,fr0,fr2,fr3,fr47,fr6,fr31,fr482,fr32,fr7,fr144,fr447,fr167,fr397,fr916,fr396,fr369,fr370,fr553],[2,4,16,1,4,16,4,4,2,4,4,4,16,4,3,4,4,4,1]⟩,⟨[fr29,fr39,fr47,fr109,fr6,fr31,fr482,fr32,fr454,fr7,fr140,fr144,fr447,fr167,fr397,fr396,fr36,fr172,fr894,fr553],[36,8,12,2,36,72,12,12,24,10,24,48,12,192,10,22,48,24,48,5]⟩,⟨[fr29,fr3,fr31,fr500,fr482,fr454,fr7,fr140,fr447,fr167,fr551,fr361,fr165,fr170,fr91,fr369,fr389,fr407,fr932,fr553],[14,48,16,40,3,2,8,8,3,80,12,20,20,9,12,4,16,12,16,4]⟩,⟨[fr29,fr225,fr31,fr500,fr32,fr454,fr7,fr275,fr144,fr303,fr295,fr167,fr397,fr916,fr265,fr396,fr165,fr331,fr369,fr58,fr553],[38,157,108,144,38,16,12,16,76,736,0,304,120,17,92,28,272,276,32,280,6]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr93,fr31,fr32,fr454,fr143,fr144,fr276,fr402,fr167,fr566,fr369,fr699,fr291,fr409,fr939],[1,12,32,32,2,2,8,4,3,8,16,46,26,8,12,22,14,118,32,16]⟩,⟨[fr29,fr83,fr0,fr3,fr49,fr6,fr360,fr7,fr144,fr276,fr167,fr566,fr389,fr699,fr291,fr409,fr943,fr939,fr944],[9,24,12,18,142,74,9,2,72,62,72,36,8,54,34,12,22,18,160]⟩,⟨[fr60,fr83,fr1,fr39,fr410,fr62,fr136,fr277,fr64,fr372,fr716,fr77,fr138,fr303,fr295,fr91,fr168,fr475,fr717,fr746],[19,26,12,30,12,50,50,4,28,9,6,38,4,0,20,104,4,18,16,28]⟩,⟨[fr60,fr0,fr2,fr39,fr3,fr47,fr90,fr6,fr62,fr277,fr372,fr77,fr289,fr138,fr965,fr402,fr91,fr475,fr22,fr720],[2,7,7,7,4,2,4,16,16,1,6,4,4,1,12,6,16,12,16,6]⟩,⟨[fr29,fr83,fr39,fr47,fr109,fr6,fr500,fr360,fr143,fr623,fr144,fr276,fr871,fr167,fr265,fr58,fr939,fr966,fr967],[3,20,14,2,4,2,10,3,3,1,6,8,0,24,2,16,6,4,4]⟩,⟨[fr29,fr83,fr0,fr3,fr47,fr109,fr6,fr31,fr482,fr32,fr454,fr143,fr275,fr144,fr447,fr167,fr369,fr162,fr969,fr720],[30,65,29,24,92,6,62,96,11,30,18,16,18,44,11,240,36,118,16,18]⟩,⟨[fr29,fr83,fr1,fr3,fr109,fr31,fr482,fr32,fr454,fr7,fr275,fr144,fr447,fr167,fr980,fr369,fr389,fr969,fr975,fr966],[20,148,3,16,4,64,1,20,12,12,12,4,1,160,32,24,12,36,35,4]⟩,⟨[fr29,fr0,fr2,fr39,fr3,fr109,fr6,fr31,fr482,fr32,fr454,fr7,fr275,fr144,fr447,fr167,fr369,fr107,fr986,fr720],[20,27,85,41,16,4,72,64,15,20,12,20,12,60,15,160,24,92,20,12]⟩,⟨[fr29,fr83,fr0,fr39,fr47,fr109,fr6,fr482,fr446,fr360,fr143,fr275,fr144,fr256,fr483,fr167,fr68,fr409,fr939,fr967],[6,55,6,30,29,3,24,9,3,6,6,2,12,2,9,48,1,6,12,24]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr47,fr109,fr6,fr31,fr500,fr360,fr143,fr275,fr144,fr276,fr871,fr167,fr258,fr939,fr989],[5,33,4,18,1,13,4,9,4,10,3,3,2,10,5,0,40,5,6,4]⟩,⟨[fr29,fr83,fr0,fr39,fr3,fr47,fr109,fr6,fr31,fr500,fr32,fr360,fr143,fr623,fr144,fr276,fr871,fr167,fr265,fr939,fr989],[15,48,19,26,6,21,16,24,24,30,12,3,3,7,30,20,0,120,5,6,9]⟩,⟨[fr29,fr0,fr2,fr49,fr32,fr454,fr7,fr275,fr402,fr167,fr564,fr361,fr235,fr444,fr170,fr369,fr409,fr819],[1,11,1,1,3,3,1,1,2,8,8,2,1,3,5,6,6,4]⟩,⟨[fr29,fr0,fr2,fr408,fr500,fr32,fr454,fr7,fr140,fr276,fr871,fr167,fr396,fr564,fr361,fr170,fr369,fr409,fr56,fr819],[25,76,56,4,14,20,35,24,20,0,32,120,10,80,30,40,70,46,48,46]⟩,⟨[fr29,fr83,fr2,fr3,fr31,fr500,fr454,fr7,fr623,fr257,fr167,fr396,fr614,fr361,fr170,fr328,fr369,fr56,fr685],[12,16,8,12,72,48,6,4,4,18,96,16,36,24,36,1,12,8,20]⟩,⟨[fr29,fr83,fr2,fr225,fr31,fr454,fr7,fr212,fr144,fr257,fr167,fr258,fr396,fr452,fr697,fr170,fr219,fr369,fr699,fr409],[198,768,516,412,566,103,174,36,792,301,1296,301,1146,51,399,602,930,206,396,544]⟩,⟨[fr29,fr83,fr2,fr225,fr31,fr454,fr7,fr144,fr257,fr167,fr916,fr265,fr396,fr697,fr170,fr219,fr369,fr699,fr409,fr990],[52,211,396,214,296,96,99,416,148,416,52,37,515,192,185,411,186,312,256,6]⟩,⟨[fr29,fr83,fr3,fr31,fr482,fr32,fr454,fr143,fr140,fr144,fr447,fr167,fr396,fr452,fr170,fr369,fr162,fr329,fr685,fr967],[38,140,16,64,36,8,18,36,24,52,36,208,28,21,108,36,192,51,116,92]⟩,⟨[fr29,fr83,fr3,fr31,fr500,fr482,fr32,fr454,fr143,fr140,fr447,fr167,fr396,fr452,fr170,fr369,fr162,fr329,fr387,fr498],[38,68,16,64,24,7,8,18,12,24,7,208,28,20,21,36,96,4,68,52]⟩,⟨[fr29,fr0,fr4,fr109,fr31,fr482,fr32,fr198,fr665,fr454,fr7,fr447,fr167,fr361,fr68,fr213,fr170,fr389,fr990,fr685],[2,116,67,2,32,2,16,1,2,14,14,2,12,4,130,181,123,56,28,9]⟩,⟨[fr29,fr83,fr0,fr39,fr225,fr31,fr500,fr32,fr454,fr7,fr623,fr144,fr167,fr265,fr396,fr329,fr737,fr58,fr409,fr990],[5,4,30,2,16,256,10,8,3,1,3,10,40,10,4,4,80,12,14,6]⟩,⟨[fr29,fr83,fr39,fr109,fr31,fr482,fr32,fr665,fr454,fr143,fr623,fr144,fr447,fr167,fr68,fr170,fr329,fr107,fr990,fr685],[42,476,284,52,192,21,96,12,54,66,10,84,21,312,56,63,240,648,108,84]⟩]
private theorem frk33:FQ.allOk 19 frc33=true:=by decide +kernel
@[reducible] private noncomputable def frc34:List FQ.C:=[⟨[fr45,fr83,fr0,fr87,fr173,fr48,fr49,fr282,fr51,fr501,fr174,fr35,fr267,fr270,fr530,fr878],[2,2,2,1,4,2,4,6,2,14,6,16,3,4,2,4]⟩,⟨[fr45,fr83,fr87,fr99,fr49,fr282,fr51,fr101,fr102,fr35,fr267,fr510,fr948,fr949,fr878],[2,20,1,6,4,6,2,4,6,16,3,16,8,18,8]⟩,⟨[fr375,fr83,fr87,fr12,fr49,fr559,fr51,fr391,fr53,fr35,fr560,fr950,fr19,fr158,fr331,fr743],[18,12,9,56,36,152,18,8,36,144,27,16,36,32,32,8]⟩,⟨[fr375,fr83,fr87,fr49,fr559,fr51,fr52,fr391,fr957,fr53,fr35,fr958,fr959,fr19,fr960,fr158,fr331],[15,30,12,48,30,24,9,23,9,30,120,2,22,34,16,14,74]⟩,⟨[fr62,fr0,fr39,fr225,fr49,fr6,fr31,fr32,fr972,fr143,fr212,fr973,fr974,fr389,fr975,fr976,fr720],[112,78,968,308,70,78,294,154,154,150,14,100,308,298,111,266,78]⟩,⟨[fr375,fr83,fr124,fr12,fr230,fr49,fr51,fr52,fr376,fr957,fr35,fr977,fr158,fr62,fr978,fr979,fr743],[1,114,148,70,2,4,2,1,36,2,8,24,2,34,2,2,12]⟩,⟨[fr45,fr0,fr87,fr12,fr173,fr48,fr49,fr268,fr52,fr53,fr201,fr35,fr560,fr158,fr988],[1,2,1,2,2,2,4,6,1,2,2,8,1,2,2]⟩,⟨[fr375,fr83,fr49,fr51,fr52,fr376,fr35,fr560,fr366,fr938,fr1002,fr19,fr158,fr170,fr683,fr228,fr740],[10,260,24,12,2,80,80,16,20,111,4,20,4,320,53,196,104]⟩,⟨[fr375,fr83,fr173,fr49,fr105,fr376,fr472,fr957,fr35,fr560,fr938,fr1004,fr170,fr228,fr979,fr963,fr740],[52,468,32,28,38,155,14,15,416,180,176,134,692,504,104,76,96]⟩,⟨[fr45,fr83,fr1,fr87,fr99,fr48,fr49,fr282,fr51,fr101,fr102,fr35,fr267,fr830,fr878],[2,4,2,1,4,16,4,6,2,4,6,16,3,8,8]⟩,⟨[fr45,fr0,fr152,fr173,fr48,fr49,fr282,fr51,fr104,fr416,fr234,fr35,fr267,fr388,fr270,fr2,fr530],[28,16,15,31,104,56,44,28,17,8,44,208,2,56,56,19,16]⟩,⟨[fr45,fr83,fr124,fr173,fr48,fr49,fr240,fr104,fr721,fr101,fr260,fr722,fr35,fr261,fr2,fr878],[3,2,2,1,7,6,8,3,1,6,3,1,24,4,3,2]⟩,⟨[fr60,fr0,fr39,fr410,fr6,fr62,fr545,fr64,fr411,fr790,fr769,fr724,fr65,fr91,fr68,fr213,fr1027],[57,28,4,90,84,110,112,53,56,4,16,2,112,416,126,148,28]⟩,⟨[fr45,fr83,fr0,fr12,fr152,fr48,fr49,fr268,fr51,fr104,fr52,fr53,fr35,fr232,fr2,fr158,fr1028],[1,4,6,2,2,6,28,2,6,2,5,2,8,16,10,10,6]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr223,fr504,fr56,fr388],[2,16,12,5,4,8,4,4,3,2,4,3,16,4,12,8]⟩,⟨[fr45,fr83,fr1,fr87,fr99,fr49,fr282,fr51,fr101,fr102,fr223,fr267,fr35,fr388,fr523],[2,4,2,1,4,4,6,2,4,6,16,3,16,8,8]⟩,⟨[fr45,fr46,fr0,fr199,fr12,fr173,fr49,fr101,fr260,fr307,fr176,fr223,fr241,fr528,fr530,fr772],[2,16,27,6,11,4,4,4,2,28,0,16,8,5,17,12]⟩,⟨[fr82,fr0,fr1,fr84,fr666,fr14,fr380,fr207,fr1053,fr752,fr1054,fr1055,fr1056,fr1057,fr383,fr1040,fr1058,fr1059],[84,90,77,14,6,24,9,12,12,9,0,34,6,2,12,24,20,84]⟩,⟨[fr45,fr46,fr0,fr1,fr12,fr152,fr173,fr49,fr282,fr51,fr492,fr101,fr234,fr223,fr504,fr267,fr388],[6,48,55,43,5,17,12,12,18,6,2,12,18,48,12,9,24]⟩]
private theorem frk34:FQ.allOk 16 frc34=true:=by decide +kernel
@[reducible] private noncomputable def frc35:List FQ.C:=[⟨[fr29,fr0,fr2,fr3,fr49,fr31,fr500,fr454,fr7,fr623,fr226,fr167,fr396,fr361,fr235,fr444,fr170,fr369,fr409],[3,16,10,4,2,16,12,5,3,1,8,24,6,6,1,7,16,10,6]⟩,⟨[fr29,fr83,fr3,fr31,fr277,fr32,fr143,fr33,fr138,fr167,fr281,fr396,fr235,fr170,fr162,fr58,fr685,fr994],[2,44,1,4,9,2,12,4,9,16,3,4,24,27,48,12,32,20]⟩,⟨[fr29,fr0,fr2,fr31,fr500,fr32,fr454,fr7,fr140,fr167,fr396,fr68,fr170,fr369,fr409,fr56,fr498],[3,4,4,6,4,1,2,2,2,16,2,2,4,4,2,4,4]⟩,⟨[fr29,fr83,fr3,fr93,fr31,fr277,fr32,fr143,fr138,fr167,fr281,fr286,fr272,fr444,fr170,fr162,fr344,fr685],[2,52,1,4,4,10,2,16,10,16,3,20,4,8,30,64,40,40]⟩,⟨[fr29,fr83,fr3,fr109,fr31,fr32,fr454,fr143,fr140,fr167,fr396,fr452,fr219,fr369,fr162,fr542,fr409,fr819],[38,110,16,129,64,8,18,21,24,208,43,42,144,36,132,52,43,104]⟩,⟨[fr29,fr83,fr31,fr32,fr454,fr143,fr144,fr167,fr396,fr452,fr328,fr369,fr162,fr329,fr409,fr387,fr1003,fr819],[2,44,8,4,2,12,6,16,4,17,1,4,48,7,4,32,2,18]⟩,⟨[fr29,fr0,fr4,fr31,fr500,fr32,fr454,fr7,fr167,fr35,fr396,fr551,fr361,fr68,fr170,fr389,fr58,fr409,fr990],[5,6,2,26,38,13,8,8,40,46,10,18,10,24,6,32,8,10,16]⟩,⟨[fr29,fr83,fr31,fr500,fr32,fr198,fr454,fr7,fr167,fr132,fr396,fr551,fr361,fr68,fr170,fr369,fr389,fr409,fr990],[17,36,204,106,34,20,17,4,136,136,34,38,34,68,20,26,16,14,8]⟩,⟨[fr29,fr31,fr500,fr32,fr454,fr7,fr35,fr167,fr397,fr396,fr551,fr361,fr68,fr228,fr389,fr329,fr990],[3,16,22,8,5,4,28,24,6,6,10,6,12,4,16,2,10]⟩,⟨[fr29,fr1,fr39,fr3,fr31,fr277,fr32,fr143,fr33,fr138,fr167,fr281,fr286,fr710,fr166,fr91,fr329,fr685],[2,66,64,1,4,22,2,16,4,22,16,3,72,48,116,52,32,88]⟩,⟨[fr45,fr83,fr99,fr48,fr49,fr320,fr51,fr52,fr53,fr54,fr644,fr190,fr35,fr232,fr2,fr331,fr158,fr530],[2,4,4,16,56,1,12,10,4,1,0,16,16,32,40,13,20,12]⟩,⟨[fr29,fr39,fr3,fr6,fr31,fr32,fr143,fr271,fr167,fr916,fr361,fr715,fr331,fr329,fr409,fr990,fr1013,fr819],[2,56,1,2,4,2,14,34,16,3,4,4,36,42,36,14,14,20]⟩,⟨[fr72,fr83,fr12,fr48,fr62,fr277,fr74,fr75,fr1014,fr91,fr504,fr19,fr373,fr2,fr714,fr331,fr475,fr325,fr992],[2,4,8,16,8,2,4,2,2,16,8,16,4,8,4,10,3,1,1]⟩,⟨[fr60,fr39,fr14,fr6,fr412,fr413,fr404,fr644,fr622,fr91,fr539,fr373,fr68,fr322,fr331,fr409,fr1015,fr750],[9,6,6,45,9,3,35,30,9,72,5,18,22,18,25,15,18,36]⟩,⟨[fr29,fr83,fr0,fr2,fr6,fr31,fr500,fr32,fr198,fr446,fr454,fr7,fr167,fr132,fr361,fr68,fr369,fr990,fr718],[4,4,12,4,17,64,16,12,5,8,8,1,32,40,8,24,14,2,12]⟩,⟨[fr29,fr0,fr39,fr3,fr93,fr31,fr500,fr32,fr454,fr7,fr275,fr144,fr271,fr167,fr165,fr329,fr990,fr718,fr967],[5,6,5,4,1,16,14,5,3,1,3,10,6,40,12,4,6,6,4]⟩,⟨[fr29,fr0,fr3,fr93,fr6,fr31,fr500,fr454,fr7,fr623,fr226,fr167,fr361,fr165,fr369,fr329,fr990,fr718,fr967],[24,8,32,32,8,128,116,40,4,8,64,192,48,108,43,29,37,8,20]⟩,⟨[fr29,fr0,fr2,fr6,fr31,fr500,fr32,fr446,fr454,fr7,fr144,fr167,fr35,fr68,fr165,fr990,fr718,fr967],[1,4,8,4,6,6,3,2,2,2,2,8,10,6,2,4,4,4]⟩,⟨[fr60,fr1,fr39,fr3,fr47,fr6,fr62,fr277,fr64,fr372,fr724,fr77,fr138,fr91,fr540,fr166,fr966,fr964,fr746],[38,27,48,16,24,36,64,21,8,18,24,52,21,208,28,80,20,36,32]⟩,⟨[fr72,fr124,fr12,fr152,fr48,fr62,fr277,fr474,fr488,fr75,fr76,fr245,fr489,fr91,fr373,fr2,fr325,fr992,fr746],[5688,6140,1082,2723,13492,6312,6746,5031,33,624,43,3156,6746,32814,8220,3759,1162,1248,10544]⟩,⟨[fr29,fr0,fr39,fr3,fr93,fr31,fr500,fr32,fr454,fr143,fr275,fr144,fr271,fr167,fr68,fr329,fr990,fr1027],[29,62,102,16,4,100,58,32,21,12,18,58,62,232,12,66,42,62]⟩,⟨[fr29,fr83,fr0,fr39,fr93,fr6,fr31,fr136,fr32,fr446,fr7,fr140,fr33,fr167,fr137,fr696,fr228,fr702,fr1027],[49,58,22,12,40,22,78,272,29,38,2,10,88,352,184,92,58,2,22]⟩,⟨[fr29,fr0,fr39,fr109,fr6,fr31,fr136,fr32,fr7,fr275,fr623,fr33,fr280,fr167,fr264,fr68,fr228,fr702,fr1027],[22,29,11,13,38,44,44,13,5,9,2,44,36,176,9,8,10,5,11]⟩,⟨[fr29,fr0,fr39,fr3,fr93,fr109,fr6,fr31,fr500,fr32,fr198,fr454,fr7,fr212,fr167,fr369,fr990,fr718,fr498],[19,5,18,20,1,7,15,50,38,28,10,9,3,6,104,12,6,5,38]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr131,fr229,fr397,fr281,fr286,fr272,fr235],[6,48,41,28,3,49,12,12,18,6,7,18,41,41,9,12,12,14]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr767,fr223,fr526,fr560,fr35,fr158,fr530],[2,5,7,2,2,4,8,5,4,2,4,5,2,16,8,2,16,4,2]⟩,⟨[fr29,fr30,fr0,fr39,fr3,fr47,fr109,fr31,fr277,fr32,fr143,fr33,fr35,fr138,fr229,fr397,fr286,fr516],[24,192,74,40,48,106,48,48,36,24,10,48,144,36,182,38,96,5]⟩,⟨[fr60,fr61,fr0,fr39,fr410,fr62,fr320,fr64,fr790,fr413,fr65,fr403,fr170,fr229,fr406,fr294,fr269],[8,64,56,8,4,16,7,8,4,4,4,7,49,28,10,20,12]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr410,fr62,fr320,fr65,fr289,fr403,fr879,fr294,fr295,fr229,fr539,fr880,fr881],[10,80,23,53,53,24,20,7,20,20,7,30,4,4,76,8,4,8]⟩,⟨[fr45,fr46,fr0,fr87,fr135,fr12,fr173,fr49,fr320,fr52,fr53,fr200,fr54,fr869,fr767,fr170,fr223,fr366,fr158],[10,80,84,20,44,4,20,36,7,8,12,20,7,38,8,77,80,8,16]⟩,⟨[fr45,fr46,fr0,fr135,fr99,fr173,fr49,fr320,fr51,fr52,fr54,fr223,fr526,fr643,fr908,fr158,fr507],[4,32,10,32,3,8,16,10,8,4,10,21,32,19,4,8,8]⟩,⟨[fr45,fr46,fr0,fr199,fr49,fr320,fr51,fr52,fr53,fr54,fr533,fr828,fr504,fr560,fr643,fr158,fr1043,fr1044,fr574],[7,158,32,53,100,25,50,43,56,25,0,51,7,32,56,86,70,102,42]⟩]
private theorem frk35:FQ.allOk 18 frc35=true:=by decide +kernel
@[reducible] private noncomputable def frc36:List FQ.C:=[⟨[fr29,fr39,fr225,fr93,fr408,fr6,fr31,fr500,fr32,fr454,fr7,fr623,fr144,fr303,fr295,fr167,fr258,fr331,fr329,fr409,fr990],[30,20,38,28,23,39,72,60,36,6,3,16,60,224,0,240,66,62,6,62,12]⟩,⟨[fr29,fr39,fr109,fr6,fr32,fr454,fr143,fr144,fr613,fr622,fr167,fr566,fr265,fr68,fr452,fr331,fr219,fr369,fr1012,fr409,fr819],[31,28,146,241,129,98,7,62,0,208,248,382,37,392,14,352,84,196,86,278,444]⟩,⟨[fr29,fr39,fr3,fr109,fr6,fr31,fr482,fr32,fr198,fr454,fr7,fr212,fr623,fr447,fr167,fr331,fr369,fr409,fr990,fr498],[8,8,8,4,22,22,4,12,4,4,1,2,1,4,48,6,6,2,2,16]⟩,⟨[fr29,fr0,fr39,fr3,fr6,fr31,fr482,fr32,fr143,fr144,fr447,fr271,fr167,fr916,fr396,fr329,fr990,fr1013,fr967],[8,4,12,4,45,16,20,8,3,16,20,19,64,12,16,18,12,12,16]⟩,⟨[fr29,fr1,fr39,fr3,fr6,fr500,fr360,fr7,fr623,fr144,fr276,fr613,fr622,fr167,fr882,fr396,fr166,fr990,fr1013,fr967],[15,39,6,1,20,36,15,1,5,30,59,42,0,120,19,20,38,2,32,6]⟩,⟨[fr29,fr0,fr2,fr39,fr3,fr47,fr93,fr6,fr31,fr482,fr32,fr454,fr7,fr140,fr144,fr447,fr271,fr167,fr990,fr989],[38,69,83,59,16,12,28,82,64,13,8,18,18,24,52,13,26,208,36,56]⟩,⟨[fr29,fr0,fr225,fr93,fr408,fr6,fr31,fr500,fr32,fr665,fr454,fr7,fr275,fr144,fr167,fr258,fr303,fr990,fr967,fr1027],[139,55,54,167,23,32,320,444,132,27,21,21,28,278,1058,195,482,42,166,55]⟩,⟨[fr29,fr0,fr225,fr109,fr6,fr31,fr500,fr32,fr454,fr7,fr212,fr623,fr144,fr167,fr265,fr303,fr329,fr990,fr1027],[18,80,26,12,17,54,36,28,10,6,2,7,36,128,21,168,8,20,38]⟩,⟨[fr29,fr83,fr39,fr3,fr47,fr109,fr31,fr500,fr32,fr454,fr143,fr623,fr144,fr167,fr566,fr882,fr684,fr990,fr1027],[11,44,28,8,16,10,36,30,18,7,4,6,22,88,8,2,11,14,2]⟩,⟨[fr29,fr30,fr1,fr39,fr255,fr93,fr109,fr31,fr277,fr32,fr143,fr138,fr303,fr295,fr229,fr395,fr286,fr272,fr407,fr516],[7,56,13,24,42,8,6,14,21,7,6,21,0,14,50,42,14,14,34,3]⟩,⟨[fr29,fr30,fr0,fr39,fr225,fr109,fr408,fr31,fr277,fr32,fr143,fr212,fr33,fr138,fr303,fr295,fr229,fr258,fr870,fr409,fr516],[352,2048,738,792,192,430,160,608,176,352,78,96,704,176,1856,0,900,608,206,562,39]⟩,⟨[fr29,fr30,fr0,fr39,fr47,fr109,fr31,fr277,fr143,fr256,fr138,fr257,fr303,fr295,fr229,fr265,fr409,fr516,fr284],[24,192,62,88,46,48,48,12,22,48,12,72,48,0,170,24,2,11,48]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr255,fr410,fr62,fr277,fr64,fr372,fr77,fr138,fr402,fr303,fr295,fr229,fr490,fr880,fr475,fr746],[5,40,13,25,25,22,12,18,13,9,4,10,13,4,0,10,38,38,2,8,4]⟩,⟨[fr29,fr30,fr1,fr39,fr225,fr109,fr31,fr277,fr32,fr143,fr33,fr138,fr276,fr871,fr395,fr281,fr882,fr870,fr214,fr516,fr685],[2,86,10,40,1,10,4,4,2,10,4,4,4,0,8,1,4,6,70,5,10]⟩,⟨[fr29,fr30,fr1,fr39,fr3,fr93,fr109,fr31,fr277,fr32,fr143,fr212,fr138,fr276,fr871,fr229,fr395,fr882,fr870,fr516,fr284],[8,48,3,26,2,2,8,14,5,8,4,2,5,14,0,22,4,8,4,2,16]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr109,fr31,fr277,fr32,fr7,fr138,fr402,fr229,fr395,fr870,fr286,fr272,fr553,fr1030],[8,64,24,56,28,54,4,16,24,8,14,24,6,36,48,42,16,16,7,24]⟩,⟨[fr29,fr30,fr0,fr2,fr225,fr255,fr109,fr31,fr32,fr454,fr7,fr229,fr397,fr566,fr870,fr361,fr1031,fr369,fr553,fr819],[4,32,126,184,40,72,2,56,28,24,46,36,126,72,90,8,24,48,23,88]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr93,fr31,fr277,fr32,fr198,fr7,fr33,fr138,fr229,fr395,fr1033,fr553],[2,16,20,16,8,4,4,64,4,2,2,2,4,4,18,12,12,1]⟩,⟨[fr29,fr30,fr0,fr2,fr3,fr93,fr277,fr32,fr7,fr212,fr138,fr276,fr871,fr229,fr870,fr564,fr68,fr1042,fr409,fr553,fr284],[44,28,30,36,12,61,22,44,24,12,22,76,0,139,33,76,80,228,8,12,88]⟩,⟨[fr29,fr30,fr0,fr1,fr2,fr3,fr4,fr93,fr277,fr32,fr7,fr212,fr33,fr138,fr276,fr871,fr229,fr395,fr614,fr1060,fr553],[24,160,228,202,76,52,16,28,26,24,24,4,48,26,44,0,148,56,191,47,12]⟩]
private theorem frk36:FQ.allOk 19 frc36=true:=by decide +kernel
@[reducible] private noncomputable def frc37:List FQ.C:=[⟨[fr45,fr83,fr87,fr173,fr49,fr240,fr282,fr51,fr101,fr102,fr506,fr35,fr323,fr531,fr510,fr2,fr178,fr878],[27,53,9,63,54,154,20,27,54,20,3,216,162,21,62,6,71,18]⟩,⟨[fr60,fr0,fr39,fr90,fr410,fr6,fr62,fr545,fr413,fr724,fr65,fr725,fr355,fr622,fr91,fr729,fr68,fr166,fr989],[24,9,26,9,13,27,24,36,1,12,36,18,0,18,144,18,32,44,9]⟩,⟨[fr60,fr0,fr39,fr3,fr47,fr410,fr6,fr62,fr545,fr413,fr724,fr65,fr725,fr91,fr727,fr166,fr881],[24,10,26,6,6,22,15,24,48,1,12,36,20,144,5,30,12]⟩,⟨[fr72,fr83,fr0,fr12,fr48,fr62,fr371,fr74,fr474,fr75,fr91,fr19,fr373,fr2,fr475,fr325,fr992,fr1028],[2,8,8,8,8,12,8,6,4,4,16,20,4,12,5,3,3,8]⟩,⟨[fr45,fr46,fr0,fr1,fr87,fr152,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr223,fr232,fr521,fr158],[1,8,8,6,4,2,2,16,2,3,2,2,2,8,10,6,4]⟩,⟨[fr45,fr0,fr87,fr12,fr173,fr273,fr49,fr282,fr51,fr150,fr492,fr101,fr102,fr223,fr323,fr35,fr388,fr773],[6,13,30,2,12,9,12,13,6,5,11,12,13,48,36,48,4,58]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr320,fr52,fr53,fr54,fr201,fr223,fr560,fr35,fr158,fr530],[2,3,7,2,4,4,8,3,2,4,3,4,16,2,16,4,4]⟩,⟨[fr45,fr83,fr0,fr49,fr282,fr104,fr101,fr102,fr866,fr506,fr867,fr223,fr323,fr399,fr35,fr270,fr2],[3,5,5,6,5,6,4,5,3,0,2,24,12,7,24,2,4]⟩,⟨[fr45,fr83,fr0,fr87,fr12,fr173,fr49,fr282,fr101,fr102,fr866,fr506,fr867,fr223,fr323,fr531,fr35,fr270,fr2],[9,26,29,3,3,18,18,15,12,15,9,1,0,72,36,7,72,6,2]⟩,⟨[fr45,fr46,fr0,fr87,fr152,fr173,fr273,fr49,fr282,fr51,fr150,fr492,fr101,fr102,fr323,fr643,fr388,fr773],[6,48,13,168,46,60,9,12,13,6,5,13,12,13,36,48,4,246]⟩,⟨[fr45,fr46,fr0,fr12,fr173,fr49,fr282,fr51,fr101,fr102,fr170,fr223,fr323,fr267,fr531,fr175,fr270],[5,40,42,2,10,10,11,5,6,11,23,40,22,2,4,10,4]⟩,⟨[fr45,fr46,fr0,fr87,fr12,fr173,fr49,fr320,fr51,fr52,fr53,fr54,fr201,fr170,fr223,fr560,fr366,fr158],[6,48,52,5,4,12,20,12,2,4,4,12,8,40,48,7,8,8]⟩,⟨[fr45,fr46,fr0,fr12,fr173,fr49,fr51,fr52,fr53,fr866,fr765,fr175,fr176,fr223,fr364,fr158,fr530,fr740],[1,8,21,13,2,12,5,5,2,1,5,4,2,8,14,10,21,16]⟩,⟨[fr45,fr83,fr99,fr49,fr282,fr104,fr101,fr200,fr102,fr866,fr223,fr399,fr1029,fr270,fr2,fr35],[3,2,2,6,2,4,4,6,2,9,24,5,2,2,2,24]⟩,⟨[fr45,fr83,fr0,fr87,fr173,fr49,fr282,fr101,fr200,fr102,fr866,fr506,fr867,fr223,fr531,fr1029,fr270,fr35],[3,5,5,1,6,6,2,4,6,2,9,1,0,24,2,1,2,24]⟩,⟨[fr60,fr61,fr0,fr2,fr39,fr225,fr90,fr410,fr62,fr64,fr411,fr65,fr725,fr726,fr229,fr310,fr876,fr718,fr877],[2,16,7,8,8,2,1,3,4,2,3,4,6,0,16,12,6,13,16]⟩,⟨[fr45,fr46,fr0,fr99,fr173,fr273,fr49,fr282,fr51,fr101,fr102,fr223,fr323,fr399,fr643,fr2,fr878],[12,96,26,43,8,8,24,26,12,24,26,69,72,20,27,8,8]⟩,⟨[fr45,fr46,fr0,fr87,fr99,fr173,fr49,fr282,fr51,fr101,fr102,fr506,fr867,fr223,fr323,fr531,fr643,fr2,fr878],[36,288,134,12,71,84,72,78,36,72,78,4,0,205,216,28,83,8,24]⟩,⟨[fr45,fr46,fr1,fr87,fr99,fr282,fr51,fr102,fr223,fr323,fr267,fr388,fr554,fr270,fr1034,fr523],[2,4,2,3,4,6,2,6,16,8,1,4,4,4,12,8]⟩]
private theorem frk37:FQ.allOk 17 frc37=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 39850500 in
theorem companionFrame53_0 {k l s a d o Z i b t R H T v g e m C J W:ℤ}
  (I:0 ≤ i)
  (p0:0≤b)
  (A:0 ≤ i-b)
  (p:0 ≤ -i+e)
  (Q:0≤1-e)
  (a0:0≤H)
  (D:0≤1-i-H)
  (d1:0 ≤ -2*d+o)
  (q:0≤1+2*d-o)
  (b6:0≤g)
  (S:0≤a)
  (d4:0 ≤ -a-2*d+3*o+i)
  (d5:0≤Z)
  (M:0≤1-Z)
  (w:0≤a-Z)
  (b7:0 ≤ m)
  (e1:0≤2*o+4*g-m)
  (y:0≤k+2*i-m)
  (j8:0 ≤ s)
  (f:0≤t)
  (z:0≤k+3*i+T)
  (b9:0≤1+4*R-e+C)
  (x:0≤1+4*T+C)
  (h:0 ≤ -l+2*s-o)
  (a7:0≤2*a+2*i+4*R+m)
  (k7:0≤k+2*i)
  (f1:0≤1+2*d+i)
  (p1:0≤a+i+2*R+m)
  (c8:0 ≤ -d+o-Z+i)
  (e4:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (F:0≤l+2*a-o-2*t+2*J)
  (c0:0 ≤ -l-2*a+o+2*t-2*J)
  (N:0 ≤ -k+2*a-4*H+2*W)
  (L:0≤k-2*a+4*H-2*W)
  (d8:0≤9*k-l-10*s+2*a+4*d-o-3*Z+31*i+3*H)
  (e0:0≤17*k-22*s+5*a+6*d-5*Z+58*i-8*b+t+2*R+5*H)
  (c9:0≤9*k-12*s+2*a+4*d-2*Z+30*i+2*H)
  (c5:0≤10*k-2*l-7*s+3*a+5*d-3*o-2*Z+33*i-4*b+2*t+R+2*H+v)
  (r:0≤4-R-T+v)
  (b2:0 ≤ -s∨0≤l-2*s+o)
  (c:0≤a+3*i-C∨0≤4*i-e+4*m-C∨0≤2*a+2*d-3*o+2*i+2*m-C)
  (i1:0≤a+3*i+2*m-C∨0≤4*i-e+4*m-C)
  (a6:0 ≤ -l+2*i∨0 ≤ -l-o+2*i-2*g+2*m)
  (a1:0≤2*a+2*i+4*R-m∨0≤a-o+i+2*R-2*g+m)
  (V:0≤2*o+4*g-3*m∨0≤a-o+i+2*R-2*g+m∧0 ≤ -a+o-i-2*R+2*g-m)
  (K:0 ≤ -e∨0 ≤ -g∧0≤2*d-o∨0 ≤ -1+g∧0 ≤ -1-2*d+o)
  (g0:0 ≤ -b∨0 ≤ -1+a∨0 ≤ -1+k+2*i-m)
  (j:0 ≤ -b∨0 ≤ -m∨0 ≤ -1+k+2*i-m)
  (b0:0 ≤ -b∨0 ≤ -a∨0 ≤ -2+a∨0≤1+k∨0≤R)
  (a8:0≤a-i+e-m∨0 ≤ -2-a+i-e+m)
  (n:0 ≤ -s∨0 ≤ -s-t-R∨0 ≤ -s-T-g)
  (G:0 ≤ -s∨0 ≤ -4*s-4*t+C∨0 ≤ -4*s+2*d-o-4*T)
  (B:0≤2*a+2*d-2*o+2*R+2*g∨0≤2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
  (e2:0 ≤ -g∨0≤a+2*d-i+4*g+e-m)
  (c4:0 ≤ -b∨0≤a-m∨0≤k+Z-m)
  (a5:0≤a-i+e-m∨0≤k-Z+i+e-m)
  (O:0 ≤ -R-T+v∨0 ≤ -4-R+T∨0 ≤ -4+R-T)
  (f3:0 ≤ -R+T∨0 ≤ -4+R-T)
  (b4:0≤t-g∨0 ≤ -4-t+g)
  (d2:0 ≤ -4+2*R-W∨0 ≤ -2*R+W)
  (u:0 ≤ -8+2*T-v∨0 ≤ -2*T+v)
  (a4:0 ≤ -2-W∨0≤W)
  (g1:0 ≤ -4-k-2*Z∨0≤k+2*Z)
  (h3:0 ≤ -g∨0 ≤ -1+g)
  (g2:0 ≤ -1-J∨0≤J)
  (b5:0 ≤ -1-d∨0≤d)
  (f4:0 ≤ -o∨0 ≤ -1+o)
  (d6:0 ≤ -4-2*R-W∨0≤2*R+W)
  (g9:0 ≤ -2+2*d-W∨0 ≤ -2*d+W)
  (l9:0 ≤ -2+2*J-W∨0 ≤ -2*J+W)
  (g5:0 ≤ -2*R+W∨0 ≤ -4+2*R-W)
  (m0:0≤1-s∨0 ≤ -2+s)
  (d7:0 ≤ -a+Z∨0 ≤ -2+a-Z)
  (d0:0 ≤ -2-k∨0≤k)
  (a9:0 ≤ -i∨0 ≤ -1+i)
  (d3:0 ≤ -b∨0 ≤ -1+b)
  (c3:0 ≤ -e∨0 ≤ -1+e)
  (e3:0 ≤ -k-2*Z∨0 ≤ -4+k+2*Z)
  (b3:0 ≤ -Z∨0 ≤ -1+Z)
  (i6:0≤k-2*d∨0 ≤ -2-k+2*d)
  (k8:0 ≤ -k-2*a∨0 ≤ -4+k+2*a)
  (f6:0≤k-2*Z∨0 ≤ -4-k+2*Z)
  (i3:0 ≤ -4-2*k+4*d-4*Z∨0≤2*k-4*d+4*Z)
  (i4:0 ≤ -2*k-2*R+3*W∨0 ≤ -4+2*k+2*R-3*W)
  (d9:0 ≤ -d∨0 ≤ -1+d)
  (e7:0 ≤ -8+8*d∨0 ≤ -8*d)
  (m1:0 ≤ -1+d-2*J∨0 ≤ -d+2*J)
  (m2:0 ≤ -1-3*d+o∨0≤3*d-o)
  (m3:0≤1-T∨0 ≤ -2+T)
  (k9:0≤8*J-4*W∨0 ≤ -8-8*J+4*W)
  (j9:0 ≤ -1-l-T∨0≤l+T)
  (p2:0 ≤ -T∨0 ≤ -1+T)
  (m4:0 ≤ -k-2*T∨0 ≤ -2+k+2*T)
  (E:0 ≤ -4-2*R+J∨0≤2*R-J)
  (k0:0 ≤ -2-k-2*b∨0≤k+2*b)
  (k1:0 ≤ -1+s-2*T∨0 ≤ -s+2*T)
  (g3:0 ≤ -4-2*R-4*e+J∨0≤2*R+4*e-J)
  (m5:0 ≤ -4*s-2*R+J∨0 ≤ -4+4*s+2*R-J)
  (m6:0 ≤ -4-4*s+J-W∨0≤4*s-J+W)
  (m7:0 ≤ -4+2*k+4*d-3*J+W∨0 ≤ -2*k-4*d+3*J-W)
  (m8:0 ≤ -12-12*s+4*d-8*R-2*J∨0≤8+12*s-4*d+8*R+2*J)
  (b1:0 ≤ -s∨0 ≤ -1+s)
  (l0:0≤k-4*s+2*Z∨0 ≤ -4-k+4*s-2*Z)
  (j2:0 ≤ -2-2*s+2*J-W∨0≤2*s-2*J+W)
  (h7:0 ≤ -s-o∨0 ≤ -1+s+o)
  (k2:0 ≤ -s+2*d-o∨0 ≤ -1+s-2*d+o)
  (m9:0 ≤ -s+o-J∨0 ≤ -1+s-o+J)
  (h4:0 ≤ -4+t-g∨0 ≤ -t+g)
  (n0:0 ≤ -1-l-s∨0≤l+s)
  (a2:0 ≤ -H∨0 ≤ -1+H)
  (f7:0 ≤ -m∨0 ≤ -1+m)
  (l1:0 ≤ -2+d-Z∨0≤1-d+Z)
  (i7:0 ≤ -4+2*k-4*d-8*R+2*J∨0 ≤ -2*k+4*d+8*R-2*J)
  (b8:0≤2*R-W∨0 ≤ -4-2*R+W)
  (f5:0 ≤ -s+g∨0 ≤ -1+s-g)
  (j1:0 ≤ -b+g∨0 ≤ -1+b-g)
  (n1:0 ≤ -k∨0 ≤ -2+k)
  (n2:0 ≤ -l-2*d+o∨0 ≤ -2+l+2*d-o)
  (g6:0≤4*R-2*W∨0 ≤ -8-4*R+2*W)
  (k3:0≤2-k∨0 ≤ -4+k)
  (j3:0 ≤ -J∨0 ≤ -1+J)
  (n3:0 ≤ -4*s+R-T∨0 ≤ -4+4*s-R+T)
  (c6:0≤2*T-v∨0 ≤ -8-2*T+v)
  (n4:0 ≤ -1-m-J∨0 ≤ m+J)
  (e8:0 ≤ -8-2*T+v∨0≤2*T-v)
  (l2:0 ≤ -8*d-2*T-7*v∨0 ≤ -8+8*d+2*T+7*v)
  (e5:0 ≤ -8+4*R+2*W∨0 ≤ -4*R-2*W)
  (n5:0≤4-4*d∨0 ≤ -8+4*d)
  (h8:0 ≤ -4*R+6*W∨0 ≤ -8+4*R-6*W)
  (l3:0 ≤ -8+8*l+8*d∨0 ≤ -8*l-8*d)
  (e6:0 ≤ -t∨0 ≤ -1+t)
  (f9:0 ≤ -4-5*t+g∨0≤5*t-g)
  (e9:0 ≤ -3*t-g∨0 ≤ -4+3*t+g)
  (h0:0 ≤ -4+J-W∨0 ≤ -J+W)
  (j4:0 ≤ -3*J-W∨0 ≤ -4+3*J+W)
  (i8:0 ≤ -2-l-o-2*T∨0≤l+o+2*T)
  (k4:0 ≤ -4-2*k-2*R+J∨0≤2*k+2*R-J)
  (f8:0 ≤ -R∨0 ≤ -1+R)
  (c1:0 ≤ -1-R∨0≤R)
  (P:0≤2+a-i+e-m∨0 ≤ -4-a+i-e+m)
  (l4:0≤4*d-2*o-W∨0 ≤ -2-4*d+2*o+W)
  (j5:0 ≤ -3*d+o∨0 ≤ -1+3*d-o)
  (n6:0 ≤ -5*d+2*o∨0 ≤ -1+5*d-2*o)
  (h9:0≤4*d-4*o-4*R+2*J∨0 ≤ -4-4*d+4*o+4*R-2*J)
  (l5:0 ≤ -8+J+W∨0≤4-J-W)
  (h5:0 ≤ -4-4*d-4*R+2*J∨0≤4*d+4*R-2*J)
  (i2:0≤2*R+v+2*W∨0 ≤ -8-2*R-v-2*W)
  (g4:0 ≤ -a∨0 ≤ -1+a)
  (j6:0 ≤ -W∨0 ≤ -2+W)
  (i5:0 ≤ -4*R∨0 ≤ -4+4*R)
  (k5:0 ≤ -1-o∨0≤o)
  (n7:0 ≤ -2+2*o-W∨0 ≤ -2*o+W)
  (c7:0 ≤ -4+J+W∨0 ≤ -J-W)
  (n8:0 ≤ -8+4*s-4*d-8*R+2*J∨0≤4-4*s+4*d+8*R-2*J)
  (n9:0 ≤ -k+2*d∨0 ≤ -2+k-2*d)
  (o0:0 ≤ -1-d-i∨0≤d+i)
  (h1:0≤J+W∨0 ≤ -4-J-W)
  (i9:0≤1-R∨0 ≤ -2+R)
  (a3:0 ≤ -8+4*W∨0 ≤ -4*W)
  (g8:0 ≤ -2*k+2*W∨0 ≤ -4+2*k-2*W)
  (g7:0 ≤ -8*s+4*W∨0 ≤ -8+8*s-4*W)
  (j7:0 ≤ -1-H+g∨0≤H-g)
  (f0:0≤10+a-i+e-m∨0 ≤ -12-a+i-e+m)
  (o1:0 ≤ -t-e∨0 ≤ -1+t+e)
  (c2:0≤4+a-i+e-m∨0 ≤ -6-a+i-e+m)
  (k6:0 ≤ -2-2*s+2*d∨0≤2*s-2*d)
  (h2:0 ≤ -8-8*s-6*T-v∨0≤8*s+6*T+v)
  (o2:0 ≤ -1-Z+g∨0≤Z-g)
  (o3:0 ≤ -1-Z+i∨0≤Z-i)
  (o4:0≤4-4*s+4*d-2*J∨0 ≤ -8+4*s-4*d+2*J)
  (o5:0 ≤ -8-8*g+4*W∨0≤8*g-4*W)
  (o6:0 ≤ -8-8*o+4*W∨0≤8*o-4*W)
  (l6:0 ≤ -1-R-g∨0≤R+g)
  (o7:0 ≤ -1-R-e∨0≤R+e)
  (l7:0 ≤ -1+Z-e∨0 ≤ -Z+e)
  (h6:0≤12+a-i+e-m∨0 ≤ -14-a+i-e+m)
  (f2:0 ≤ -2*R+J∨0 ≤ -4+2*R-J)
  (l8:0≤4*d-2*W∨0 ≤ -4-4*d+2*W)
  (U:0≤4-R+T∨0 ≤ -12+R-T∨0 ≤ -R-T+v)
  (i0:0≤14+a-i+e-m∨0 ≤ -16-a+i-e+m)
  (j0:0 ≤ -d+g∨0 ≤ -1+d-g)
  (o8:0 ≤ -d+Z∨0 ≤ -1+d-Z)
  (o9:0≤2*R+J∨0 ≤ -4-2*R-J) :
    0≤8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v:=by
 by_contra! hneg
 have hc:8*k-l-4*s+4*a+4*d-3*o-2*Z+26*i-8*b+2*t+2*R+2*v ≤ -1:=by clear * - hneg; omega
 rcases a4 with a4|a4
 ·rcases b5 with b5|b5
  ·exact FQ.f9 frk0 0 ⟨p,Q,a0,q,d4,b7,y,N,a4,b5,trivial⟩
  ·rcases u with u|u
   ·rcases G with G|G|G
    {rcases g2 with g2|g2;{rcases e3 with e3|e3;{rcases d0 with d0|d0;{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f15 frk1 0 ⟨hc,q,b7,y,f,h,a7,F,r,b0,G,u,g2,b5,d0,e3,trivial⟩};{exact FQ.f7 frk2 0 ⟨p,Q,a0,b7,y,N,b0,a4,trivial⟩};{rcases c with c|c|c;{rcases d2 with d2|d2;{exact FQ.f17 frk3 0 ⟨hc,A,p,Q,a0,q,b7,y,f,h,N,r,b0,G,d2,u,e3,trivial⟩};{exact FQ.f9 frk0 1 ⟨p,D,b7,y,b9,L,c,b0,d2,d0,trivial⟩}};{exact FQ.f17 frk3 1 ⟨hc,A,p,Q,b7,y,f,b9,h,F,r,c,b0,G,u,g2,b5,e3,trivial⟩};{exact FQ.f17 frk3 2 ⟨hc,A,p,a0,D,d4,b7,y,f,b9,h,r,c,b0,G,u,b5,e3,trivial⟩}};{exact FQ.f1 frk4 0 ⟨b0,d0,trivial⟩};{exact FQ.f17 frk3 3 ⟨hc,A,a0,w,b7,y,f,h,F,N,r,b0,G,u,a4,g2,b5,e3,trivial⟩}};{exact FQ.f15 frk1 1 ⟨hc,A,q,b7,y,f,h,a7,F,r,G,u,g2,b5,d0,e3,trivial⟩}};{exact FQ.f15 frk1 2 ⟨hc,I,A,q,M,y,f,h,a7,c8,F,r,G,u,g2,e3,trivial⟩}};{rcases f6 with f6|f6;{exact FQ.f16 frk5 0 ⟨hc,A,a0,q,b7,y,f,h,a7,N,r,G,u,a4,f6,trivial⟩};{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f16 frk5 1 ⟨hc,a0,q,M,b7,y,f,h,a7,N,r,b0,G,u,a4,f6,trivial⟩};{exact FQ.f7 frk2 1 ⟨p,Q,a0,b7,y,N,b0,a4,trivial⟩};{rcases c with c|c|c;{rcases d2 with d2|d2;{exact FQ.f17 frk3 4 ⟨hc,A,p,Q,a0,q,M,b7,y,f,h,N,r,b0,G,d2,u,trivial⟩};{exact FQ.f10 frk6 0 ⟨p,D,M,b7,y,b9,L,c,b0,d2,f6,trivial⟩}};{exact FQ.f16 frk5 2 ⟨hc,A,p,Q,q,M,b7,y,f,b9,h,r,c,b0,G,u,trivial⟩};{exact FQ.f17 frk3 5 ⟨hc,A,p,M,b7,y,b9,c8,c0,r,c,b0,G,u,g2,b5,trivial⟩}};{exact FQ.f2 frk7 0 ⟨M,b0,f6,trivial⟩};{exact FQ.f16 frk5 3 ⟨hc,A,a0,q,w,b7,y,f,h,N,r,b0,G,u,a4,trivial⟩}}}}
    ·rcases d2 with d2|d2
     {rcases c with c|c|c;{rcases n with n|n|n;{exact FQ.f17 frk3 6 ⟨hc,A,p,Q,a0,q,M,w,b7,y,f,h,N,r,n,d2,u,trivial⟩};{rcases m3 with m3|m3;{rcases m4 with m4|m4;{rcases k1 with k1|k1;{rcases b2 with b2|b2;{exact FQ.f17 frk3 7 ⟨hc,A,p,Q,a0,q,M,b7,y,f,h,N,r,b2,d2,u,k1,trivial⟩};{rcases m8 with m8|m8;{exact FQ.f17 frk3 8 ⟨hc,A,p,Q,q,M,b7,y,f,b9,h,F,r,c,u,k1,m8,trivial⟩};{exact FQ.f13 frk8 0 ⟨p,Q,q,f,c0,r,b2,c,n,G,u,k1,m8,trivial⟩}}};{exact FQ.f16 frk5 4 ⟨hc,A,a0,D,q,M,b7,y,f,h,N,r,d2,u,m4,k1,trivial⟩}};{exact FQ.f17 frk3 9 ⟨hc,A,a0,q,M,b7,y,f,h,N,r,c,G,d2,u,m3,m4,trivial⟩}};{exact FQ.f18 frk9 0 ⟨hc,A,p,Q,a0,q,M,b7,y,f,h,N,r,c,n,G,d2,m3,trivial⟩}};{exact FQ.f18 frk9 1 ⟨hc,A,p,Q,a0,q,b6,M,b7,y,f,z,h,N,r,n,d2,u,trivial⟩}};{exact FQ.f18 frk9 2 ⟨hc,A,p,Q,a0,q,M,w,b7,y,f,h,N,r,c,G,d2,u,trivial⟩};{exact FQ.f18 frk9 3 ⟨hc,A,p,Q,a0,q,M,b7,y,f,b9,N,c5,r,c,G,d2,u,trivial⟩}}
     ·rcases b1 with b1|b1
      {rcases g2 with g2|g2;{rcases E with E|E;{rcases c with c|c|c;{exact FQ.f19 frk10 0 ⟨hc,A,p,D,q,M,b7,y,f,b9,h,L,r,c,d2,u,g2,E,b1,trivial⟩};{exact FQ.f17 frk3 10 ⟨hc,A,p,Q,q,M,y,f,b9,h,a7,r,c,u,g2,E,b1,trivial⟩};{exact FQ.f17 frk3 11 ⟨hc,A,p,Q,d4,y,b9,c8,c0,r,c,u,g2,b5,E,b1,trivial⟩}};{exact FQ.f16 frk5 5 ⟨hc,A,b7,y,f,h,c8,F,r,d2,u,a4,b5,E,b1,trivial⟩}};{rcases f6 with f6|f6;{exact FQ.f16 frk5 6 ⟨hc,A,a0,q,b7,y,f,h,a7,N,r,u,a4,f6,b1,trivial⟩};{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f16 frk5 7 ⟨hc,a0,q,M,b7,y,f,h,p1,N,r,b0,u,a4,f6,b1,trivial⟩};{exact FQ.f6 frk11 0 ⟨p,Q,w,b7,y,b0,f6,trivial⟩};{rcases c with c|c|c;{exact FQ.f10 frk6 1 ⟨p,D,M,b7,y,b9,L,c,b0,d2,f6,trivial⟩};{exact FQ.f18 frk9 4 ⟨hc,A,p,D,q,M,y,f,b9,h,L,r,c,b0,d2,u,a4,b1,trivial⟩};{exact FQ.f17 frk3 12 ⟨hc,A,p,M,b7,y,b9,c8,c0,r,c,b0,u,g2,b5,b1,trivial⟩}};{exact FQ.f2 frk7 1 ⟨M,b0,f6,trivial⟩};{exact FQ.f2 frk7 2 ⟨b0,d2,a4,trivial⟩}}}}
      ·rcases b2 with b2|b2
       ·exact FQ.f1 frk4 1 ⟨b2,b1,trivial⟩
       ·rcases a6 with a6|a6
        ·rcases d3 with d3|d3
         {rcases E with E|E;{rcases n with n|n|n;{exact FQ.f1 frk4 2 ⟨n,b1,trivial⟩};{rcases c with c|c|c;{rcases b3 with b3|b3;{exact FQ.f18 frk9 5 ⟨hc,p,a0,q,b7,y,f,b9,h,N,r,c,G,u,a4,d3,b3,b1,trivial⟩};{rcases e3 with e3|e3;{rcases K with K|K|K;{exact FQ.f4 frk12 0 ⟨p,k7,K,e3,b3,trivial⟩};{exact FQ.f17 frk3 13 ⟨hc,p,w,b7,y,f,b9,h,r,c,K.1,K.2,G,u,d3,e3,b3,trivial⟩};{rcases i7 with i7|i7;{exact FQ.f16 frk5 8 ⟨hc,p,Q,q,b9,c0,r,b2,c,n,u,d3,e3,b3,b1,i7,trivial⟩};{exact FQ.f15 frk1 3 ⟨D,b7,y,f,h,F,L,K.1,K.2,n,d2,e3,b3,b1,i7,trivial⟩}}};{exact FQ.f17 frk3 14 ⟨hc,I,p,a0,q,M,f,b9,h,N,r,c,G,u,a4,d3,e3,trivial⟩}}};{exact FQ.f18 frk9 6 ⟨hc,I,p,a0,q,M,y,f,b9,h,a7,N,r,c,G,u,a4,d3,trivial⟩};{exact FQ.f17 frk3 15 ⟨hc,p,d1,d4,y,b9,a7,c8,c0,r,b2,c,a6,G,u,d3,E,b1,trivial⟩}};{exact FQ.f15 frk1 4 ⟨hc,q,b6,M,y,f,z,h,a7,r,n,u,d3,b1,trivial⟩}};{exact FQ.f15 frk1 5 ⟨hc,I,D,q,d4,M,f,h,F,c5,r,a6,u,d3,E,b1,trivial⟩}}
         {rcases f4 with f4|f4;{exact FQ.f17 frk3 16 ⟨hc,p,Q,a0,d4,d5,y,h,a7,N,e0,r,u,a4,b5,f4,d3,b1,trivial⟩};{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f1 frk4 3 ⟨b0,d3,trivial⟩};{exact FQ.f7 frk2 2 ⟨p,Q,a0,b7,y,N,b0,a4,trivial⟩};{rcases k8 with k8|k8;{exact FQ.f5 frk13 0 ⟨p,Q,b7,y,b0,k8,trivial⟩};{rcases c with c|c|c;{exact FQ.f17 frk3 17 ⟨hc,A,p,D,q,M,f,b9,h,L,r,c,G,d2,u,d3,k8,trivial⟩};{rcases j with j|j|j;{exact FQ.f1 frk4 4 ⟨j,d3,trivial⟩};{exact FQ.f6 frk11 1 ⟨p,Q,f,c,j,G,b1,trivial⟩};{exact FQ.f16 frk5 9 ⟨hc,A,p,Q,q,M,f,h,a7,r,c,j,G,u,k8,trivial⟩}};{rcases j with j|j|j;{exact FQ.f1 frk4 5 ⟨j,d3,trivial⟩};{exact FQ.f18 frk9 7 ⟨hc,A,p,D,d1,d4,M,f,b9,L,r,c,a6,j,G,d2,u,f4,d3,trivial⟩};{exact FQ.f18 frk9 8 ⟨hc,A,p,D,d1,d4,M,f,b9,h,L,r,c,a6,j,G,d2,u,f4,trivial⟩}}}};{rcases f6 with f6|f6;{rcases n with n|n|n;{exact FQ.f1 frk4 6 ⟨n,b1,trivial⟩};{rcases a1 with a1|a1;{rcases c with c|c|c;{exact FQ.f17 frk3 18 ⟨hc,A,p,a0,q,d5,f,b9,h,N,r,c,G,u,a4,d3,f6,trivial⟩};{exact FQ.f16 frk5 10 ⟨hc,A,p,q,d5,y,f,h,r,c,a1,n,G,u,d3,f6,trivial⟩};{exact FQ.f16 frk5 11 ⟨hc,A,p,d5,y,f,b9,r,b2,c,a6,a1,G,u,b5,d3,f6,trivial⟩}};{exact FQ.f15 frk1 6 ⟨hc,A,b6,d5,y,f,r,b2,a6,a1,n,u,b5,d3,f6,trivial⟩}};{exact FQ.f16 frk5 12 ⟨hc,A,p,Q,q,b6,d5,y,f,z,h,a7,r,n,u,f6,trivial⟩}};{exact FQ.f2 frk7 3 ⟨M,b0,f6,trivial⟩}};{exact FQ.f2 frk7 4 ⟨b0,d2,a4,trivial⟩}}}
        {rcases g1 with g1|g1;{exact FQ.f5 frk13 1 ⟨p,Q,d5,b7,y,g1,trivial⟩};{rcases B with B|B;{rcases j with j|j|j;{exact FQ.f17 frk3 19 ⟨hc,q,b6,M,y,f,a7,N,c5,r,b2,a6,j,B,u,a4,b5,b1,trivial⟩};{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f15 frk1 7 ⟨hc,b6,M,y,f,a7,r,b2,a6,j,b0,B,u,b5,b1,trivial⟩};{exact FQ.f5 frk13 2 ⟨a0,w,N,b0,a4,g1,trivial⟩};{rcases c with c|c|c;{exact FQ.f19 frk10 1 ⟨hc,A,p,D,b6,M,f,b9,L,r,b2,c,a6,j,b0,B,d2,u,b5,b1,trivial⟩};{exact FQ.f19 frk10 2 ⟨hc,A,p,D,b6,M,f,b9,L,r,b2,c,a6,j,b0,B,d2,u,b5,b1,trivial⟩};{exact FQ.f19 frk10 3 ⟨hc,A,p,D,b6,d4,M,f,b9,L,r,b2,c,a6,j,b0,d2,u,b5,b1,trivial⟩}};{exact FQ.f15 frk1 8 ⟨hc,A,b6,M,f,a7,r,b2,a6,j,b0,B,u,b5,b1,trivial⟩};{exact FQ.f2 frk7 5 ⟨b0,d2,a4,trivial⟩}};{exact FQ.f16 frk5 13 ⟨hc,A,p,Q,b6,M,f,a7,r,b2,a6,j,B,u,b5,b1,trivial⟩}};{rcases j with j|j|j;{exact FQ.f18 frk9 9 ⟨hc,p,a0,M,y,f,a7,k7,N,r,b2,a6,j,B,u,a4,b1,trivial⟩};{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f18 frk9 10 ⟨hc,p,a0,M,b7,y,f,a7,N,r,b2,a6,b0,B,u,a4,b1,trivial⟩};{exact FQ.f5 frk13 3 ⟨a0,w,N,b0,a4,g1,trivial⟩};{rcases c with c|c|c;{exact FQ.f19 frk10 4 ⟨hc,A,p,D,b6,M,f,b9,L,r,b2,c,a6,j,b0,B,d2,u,b1,trivial⟩};{exact FQ.f18 frk9 11 ⟨hc,A,p,D,q,M,f,b9,h,L,r,c,j,b0,G,d2,u,b1,trivial⟩};{exact FQ.f19 frk10 5 ⟨hc,A,p,D,b6,d4,M,f,b9,L,r,b2,c,a6,j,b0,d2,u,b5,b1,trivial⟩}};{exact FQ.f18 frk9 12 ⟨hc,A,p,a0,b6,M,f,a7,N,r,b2,a6,j,b0,B,u,a4,b1,trivial⟩};{exact FQ.f2 frk7 6 ⟨b0,d2,a4,trivial⟩}};{exact FQ.f18 frk9 13 ⟨hc,A,p,Q,a0,M,b7,f,a7,N,r,b2,a6,j,B,u,a4,b1,trivial⟩}}}}
    ·exact FQ.f15 frk1 9 ⟨hc,A,p,Q,q,M,b7,y,f,z,h,a7,r,G,u,trivial⟩
   ·rcases a9 with a9|a9
    {rcases b1 with b1|b1;{exact FQ.f16 frk5 14 ⟨hc,A,a0,q,M,b7,y,f,z,h,a7,N,u,a4,a9,b1,trivial⟩};{rcases b2 with b2|b2;{exact FQ.f1 frk4 7 ⟨b2,b1,trivial⟩};{rcases G with G|G|G;{exact FQ.f1 frk4 8 ⟨G,b1,trivial⟩};{rcases c with c|c|c;{exact FQ.f16 frk5 15 ⟨hc,A,p,q,M,b7,y,f,z,b9,h,c,G,u,a9,b1,trivial⟩};{rcases a1 with a1|a1;{exact FQ.f18 frk9 14 ⟨hc,A,p,a0,q,M,y,f,z,h,N,c,a1,G,u,a4,a9,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk3 20 ⟨hc,A,a0,q,M,e1,y,f,z,N,c5,r,b2,a1,B,u,a4,a9,trivial⟩};{exact FQ.f19 frk10 6 ⟨hc,A,p,a0,q,M,y,f,z,h,N,d8,r,c,a1,G,B,u,a4,a9,trivial⟩}}};{exact FQ.f18 frk9 15 ⟨hc,A,p,M,y,f,z,b9,x,a7,N,c5,b2,c,u,a4,b5,a9,b1,trivial⟩}};{rcases a1 with a1|a1;{exact FQ.f16 frk5 16 ⟨hc,A,a0,q,M,b7,f,z,h,N,r,a1,G,u,a4,a9,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk3 21 ⟨hc,A,a0,q,M,e1,y,f,z,N,c5,r,b2,a1,B,u,a4,a9,trivial⟩};{exact FQ.f18 frk9 16 ⟨hc,A,p,a0,q,M,y,f,z,h,N,c5,r,a1,G,B,u,a4,a9,trivial⟩}}}}}}
    ·rcases b1 with b1|b1
     {rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f16 frk5 17 ⟨hc,a0,q,w,b7,y,f,z,h,a7,N,b0,u,a4,a9,b1,trivial⟩};{exact FQ.f7 frk2 3 ⟨p,Q,a0,b7,y,N,b0,a4,trivial⟩};{rcases c with c|c|c;{exact FQ.f16 frk5 18 ⟨hc,A,p,Q,q,M,b7,y,f,z,b9,h,c,b0,u,b1,trivial⟩};{exact FQ.f16 frk5 19 ⟨hc,A,p,Q,q,M,b7,y,f,b9,x,h,c,b0,u,b1,trivial⟩};{exact FQ.f16 frk5 20 ⟨hc,A,p,Q,M,b7,y,f,z,b9,x,h,c,b0,u,b5,b1,trivial⟩}};{exact FQ.f16 frk5 21 ⟨hc,A,a0,q,M,y,f,z,h,a7,N,b0,u,a4,a9,b1,trivial⟩};{rcases O with O|O|O;{exact FQ.f17 frk3 22 ⟨hc,A,p,Q,a0,q,M,b7,y,f,z,h,N,b0,O,a4,b1,trivial⟩};{exact FQ.f17 frk3 23 ⟨hc,A,p,Q,a0,q,M,b7,y,f,h,N,b0,O,u,a4,b1,trivial⟩};{exact FQ.f17 frk3 24 ⟨hc,A,p,Q,a0,q,M,b7,y,f,z,h,N,O,u,a4,b1,trivial⟩}}}
     ·rcases b2 with b2|b2
      ·exact FQ.f1 frk4 9 ⟨b2,b1,trivial⟩
      ·rcases g1 with g1|g1
       ·exact FQ.f5 frk13 4 ⟨p,Q,d5,b7,y,g1,trivial⟩
       ·rcases f4 with f4|f4
        ·exact FQ.f16 frk5 22 ⟨hc,p,Q,a0,d4,z,N,e0,c5,b2,u,a4,g1,b5,f4,b1,trivial⟩
        ·rcases f7 with f7|f7
         ·rcases K with K|K|K
          ·exact FQ.f2 frk7 7 ⟨p,K,a9,trivial⟩
          ·rcases e7 with e7|e7
           ·rcases b8 with b8|b8
            ·rcases n with n|n|n
             ·exact FQ.f1 frk4 10 ⟨n,b1,trivial⟩
             {rcases d3 with d3|d3;{exact FQ.f15 frk1 10 ⟨hc,M,b7,y,f,z,h,a7,K.1,K.2,n,u,a9,d3,trivial⟩};{rcases f3 with f3|f3;{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f1 frk4 11 ⟨b0,d3,trivial⟩};{exact FQ.f5 frk13 5 ⟨a0,w,N,b0,a4,g1,trivial⟩};{rcases c with c|c|c;{rcases g5 with g5|g5;{exact FQ.f18 frk9 17 ⟨hc,A,p,D,M,f,b9,h,L,c,K.1,K.2,b0,n,f3,u,g5,a9,trivial⟩};{exact FQ.f18 frk9 18 ⟨hc,A,p,Q,a0,M,b7,y,f,z,h,N,K.1,K.2,n,u,g5,trivial⟩}};{exact FQ.f7 frk2 4 ⟨p,Q,f,b9,c,n,b1,f7,trivial⟩};{exact FQ.f16 frk5 23 ⟨hc,A,p,Q,d1,M,y,f,z,b9,h,c,n,u,e7,trivial⟩}};{rcases c with c|c|c;{exact FQ.f18 frk9 19 ⟨hc,A,p,a0,M,f,b9,h,N,c,K.1,K.2,b0,n,f3,u,a9,b8,trivial⟩};{exact FQ.f19 frk10 7 ⟨hc,A,p,a0,M,f,b9,x,h,N,c,K.1,K.2,b0,n,u,a4,a9,f7,trivial⟩};{exact FQ.f16 frk5 24 ⟨hc,A,p,d1,M,f,z,b9,h,c,b0,n,u,a9,e7,f7,trivial⟩}};{exact FQ.f3 frk14 0 ⟨f,b0,n,b1,trivial⟩}};{exact FQ.f17 frk3 25 ⟨hc,A,p,Q,a0,M,f,z,h,N,r,K.1,K.2,n,f3,a4,b8,trivial⟩}}}
             {rcases n3 with n3|n3;{exact FQ.f16 frk5 25 ⟨hc,A,p,Q,w,b7,y,f,z,h,K.1,K.2,u,g1,b1,n3,trivial⟩};{rcases d3 with d3|d3;{exact FQ.f17 frk3 26 ⟨hc,p,Q,a0,b6,M,f,z,h,N,K.1,K.2,n,u,a4,d3,b8,trivial⟩};{rcases d7 with d7|d7;{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f1 frk4 12 ⟨b0,d3,trivial⟩};{exact FQ.f5 frk13 6 ⟨a0,w,N,b0,a4,g1,trivial⟩};{exact FQ.f2 frk7 8 ⟨M,b0,d7,trivial⟩};{exact FQ.f5 frk13 7 ⟨a0,M,N,b0,a4,d7,trivial⟩};{exact FQ.f11 frk15 0 ⟨p,Q,a0,b6,M,z,N,b0,n,a4,d7,n3,trivial⟩}};{rcases c with c|c|c;{rcases g5 with g5|g5;{exact FQ.f18 frk9 20 ⟨hc,A,p,D,b6,f,b9,x,h,L,c,K.1,K.2,n,u,g1,g5,d7,a9,trivial⟩};{exact FQ.f18 frk9 21 ⟨hc,A,p,Q,a0,b6,f,z,x,h,N,c,K.1,K.2,n,u,g1,g5,d7,trivial⟩}};{exact FQ.f17 frk3 27 ⟨hc,A,p,Q,b6,f,z,b9,x,h,c,K.1,K.2,n,u,g1,d7,f7,trivial⟩};{exact FQ.f17 frk3 28 ⟨hc,A,p,Q,d1,b6,f,z,b9,x,h,c,n,u,d7,e7,f7,trivial⟩}}}}}
            {rcases c with c|c|c;{rcases n with n|n|n;{exact FQ.f1 frk4 13 ⟨n,b1,trivial⟩};{exact FQ.f18 frk9 22 ⟨hc,A,p,D,M,f,b9,x,h,L,c,K.1,K.2,n,u,a4,a9,b8,trivial⟩};{exact FQ.f18 frk9 23 ⟨hc,A,D,b6,M,f,x,h,a7,L,c,K.1,K.2,n,u,a4,a9,f7,b8,trivial⟩}};{exact FQ.f6 frk11 2 ⟨p,Q,b9,c,a4,f7,b8,trivial⟩};{exact FQ.f18 frk9 24 ⟨hc,A,p,D,d1,d4,M,f,b9,x,h,L,e0,c,u,a9,e7,f7,b8,trivial⟩}}
           ·exact FQ.f3 frk14 1 ⟨K.1,K.2,f4,e7,trivial⟩
          ·rcases f3 with f3|f3
           ·rcases j9 with j9|j9
            {rcases e7 with e7|e7;{rcases n with n|n|n;{exact FQ.f1 frk4 14 ⟨n,b1,trivial⟩};{rcases c with c|c|c;{rcases e6 with e6|e6;{rcases b8 with b8|b8;{rcases k0 with k0|k0;{rcases m0 with m0|m0;{rcases g5 with g5|g5;{rcases i7 with i7|i7;{exact FQ.f13 frk8 1 ⟨p0,p,Q,q,b9,c0,b2,c,k0,b1,i7,e6,trivial⟩};{exact FQ.f14 frk16 0 ⟨D,b7,y,f,h,F,L,K.1,K.2,n,g5,a9,b1,i7,trivial⟩}};{exact FQ.f17 frk3 29 ⟨hc,p,Q,a0,q,M,b7,y,f,h,N,n,f3,u,g5,m0,k0,trivial⟩}};{exact FQ.f16 frk5 26 ⟨hc,p,Q,q,M,b7,y,f,z,b9,h,c,n,u,m0,k0,trivial⟩}};{rcases d0 with d0|d0;{rcases b0 with b0|b0|b0|b0|b0;{exact FQ.f2 frk7 9 ⟨b0,d0,k0,trivial⟩};{exact FQ.f3 frk14 2 ⟨w,b0,g1,d0,trivial⟩};{rcases g5 with g5|g5;{exact FQ.f8 frk17 0 ⟨p,D,b9,L,c,b0,g5,d0,a9,trivial⟩};{exact FQ.f17 frk3 30 ⟨hc,A,p,Q,a0,q,M,b7,y,f,z,h,N,n,u,g5,trivial⟩}};{exact FQ.f1 frk4 15 ⟨b0,d0,trivial⟩};{exact FQ.f3 frk14 3 ⟨f,b0,n,b1,trivial⟩}};{exact FQ.f17 frk3 31 ⟨hc,A,p,a0,q,M,f,b9,x,h,N,c,n,u,d0,a9,b8,trivial⟩}}};{exact FQ.f18 frk9 25 ⟨hc,A,p,D,q,M,f,b9,x,h,a7,L,c,n,u,a9,f7,b8,trivial⟩}};{exact FQ.f16 frk5 27 ⟨hc,A,p,Q,q,M,b7,y,z,b9,h,c,n,u,b1,e6,trivial⟩}};{exact FQ.f7 frk2 5 ⟨p,Q,f,b9,c,n,b1,f7,trivial⟩};{exact FQ.f17 frk18 0 ⟨hc,A,p,Q,M,y,f,z,b9,h,c,K.1,K.2,n,u,e7,trivial⟩}};{exact FQ.f16 frk5 28 ⟨hc,A,p,Q,q,M,f,z,h,a7,K.1,K.2,n,f3,u,b1,f7,trivial⟩}};{exact FQ.f15 frk1 11 ⟨hc,A,p,Q,q,M,f,z,a7,b2,f3,u,e7,j9,b1,f7,trivial⟩}}
            {rcases E with E|E;{rcases n with n|n|n;{exact FQ.f1 frk4 16 ⟨n,b1,trivial⟩};{exact FQ.f18 frk9 26 ⟨hc,A,p,Q,D,q,y,h,a7,c0,N,e0,n,u,a4,g1,j9,E,f7,trivial⟩};{exact FQ.f17 frk18 1 ⟨hc,A,p,Q,M,z,h,a7,c0,K.1,K.2,n,f3,u,b5,f4,j9,E,f7,trivial⟩}};{rcases h0 with h0|h0;{exact FQ.f18 frk9 27 ⟨hc,A,p,Q,a0,q,b7,y,h,c0,N,e0,f3,u,a4,g1,j9,E,h0,trivial⟩};{rcases a6 with a6|a6;{rcases d0 with d0|d0;{exact FQ.f17 frk18 2 ⟨hc,p,Q,D,d4,f,z,h,F,L,e0,u,g1,f4,d0,h0,trivial⟩};{exact FQ.f16 frk5 29 ⟨hc,A,D,q,M,f,F,L,b2,a6,f3,u,a4,d0,a9,E,h0,trivial⟩}};{exact FQ.f8 frk17 1 ⟨p,Q,b2,a6,K.1,K.2,b1,f7,trivial⟩}}}}
           {rcases n with n|n|n;{exact FQ.f1 frk4 17 ⟨n,b1,trivial⟩};{exact FQ.f17 frk18 3 ⟨hc,A,p,Q,a0,q,M,f,z,h,a7,N,n,f3,u,a4,f7,trivial⟩};{rcases c with c|c|c;{exact FQ.f16 frk5 30 ⟨hc,A,p,Q,q,M,f,z,x,h,c,K.1,K.2,n,f3,u,b1,trivial⟩};{exact FQ.f9 frk0 2 ⟨p,Q,x,c,K.1,K.2,n,b1,f7,trivial⟩};{exact FQ.f17 frk18 4 ⟨hc,A,p,Q,M,f,z,x,h,c,K.1,K.2,n,f3,u,f4,b1,f7,trivial⟩}}}
         ·rcases d0 with d0|d0
          ·exact FQ.f4 frk12 1 ⟨p,Q,y,d0,f7,trivial⟩
          ·rcases j with j|j|j
           {rcases f3 with f3|f3;{rcases n with n|n|n;{exact FQ.f1 frk4 18 ⟨n,b1,trivial⟩};{exact FQ.f14 frk16 1 ⟨hc,q,M,y,f,z,h,a7,j,n,u,d0,a9,trivial⟩};{exact FQ.f15 frk1 12 ⟨hc,q,b6,M,y,f,z,h,a7,j,n,f3,u,d0,a9,trivial⟩}};{rcases n with n|n|n;{exact FQ.f1 frk4 19 ⟨n,b1,trivial⟩};{exact FQ.f17 frk18 5 ⟨hc,p,Q,a0,q,M,y,f,z,h,a7,N,r,j,n,f3,a4,trivial⟩};{rcases c with c|c|c;{exact FQ.f17 frk18 6 ⟨hc,a0,q,b6,M,f,x,h,N,c,j,n,f3,u,a4,d0,a9,trivial⟩};{rcases a8 with a8|a8;{exact FQ.f17 frk18 7 ⟨hc,Q,q,b6,M,f,z,x,h,c,j,a8,n,f3,u,a9,trivial⟩};{rcases B with B|B;{rcases a5 with a5|a5;{exact FQ.f4 frk12 2 ⟨a8,a5,trivial⟩};{exact FQ.f19 frk10 8 ⟨hc,Q,a0,q,f,z,x,h,a7,N,c5,r,c,j,n,B,a5,u,a4,trivial⟩}};{exact FQ.f18 frk9 28 ⟨hc,p,Q,a0,q,M,y,f,z,h,N,r,j,a8,n,B,f3,a4,trivial⟩}}};{exact FQ.f17 frk18 8 ⟨hc,a0,d4,M,y,f,x,N,c5,r,b2,c,j,f3,a4,f4,d0,a9,trivial⟩}}}}
           ·exact FQ.f1 frk4 20 ⟨j,f7,trivial⟩
           {rcases i1 with i1|i1;{rcases G with G|G|G;{exact FQ.f1 frk4 21 ⟨G,b1,trivial⟩};{exact FQ.f18 frk9 29 ⟨hc,A,p,Q,a0,q,M,f,x,h,a7,N,i1,j,G,u,a4,d0,trivial⟩};{exact FQ.f18 frk9 30 ⟨hc,A,p,Q,a0,q,M,f,x,h,a7,N,i1,j,G,u,a4,d0,trivial⟩}};{rcases n with n|n|n;{exact FQ.f1 frk4 22 ⟨n,b1,trivial⟩};{exact FQ.f16 frk5 31 ⟨hc,A,p,Q,q,M,f,x,h,a7,i1,j,n,u,d0,trivial⟩};{rcases B with B|B;{rcases O with O|O|O;{exact FQ.f17 frk18 9 ⟨hc,A,p,Q,b6,M,f,x,h,i1,j,n,B,O,f4,trivial⟩};{exact FQ.f17 frk18 10 ⟨hc,A,p,Q,q,b6,M,f,b9,h,a7,i1,j,n,O,u,b1,trivial⟩};{rcases V with V|V;{exact FQ.f19 frk10 9 ⟨hc,A,p,Q,a0,q,b6,M,f,x,h,N,i1,V,j,n,B,O,u,a4,trivial⟩};{rcases P with P|P;{exact FQ.f18 frk9 31 ⟨hc,A,p,a0,D,q,M,f,x,h,i1,V.1,V.2,j,n,B,O,u,P,trivial⟩};{exact FQ.f19 frk10 10 ⟨hc,A,p,Q,a0,q,M,e1,f,x,h,a7,N,r,i1,j,n,B,a4,P,trivial⟩}}}};{exact FQ.f19 frk10 11 ⟨hc,A,p,Q,a0,q,b6,M,f,x,h,N,i1,j,n,B,u,a4,trivial⟩}}}}
 ·rcases u with u|u
  ·rcases g3 with g3|g3
   ·rcases m2 with m2|m2
    ·exact FQ.f17 frk18 11 ⟨hc,I,A,p,D,q,M,w,b7,y,a7,c0,c9,r,u,m2,g3,trivial⟩
    ·rcases d9 with d9|d9
     ·exact FQ.f16 frk19 0 ⟨hc,A,p,w,b7,y,a7,c8,e4,c0,r,u,d9,m2,g3,trivial⟩
     ·rcases G with G|G|G
      {rcases m9 with m9|m9;{rcases l4 with l4|l4;{rcases a2 with a2|a2;{exact FQ.f16 frk19 1 ⟨hc,I,A,S,w,y,f,h,a7,L,r,G,u,a4,a2,l4,trivial⟩};{exact FQ.f16 frk19 2 ⟨hc,A,D,M,b7,y,f,h,a7,N,r,G,u,a2,l4,trivial⟩}};{rcases h9 with h9|h9;{rcases b8 with b8|b8;{exact FQ.f6 frk11 3 ⟨j8,a4,m9,b8,l4,h9,trivial⟩};{exact FQ.f17 frk18 12 ⟨hc,I,A,D,M,w,y,a7,c0,L,r,G,u,b8,h9,trivial⟩}};{exact FQ.f15 frk1 13 ⟨hc,I,A,q,M,w,b7,y,f,h,F,r,G,u,h9,trivial⟩}}};{exact FQ.f17 frk18 13 ⟨hc,A,D,q,d5,w,b7,y,a7,c0,L,r,G,u,a4,m9,trivial⟩}}
      {rcases c with c|c|c;{rcases k2 with k2|k2;{rcases c1 with c1|c1;{exact FQ.f18 frk20 0 ⟨hc,A,p,D,d1,M,b7,y,f,b9,h,L,r,c,u,a4,k2,c1,trivial⟩};{exact FQ.f15 frk1 14 ⟨hc,A,d1,S,w,b7,y,f,h,r,c,G,u,k2,c1,trivial⟩}};{rcases h5 with h5|h5;{rcases c1 with c1|c1;{exact FQ.f19 frk10 12 ⟨hc,A,p,D,q,M,b7,y,f,b9,c0,L,r,c,G,u,a4,c1,h5,trivial⟩};{exact FQ.f18 frk20 1 ⟨hc,A,D,q,S,w,b7,y,f,c0,L,r,c,G,u,a4,c1,h5,trivial⟩}};{rcases b1 with b1|b1;{exact FQ.f15 frk1 15 ⟨hc,I,A,M,w,b7,y,f,h,F,r,u,b1,k2,h5,trivial⟩};{exact FQ.f17 frk18 14 ⟨hc,A,D,M,w,f,h,F,L,r,c,G,u,a4,b1,k2,h5,trivial⟩}}}};{rcases n5 with n5|n5;{exact FQ.f17 frk18 15 ⟨hc,I,A,p,q,w,y,f,b9,a7,c0,r,c,G,u,g3,n5,trivial⟩};{rcases d6 with d6|d6;{rcases a1 with a1|a1;{exact FQ.f18 frk20 2 ⟨hc,I,A,p,D,q,M,f,b9,h,L,r,c,a1,G,u,a4,d6,trivial⟩};{exact FQ.f20 frk21 0 ⟨hc,I,A,p,D,b6,M,y,a7,c8,c0,N,e0,r,c,a1,G,u,d6,g3,n5,trivial⟩}};{rcases h9 with h9|h9;{rcases g0 with g0|g0|g0;{exact FQ.f17 frk18 16 ⟨hc,I,p,w,y,f,b9,a7,c0,r,c,g0,G,u,h9,trivial⟩};{exact FQ.f19 frk10 13 ⟨hc,I,A,p,D,w,y,f,b9,c0,L,r,c,g0,G,u,d6,h9,trivial⟩};{exact FQ.f19 frk10 14 ⟨hc,A,p,D,S,w,f,b9,a7,c0,L,r,c,g0,G,u,d6,h9,trivial⟩}};{rcases n with n|n|n;{exact FQ.f15 frk1 16 ⟨hc,I,A,q,M,w,b7,y,f,h,F,r,n,u,h9,trivial⟩};{exact FQ.f19 frk10 15 ⟨hc,A,p,D,q,M,b7,y,f,h,F,L,r,c,n,G,u,d6,h9,trivial⟩};{exact FQ.f17 frk18 17 ⟨hc,I,A,D,q,b6,w,y,j8,f,h,a7,L,r,n,u,d6,trivial⟩}}}}};{exact FQ.f17 frk18 18 ⟨hc,I,A,p,b7,y,f,b9,a7,c8,e4,c0,r,c,G,u,d9,g3,trivial⟩}}
      ·exact FQ.f16 frk19 3 ⟨hc,I,A,D,d1,M,y,j8,f,h,a7,L,r,G,u,a4,trivial⟩
   ·rcases d0 with d0|d0
    ·exact FQ.f7 frk2 6 ⟨D,d5,w,b7,y,L,a4,d0,trivial⟩
    ·rcases a9 with a9|a9
     {rcases E with E|E;{rcases K with K|K|K;{exact FQ.f3 frk14 4 ⟨K,E,g3,trivial⟩};{rcases n with n|n|n;{rcases c with c|c|c;{exact FQ.f18 frk20 3 ⟨hc,A,S,w,b7,y,f,b9,h,r,c,K.1,K.2,n,u,a9,E,g3,trivial⟩};{exact FQ.f18 frk20 4 ⟨hc,A,S,w,b7,y,f,b9,h,r,c,K.1,K.2,n,u,a9,E,g3,trivial⟩};{exact FQ.f18 frk20 5 ⟨hc,A,w,b7,y,b9,a7,c8,c0,r,c,K.1,K.2,n,u,a9,E,g3,trivial⟩}};{rcases c with c|c|c;{rcases b1 with b1|b1;{exact FQ.f18 frk20 6 ⟨hc,A,w,b7,y,f,b9,h,a7,r,c,K.1,K.2,u,a9,E,g3,b1,trivial⟩};{exact FQ.f19 frk10 16 ⟨hc,A,D,M,f,b9,h,L,r,c,K.1,K.2,n,u,a4,a9,E,g3,b1,trivial⟩}};{exact FQ.f18 frk20 7 ⟨hc,A,M,w,y,f,b9,h,a7,r,c,K.1,K.2,n,u,a9,E,g3,trivial⟩};{exact FQ.f18 frk20 8 ⟨hc,A,w,y,b9,p1,c8,e4,c0,r,c,K.1,K.2,u,a9,E,g3,trivial⟩}};{exact FQ.f17 frk18 19 ⟨hc,I,A,D,b6,M,y,j8,f,h,a7,L,r,K.1,K.2,n,u,a4,trivial⟩}};{rcases j5 with j5|j5;{rcases l0 with l0|l0;{rcases c with c|c|c;{exact FQ.f17 frk18 20 ⟨hc,A,q,M,w,b7,y,b9,c0,r,c,u,a9,E,g3,l0,j5,trivial⟩};{exact FQ.f17 frk18 21 ⟨hc,A,q,w,y,b9,a7,c0,r,c,u,a9,E,g3,l0,j5,trivial⟩};{exact FQ.f17 frk18 22 ⟨hc,A,q,w,b7,y,b9,a7,c8,e4,c0,r,c,u,a9,E,g3,trivial⟩}};{exact FQ.f17 frk18 23 ⟨hc,A,D,q,d5,y,a7,c0,L,c9,r,u,a4,a9,E,l0,j5,trivial⟩}};{rcases n with n|n|n;{exact FQ.f17 frk18 24 ⟨hc,I,A,Q,M,w,b7,y,f,h,F,r,K.1,K.2,n,u,g3,j5,trivial⟩};{rcases b8 with b8|b8;{exact FQ.f17 frk18 25 ⟨hc,I,A,Q,w,f,h,F,r,K.1,K.2,n,u,a4,d0,g3,b8,j5,trivial⟩};{exact FQ.f16 frk19 4 ⟨hc,I,A,D,q,M,y,f,h,a7,L,r,n,u,a4,b8,trivial⟩}};{exact FQ.f17 frk18 26 ⟨hc,I,A,D,q,M,y,j8,f,h,a7,L,r,K.1,K.2,n,u,a4,trivial⟩}}}};{rcases b8 with b8|b8;{exact FQ.f16 frk19 5 ⟨hc,A,q,j8,f,h,F,N,d8,c5,r,u,a4,d0,a9,E,b8,trivial⟩};{exact FQ.f17 frk18 27 ⟨hc,A,D,q,y,f,h,a7,c8,F,L,c5,r,u,a9,E,b8,trivial⟩}}}
     {rcases n with n|n|n;{exact FQ.f16 frk19 6 ⟨hc,A,D,q,w,y,f,h,a7,L,r,n,u,a4,d0,a9,trivial⟩};{exact FQ.f16 frk19 7 ⟨hc,A,D,q,w,y,f,h,a7,L,r,n,u,a4,d0,a9,trivial⟩};{exact FQ.f17 frk18 28 ⟨hc,A,D,q,b6,w,y,f,h,a7,L,r,n,u,a4,d0,a9,trivial⟩}}
  ·rcases E with E|E
   ·rcases f5 with f5|f5
    {rcases b1 with b1|b1;{rcases h5 with h5|h5;{rcases g0 with g0|g0|g0;{exact FQ.f15 frk1 17 ⟨hc,I,q,d5,w,b7,y,z,a7,c0,g0,u,b1,h5,trivial⟩};{exact FQ.f17 frk18 29 ⟨hc,A,D,q,w,b7,y,z,a7,c0,L,g0,u,a4,b1,h5,trivial⟩};{exact FQ.f17 frk18 30 ⟨hc,A,D,q,d5,w,b7,z,a7,c0,L,g0,u,a4,b1,h5,trivial⟩}};{rcases O with O|O|O;{exact FQ.f15 frk1 18 ⟨hc,A,w,b7,y,f,z,h,F,O,b1,h5,trivial⟩};{exact FQ.f15 frk1 19 ⟨hc,I,A,M,w,b7,y,f,h,a7,F,O,u,b1,h5,trivial⟩};{exact FQ.f16 frk19 8 ⟨hc,A,D,q,d5,w,b7,y,f,z,h,L,O,u,a4,b1,trivial⟩}}};{rcases b2 with b2|b2;{exact FQ.f1 frk4 23 ⟨b2,b1,trivial⟩};{rcases a1 with a1|a1;{rcases n with n|n|n;{exact FQ.f1 frk4 24 ⟨n,b1,trivial⟩};{rcases c with c|c|c;{exact FQ.f17 frk18 31 ⟨hc,A,p,D,q,M,f,z,b9,x,h,L,c,n,u,a4,b1,trivial⟩};{exact FQ.f18 frk20 9 ⟨hc,A,p,D,q,M,y,f,z,b9,h,L,c,a1,n,u,a4,b1,trivial⟩};{exact FQ.f19 frk10 17 ⟨hc,A,p,D,d1,w,y,b9,x,c8,c0,L,b2,c,a1,n,u,a4,E,b1,trivial⟩}};{rcases c with c|c|c;{exact FQ.f18 frk20 10 ⟨hc,A,D,q,S,w,f,x,h,a7,L,c,a1,n,u,a4,b1,f5,trivial⟩};{rcases j with j|j|j;{exact FQ.f15 frk1 20 ⟨hc,I,q,S,w,f,z,h,a7,a1,j,n,u,b1,f5,trivial⟩};{exact FQ.f19 frk10 18 ⟨hc,A,p,D,q,S,w,f,x,h,L,c,a1,j,n,u,a4,b1,f5,trivial⟩};{exact FQ.f19 frk10 19 ⟨hc,A,p,D,q,S,w,f,x,h,L,c,a1,j,n,u,a4,b1,f5,trivial⟩}};{exact FQ.f19 frk10 20 ⟨hc,A,D,S,w,y,z,x,e4,c0,L,c,a1,n,u,a4,E,b1,f5,trivial⟩}}};{exact FQ.f18 frk20 11 ⟨hc,A,D,q,d5,w,y,z,f1,c0,L,a1,u,a4,E,b1,f5,trivial⟩}}}}
    ·rcases b2 with b2|b2
     ·exact FQ.f2 frk7 10 ⟨b6,b2,f5,trivial⟩
     ·rcases n with n|n|n
      ·exact FQ.f2 frk7 11 ⟨b6,n,f5,trivial⟩
      {rcases O with O|O|O;{rcases a1 with a1|a1;{rcases c with c|c|c;{exact FQ.f18 frk20 12 ⟨hc,A,p,D,q,b6,M,f,z,b9,h,L,c,n,O,u,a4,f5,trivial⟩};{exact FQ.f19 frk10 21 ⟨hc,A,p,D,q,b6,M,y,f,z,b9,h,L,c,a1,n,u,a4,f5,trivial⟩};{exact FQ.f20 frk21 1 ⟨hc,A,p,D,d1,b6,M,w,y,b9,x,c0,L,b2,c,a1,n,O,a4,E,f5,trivial⟩}};{exact FQ.f19 frk10 22 ⟨hc,A,p,Q,D,q,b6,w,y,z,a7,c0,L,b2,a1,n,O,a4,E,trivial⟩}};{exact FQ.f16 frk19 9 ⟨hc,I,A,D,q,M,y,f,h,a7,k7,L,n,O,u,a4,trivial⟩};{exact FQ.f15 frk1 21 ⟨hc,A,a0,D,q,M,w,y,f,z,h,a7,n,O,u,trivial⟩}}
      ·rcases c with c|c|c
       ·exact FQ.f18 frk20 13 ⟨hc,A,p,D,q,b6,S,w,f,b9,x,h,L,c,n,u,a4,f5,trivial⟩
       ·rcases O with O|O|O
        {rcases j with j|j|j;{rcases a1 with a1|a1;{rcases G with G|G|G;{exact FQ.f2 frk7 12 ⟨b6,G,f5,trivial⟩};{rcases a8 with a8|a8;{rcases c1 with c1|c1;{exact FQ.f19 frk10 23 ⟨hc,p,D,q,b6,M,y,f,z,h,L,c,a1,j,G,O,a4,f5,c1,trivial⟩};{exact FQ.f17 frk22 0 ⟨hc,I,q,b6,w,y,f,z,h,c,j,a8,G,O,f5,c1,trivial⟩}};{exact FQ.f16 frk19 10 ⟨hc,I,p,q,S,w,y,f,z,h,c,a1,j,a8,G,O,trivial⟩}};{exact FQ.f19 frk10 24 ⟨hc,p,D,q,b6,S,w,f,z,x,h,L,c,a1,j,G,O,a4,f5,trivial⟩}};{exact FQ.f17 frk22 1 ⟨hc,I,D,q,b6,S,w,y,f,z,h,a7,c0,e0,a1,j,O,E,trivial⟩}};{exact FQ.f19 frk10 25 ⟨hc,A,p,D,q,b6,S,w,f,x,h,a7,L,c,j,n,O,a4,f5,trivial⟩};{rcases B with B|B;{exact FQ.f20 frk21 2 ⟨hc,A,p,D,w,x,a7,c8,c0,L,c,j,n,B,O,a4,E,f5,trivial⟩};{exact FQ.f19 frk10 26 ⟨hc,A,p,Q,D,q,S,w,f,x,h,a7,L,c,j,n,B,O,a4,trivial⟩}}}
        ·exact FQ.f19 frk10 27 ⟨hc,A,p,D,q,b6,w,y,j8,f,b9,h,a7,L,c,n,O,u,a4,trivial⟩
        ·rcases j with j|j|j
         ·rcases a5 with a5|a5
          ·exact FQ.f17 frk22 2 ⟨hc,I,Q,q,b6,M,y,f,x,h,c,j,n,a5,O,u,trivial⟩
          ·rcases a8 with a8|a8
           ·exact FQ.f17 frk22 3 ⟨hc,I,Q,q,b6,y,f,x,h,c,j,a8,n,a5,O,u,trivial⟩
           ·rcases h8 with h8|h8
            ·rcases d2 with d2|d2
             ·exact FQ.f15 frk1 22 ⟨hc,I,q,b6,S,w,f,z,h,r,j,n,d2,h8,trivial⟩
             ·rcases a3 with a3|a3
              ·rcases G with G|G|G
               ·exact FQ.f2 frk7 13 ⟨b6,G,f5,trivial⟩
               {rcases P with P|P;{rcases g7 with g7|g7;{exact FQ.f15 frk1 23 ⟨hc,I,D,q,S,w,f,z,h,L,j,O,d2,u,g7,trivial⟩};{rcases a2 with a2|a2;{exact FQ.f18 frk20 14 ⟨hc,I,Q,q,S,w,f,x,h,L,c,j,G,O,u,a2,P,a3,trivial⟩};{rcases e9 with e9|e9;{rcases i9 with i9|i9;{rcases a1 with a1|a1;{rcases g6 with g6|g6;{exact FQ.f18 frk20 15 ⟨hc,D,q,d5,y,f,z,h,N,r,c,j,a8,G,a5,a2,g6,i9,trivial⟩};{exact FQ.f18 frk20 16 ⟨hc,I,p,D,q,w,f,x,h,L,r,c,a1,j,G,O,g6,g7,trivial⟩}};{exact FQ.f17 frk22 4 ⟨hc,I,Q,q,b6,M,y,z,c0,b2,a1,j,O,u,E,e9,P,trivial⟩}};{exact FQ.f18 frk20 17 ⟨hc,I,Q,D,q,w,f,x,h,L,r,c,j,G,d2,P,i9,g7,trivial⟩}};{exact FQ.f17 frk22 5 ⟨hc,I,Q,q,M,z,h,c,j,n,G,O,u,e9,P,trivial⟩}}}};{rcases B with B|B;{exact FQ.f18 frk20 18 ⟨hc,I,S,w,y,x,a7,c0,r,c,j,n,B,a5,u,E,trivial⟩};{rcases a1 with a1|a1;{rcases c6 with c6|c6;{exact FQ.f16 frk19 11 ⟨hc,I,p,q,S,y,f,h,r,a1,j,n,B,a5,c6,P,trivial⟩};{exact FQ.f17 frk22 6 ⟨hc,I,p,q,S,w,f,z,h,r,c,a1,j,n,G,B,c6,trivial⟩}};{exact FQ.f18 frk20 19 ⟨hc,I,p,S,y,x,c0,r,b2,c,a1,j,G,B,a5,E,P,trivial⟩}}}}
               {rcases g7 with g7|g7;{exact FQ.f17 frk22 7 ⟨hc,I,D,q,S,w,f,z,h,L,j,a8,a5,O,u,g7,trivial⟩};{rcases a2 with a2|a2;{rcases P with P|P;{exact FQ.f18 frk20 20 ⟨hc,I,Q,q,S,w,f,x,h,L,c,j,G,O,u,a2,P,a3,trivial⟩};{rcases B with B|B;{exact FQ.f16 frk19 12 ⟨hc,I,M,w,y,z,a7,c0,r,j,n,B,u,E,trivial⟩};{rcases c6 with c6|c6;{rcases a1 with a1|a1;{exact FQ.f15 frk1 24 ⟨hc,I,p,q,S,d5,f,h,r,a1,j,G,a5,c6,P,trivial⟩};{exact FQ.f18 frk20 21 ⟨hc,I,S,d5,y,z,c0,c9,r,a1,j,B,a5,E,a2,P,trivial⟩}};{rcases a1 with a1|a1;{exact FQ.f16 frk19 13 ⟨hc,q,S,w,y,f,z,x,h,r,c,a1,j,G,a5,c6,trivial⟩};{exact FQ.f20 frk21 3 ⟨hc,I,q,S,d5,y,x,h,c0,L,e0,r,c,a1,j,B,a5,d2,E,a2,c6,trivial⟩}}}}};{rcases P with P|P;{rcases h4 with h4|h4;{exact FQ.f17 frk22 8 ⟨hc,I,Q,q,b6,z,x,h,c,j,G,a5,O,u,h4,P,trivial⟩};{rcases e6 with e6|e6;{rcases i9 with i9|i9;{rcases g6 with g6|g6;{exact FQ.f17 frk22 9 ⟨hc,D,q,f,z,h,N,r,j,a8,G,a5,u,a2,g6,i9,trivial⟩};{rcases a1 with a1|a1;{exact FQ.f18 frk20 22 ⟨hc,I,p,D,q,w,f,x,h,L,r,c,a1,j,G,O,g6,g7,trivial⟩};{exact FQ.f17 frk22 10 ⟨hc,I,Q,q,b6,M,y,z,c0,b2,a1,j,O,u,E,e6,P,trivial⟩}}};{exact FQ.f18 frk20 23 ⟨hc,I,Q,D,S,w,f,x,h,L,r,c,j,G,d2,P,i9,g7,trivial⟩}};{exact FQ.f17 frk22 11 ⟨hc,I,Q,q,z,x,h,c,j,n,a5,O,u,h4,e6,P,trivial⟩}}};{rcases B with B|B;{exact FQ.f18 frk20 24 ⟨hc,I,S,w,y,x,a7,c0,r,c,j,n,B,a5,u,E,trivial⟩};{rcases a1 with a1|a1;{rcases c6 with c6|c6;{exact FQ.f15 frk1 25 ⟨hc,I,p,q,S,d5,f,h,r,a1,j,G,a5,c6,P,trivial⟩};{exact FQ.f17 frk22 12 ⟨hc,p,D,q,S,w,f,z,x,h,r,c,a1,j,G,a2,c6,trivial⟩}};{exact FQ.f19 frk10 28 ⟨hc,I,D,S,d5,y,x,c0,c9,r,c,a1,j,B,a5,E,P,trivial⟩}}}}}}
              ·rcases j2 with j2|j2
               ·rcases B with B|B
                ·exact FQ.f20 frk21 4 ⟨hc,Q,a0,z,x,c0,N,c,j,a8,n,B,a5,O,u,E,j2,f5,a3,trivial⟩
                ·rcases b3 with b3|b3
                 ·rcases l5 with l5|l5
                  ·rcases b4 with b4|b4
                   ·rcases l3 with l3|l3
                    {rcases P with P|P;{rcases a9 with a9|a9;{rcases c1 with c1|c1;{exact FQ.f17 frk22 13 ⟨hc,p,z,x,h,c,j,n,B,O,b4,u,a9,b3,c1,P,trivial⟩};{rcases G with G|G|G;{exact FQ.f2 frk7 14 ⟨b6,G,f5,trivial⟩};{exact FQ.f20 frk21 5 ⟨hc,a0,y,f,z,h,c0,N,r,c,j,G,B,b4,a9,b3,l3,c1,P,l5,a3,trivial⟩};{exact FQ.f16 frk19 14 ⟨hc,a0,f,z,h,c0,N,r,j,G,u,a9,b3,l3,c1,l5,a3,trivial⟩}}};{exact FQ.f19 frk10 29 ⟨hc,Q,D,x,h,L,c,j,n,B,O,b4,u,a9,b3,h8,P,a3,trivial⟩}};{exact FQ.f19 frk10 30 ⟨hc,a0,D,d5,z,x,h,N,r,c,j,n,B,a5,b4,P,a3,trivial⟩}}
                    {rcases P with P|P;{rcases h3 with h3|h3;{rcases k4 with k4|k4;{rcases a9 with a9|a9;{rcases l2 with l2|l2;{exact FQ.f19 frk10 31 ⟨hc,p,a0,z,c0,N,r,j,a8,n,B,O,h3,a9,b3,l2,k4,a3,trivial⟩};{rcases h2 with h2|h2;{exact FQ.f19 frk23 0 ⟨hc,p,a0,q,f,z,x,h,N,c,j,B,u,h3,a9,b3,a3,h2,trivial⟩};{rcases c6 with c6|c6;{rcases m5 with m5|m5;{rcases e6 with e6|e6;{rcases m7 with m7|m7;{rcases a1 with a1|a1;{exact FQ.f19 frk23 1 ⟨hc,I,p,a0,b6,f,z,h,F,N,r,a1,j,a8,n,u,b3,m5,m7,a3,trivial⟩};{exact FQ.f17 frk22 14 ⟨d1,b6,d5,y,c0,b2,a1,a8,a5,O,a9,c6,l2,h8,e6,k4,a3,h2,trivial⟩}};{rcases m6 with m6|m6;{rcases n8 with n8|n8;{rcases a1 with a1|a1;{exact FQ.f17 frk22 15 ⟨hc,p,y,c0,r,b2,a1,j,a8,n,B,h3,a9,b3,c6,e6,n8,trivial⟩};{exact FQ.f14 frk16 2 ⟨b6,y,c0,b2,a1,O,a9,m6,c6,h8,e6,k4,a3,h2,trivial⟩}};{exact FQ.f17 frk22 16 ⟨hc,a0,b6,f,z,h,F,N,j,n,O,u,a9,b3,h8,n8,a3,trivial⟩}};{exact FQ.f14 frk16 3 ⟨a0,q,b6,z,c0,N,b2,n,O,a9,m6,m7,h8,e6,a3,trivial⟩}}};{exact FQ.f19 frk23 2 ⟨hc,p,a0,q,b6,z,x,h,N,c,j,n,B,u,a9,b3,e6,a3,trivial⟩}};{exact FQ.f15 frk1 26 ⟨hc,I,d1,b6,f,z,h,F,r,j,n,b3,m5,c6,l2,trivial⟩}};{exact FQ.f19 frk23 3 ⟨hc,p,a0,q,b6,f,z,x,h,N,c,j,n,B,a9,b3,c6,a3,trivial⟩}}}};{exact FQ.f19 frk23 4 ⟨hc,Q,D,f,x,h,L,c,j,n,B,O,u,h3,a9,b3,h8,P,a3,trivial⟩}};{exact FQ.f18 frk20 25 ⟨hc,I,p,f,z,F,b2,j,a8,B,u,h3,b3,h8,l3,k4,a3,trivial⟩}};{exact FQ.f19 frk23 5 ⟨hc,a0,q,y,z,x,h,N,c,j,n,B,O,b4,u,h3,b3,P,a3,trivial⟩}};{exact FQ.f19 frk23 6 ⟨hc,a0,D,d5,z,x,h,N,r,c,j,n,B,a5,b4,P,a3,trivial⟩}}
                   ·exact FQ.f19 frk23 7 ⟨hc,Q,a0,q,f,z,x,h,a7,N,r,c,j,n,a5,b4,a3,trivial⟩
                  ·exact FQ.f16 frk19 15 ⟨hc,a0,D,q,f,z,h,N,j,O,u,b3,j2,h8,l5,a3,trivial⟩
                 ·exact FQ.f19 frk23 8 ⟨hc,Q,a0,q,f,z,x,h,N,r,c,j,a8,n,B,a5,u,b3,a3,trivial⟩
               {rcases a1 with a1|a1;{rcases k6 with k6|k6;{exact FQ.f20 frk21 6 ⟨hc,a0,d1,b6,y,f,z,x,h,F,N,r,c,a1,j,a8,n,a5,j2,a3,k6,trivial⟩};{rcases K with K|K|K;{exact FQ.f20 frk21 7 ⟨hc,p,a0,q,b6,z,x,c0,N,r,c,a1,K,j,a8,n,a5,E,a3,k6,trivial⟩};{rcases P with P|P;{rcases a9 with a9|a9;{exact FQ.f20 frk21 8 ⟨hc,a0,b6,z,x,c0,N,r,c,a1,K.1,K.2,j,a8,n,a5,u,a9,E,a3,k6,trivial⟩};{exact FQ.f20 frk21 9 ⟨hc,Q,D,b6,x,c0,L,c,K.1,K.2,j,n,a5,O,u,a4,a9,E,j2,P,k6,trivial⟩}};{exact FQ.f19 frk23 9 ⟨hc,a0,D,b6,d5,f,z,x,h,r,c,a1,K.1,K.2,j,n,a5,h8,P,a3,trivial⟩}};{exact FQ.f20 frk21 10 ⟨hc,a0,D,q,y,f,z,x,h,r,c,a1,K.1,K.2,j,n,a5,E,j2,a3,trivial⟩}}};{exact FQ.f20 frk21 11 ⟨hc,Q,a0,D,q,b6,y,x,a7,c0,N,c9,r,c,a1,j,a5,u,E,a3,trivial⟩}}
            ·exact FQ.f19 frk23 10 ⟨hc,a0,q,b6,S,y,f,z,x,h,N,r,c,j,a8,n,a5,a4,h8,trivial⟩
         ·exact FQ.f19 frk23 11 ⟨hc,A,p,D,q,b6,S,w,f,x,h,L,c,j,n,O,u,a4,f5,trivial⟩
         ·rcases a8 with a8|a8
          ·exact FQ.f19 frk23 12 ⟨hc,A,Q,D,q,b6,M,w,f,x,h,L,c,j,a8,n,O,u,a4,trivial⟩
          ·rcases B with B|B
           ·exact FQ.f18 frk20 26 ⟨hc,A,p,Q,M,w,x,a7,c0,r,c,j,n,B,O,E,trivial⟩
           ·rcases e3 with e3|e3
            ·exact FQ.f6 frk11 4 ⟨p,Q,S,d5,j,a8,e3,trivial⟩
            ·rcases G with G|G|G
             ·exact FQ.f2 frk7 15 ⟨b6,G,f5,trivial⟩
             {rcases a1 with a1|a1;{rcases K with K|K|K;{exact FQ.f16 frk19 16 ⟨hc,A,p,q,S,w,f,x,h,r,c,a1,K,j,G,u,trivial⟩};{rcases P with P|P;{rcases i8 with i8|i8;{exact FQ.f19 frk23 13 ⟨hc,A,Q,D,M,w,f,x,L,b2,c,K.1,K.2,j,O,u,a4,i8,P,trivial⟩};{rcases f8 with f8|f8;{exact FQ.f19 frk23 14 ⟨hc,A,Q,D,M,f,h,L,c,K.1,K.2,j,G,O,u,a4,i8,f8,P,trivial⟩};{exact FQ.f19 frk23 15 ⟨hc,A,p,D,w,f,x,h,L,r,c,K.1,K.2,j,G,a4,e3,f8,P,trivial⟩}}};{rcases f8 with f8|f8;{exact FQ.f17 frk22 17 ⟨hc,A,p,Q,M,f,x,h,r,c,a1,K.1,K.2,j,G,f8,P,trivial⟩};{exact FQ.f17 frk22 18 ⟨hc,A,p,Q,S,w,f,x,h,r,c,K.1,K.2,j,G,f8,trivial⟩}}};{exact FQ.f17 frk22 19 ⟨hc,A,p,Q,q,w,f,x,h,r,c,a1,K.1,K.2,j,n,u,e3,trivial⟩}};{exact FQ.f20 frk21 12 ⟨hc,A,p,Q,D,w,x,c0,L,r,b2,c,a1,j,G,B,a4,e3,E,trivial⟩}}
             {rcases a1 with a1|a1;{rcases K with K|K|K;{exact FQ.f16 frk19 17 ⟨hc,A,p,q,S,w,f,x,h,r,c,a1,K,j,G,u,trivial⟩};{rcases a9 with a9|a9;{exact FQ.f17 frk22 20 ⟨hc,A,p,b6,S,w,f,x,h,r,c,a1,K.1,K.2,j,n,u,a9,trivial⟩};{rcases P with P|P;{rcases h4 with h4|h4;{exact FQ.f19 frk23 16 ⟨hc,A,D,b6,w,x,h,L,r,c,a1,K.1,K.2,j,n,u,a4,e3,h4,P,trivial⟩};{rcases i8 with i8|i8;{exact FQ.f19 frk23 17 ⟨hc,A,D,w,f,x,L,b2,c,a1,K.1,K.2,j,B,u,a4,e3,i8,P,trivial⟩};{rcases o4 with o4|o4;{exact FQ.f16 frk19 18 ⟨hc,A,p,d1,M,f,h,F,j,a8,O,u,a9,i8,o4,trivial⟩};{exact FQ.f13 frk8 2 ⟨Q,x,c0,b2,c,K.1,K.2,n,h4,P,o4,trivial⟩}}}};{rcases f8 with f8|f8;{exact FQ.f17 frk22 21 ⟨hc,A,p,Q,b6,M,f,x,h,r,c,a1,K.1,K.2,j,n,f8,P,trivial⟩};{rcases c4 with c4|c4|c4;{exact FQ.f17 frk22 22 ⟨hc,p,b6,S,w,f,x,h,r,c,a1,K.1,K.2,j,n,c4,a9,P,trivial⟩};{exact FQ.f4 frk12 3 ⟨p,c4,P,trivial⟩};{exact FQ.f17 frk22 23 ⟨hc,A,p,b6,w,f,x,h,r,c,K.1,K.2,j,n,c4,f8,trivial⟩}}}}};{exact FQ.f18 frk20 27 ⟨hc,A,p,a0,D,q,w,f,x,h,r,c,a1,K.1,K.2,j,n,u,e3,trivial⟩}};{exact FQ.f18 frk20 28 ⟨hc,A,p,Q,w,x,c0,r,c,a1,j,n,G,B,u,e3,E,trivial⟩}}
       ·exact FQ.f19 frk23 18 ⟨hc,A,D,b6,S,w,e1,y,x,h,a7,c0,L,e0,c,n,u,a4,E,f5,trivial⟩
   ·rcases O with O|O|O
    ·rcases d0 with d0|d0
     ·exact FQ.f7 frk2 7 ⟨D,d5,w,b7,y,L,a4,d0,trivial⟩
     ·rcases a8 with a8|a8
      {rcases b1 with b1|b1;{rcases b3 with b3|b3;{rcases g0 with g0|g0|g0;{exact FQ.f14 frk16 4 ⟨hc,q,S,f,z,h,e4,F,g0,O,b3,E,trivial⟩};{exact FQ.f15 frk1 27 ⟨hc,A,q,y,f,z,h,a7,e4,F,g0,u,d0,b3,E,b1,trivial⟩};{exact FQ.f14 frk16 5 ⟨hc,A,q,S,b7,f,z,h,a7,g0,O,d0,b3,b1,trivial⟩}};{exact FQ.f14 frk16 6 ⟨hc,I,A,q,w,f,z,h,c8,F,u,d0,b3,E,b1,trivial⟩}};{rcases b2 with b2|b2;{exact FQ.f1 frk4 25 ⟨b2,b1,trivial⟩};{rcases d3 with d3|d3;{rcases c with c|c|c;{exact FQ.f17 frk22 24 ⟨hc,p,D,q,M,w,f,b9,x,h,F,d8,c5,c,O,d3,E,b1,trivial⟩};{rcases a3 with a3|a3;{rcases K with K|K|K;{exact FQ.f19 frk23 19 ⟨hc,I,D,q,w,f,x,h,e4,F,L,c9,c,K,a8,O,d3,E,b1,a3,trivial⟩};{exact FQ.f16 frk19 19 ⟨hc,D,w,f,z,h,c8,e4,F,c9,K.1,K.2,O,d3,E,trivial⟩};{rcases a6 with a6|a6;{exact FQ.f15 frk1 28 ⟨hc,D,q,w,f,z,h,F,c9,a6,O,d3,E,b1,trivial⟩};{exact FQ.f20 frk21 13 ⟨hc,Q,D,q,y,f,x,a7,c8,F,L,b2,c,a6,K.1,K.2,a8,O,d3,E,b1,a3,trivial⟩}}};{exact FQ.f17 frk22 25 ⟨hc,q,M,w,y,f,z,h,a7,F,N,c5,O,d0,d3,E,b1,a3,trivial⟩}};{exact FQ.f17 frk22 26 ⟨hc,D,q,y,f,z,x,h,a7,c8,e4,F,c5,c,O,d3,E,b1,trivial⟩}};{rcases a6 with a6|a6;{rcases c with c|c|c;{exact FQ.f17 frk22 27 ⟨hc,A,D,q,w,f,x,h,F,L,e0,c,a6,O,a4,d0,d3,E,trivial⟩};{exact FQ.f19 frk23 20 ⟨hc,A,Q,D,q,w,f,x,h,F,L,e0,c,a6,a8,O,a4,d0,d3,E,trivial⟩};{exact FQ.f18 frk20 29 ⟨hc,A,Q,D,q,w,f,b9,x,L,b2,c,a6,a8,O,a4,d0,d3,trivial⟩}};{exact FQ.f19 frk23 21 ⟨hc,A,Q,D,q,b6,w,e1,f,z,F,L,b2,a6,a8,O,a4,d0,d3,E,trivial⟩}}}}}
      {rcases h7 with h7|h7;{exact FQ.f15 frk1 29 ⟨hc,A,p,d4,d5,w,y,f,z,h,a7,f1,a8,O,d0,h7,trivial⟩};{rcases n with n|n|n;{exact FQ.f16 frk19 20 ⟨hc,A,p,q,d5,w,y,f,z,h,F,a8,n,O,E,h7,trivial⟩};{exact FQ.f18 frk20 30 ⟨hc,A,p,D,q,w,y,f,z,h,a7,F,L,a8,n,O,a4,E,h7,trivial⟩};{rcases j with j|j|j;{rcases B with B|B;{exact FQ.f16 frk19 21 ⟨hc,p,q,w,y,f,z,h,a7,f1,c8,e4,j,a8,n,B,O,trivial⟩};{exact FQ.f17 frk22 28 ⟨hc,I,p,q,w,f,z,h,a7,e4,F,j,a8,n,B,O,E,trivial⟩}};{exact FQ.f5 frk13 8 ⟨p,d5,w,j,a8,trivial⟩};{rcases c with c|c|c;{exact FQ.f17 frk22 29 ⟨hc,A,p,q,b6,S,w,f,x,h,a7,c,j,a8,n,u,d0,trivial⟩};{rcases B with B|B;{exact FQ.f19 frk23 22 ⟨hc,A,p,Q,D,q,M,w,e1,f,x,h,a7,L,c,j,n,B,O,a4,trivial⟩};{exact FQ.f17 frk22 30 ⟨hc,A,p,Q,q,d5,w,f,x,h,a7,c,j,a8,n,B,O,trivial⟩}};{exact FQ.f17 frk22 31 ⟨hc,A,p,Q,S,d4,w,e1,f,x,h,a7,c,j,a8,n,O,h7,trivial⟩}}}}}
    ·exact FQ.f17 frk24 0 ⟨hc,A,D,d5,w,b7,y,f,h,a7,f1,F,L,c5,O,u,a4,E,trivial⟩
    ·rcases a8 with a8|a8
     {rcases n with n|n|n;{exact FQ.f16 frk19 22 ⟨hc,A,D,q,S,w,b7,y,f,z,h,L,r,n,O,a4,trivial⟩};{exact FQ.f17 frk24 1 ⟨hc,A,p,Q,D,q,w,f,z,h,a7,L,r,a8,n,O,a4,trivial⟩};{rcases c with c|c|c;{rcases K with K|K|K;{exact FQ.f16 frk19 23 ⟨hc,A,p,q,b6,S,w,f,z,x,h,c,K,n,O,u,trivial⟩};{exact FQ.f17 frk24 2 ⟨hc,A,D,b6,S,w,f,z,x,h,L,c,K.1,K.2,n,O,u,a4,trivial⟩};{exact FQ.f17 frk24 3 ⟨hc,A,D,q,S,w,f,z,x,h,L,c,K.1,K.2,n,O,u,a4,trivial⟩}};{rcases a2 with a2|a2;{exact FQ.f19 frk23 23 ⟨hc,A,Q,q,b6,w,f,z,x,h,L,r,c,a8,n,O,a4,a2,trivial⟩};{exact FQ.f18 frk20 31 ⟨hc,A,Q,D,q,b6,M,f,z,x,h,r,c,a8,n,O,a2,trivial⟩}};{exact FQ.f18 frk25 0 ⟨hc,A,Q,D,S,d4,w,y,f,x,h,f1,e4,L,r,c,a8,O,a4,trivial⟩}}}
     ·rcases G with G|G|G
      ·exact FQ.f15 frk1 30 ⟨hc,A,p,Q,q,d5,w,y,f,z,h,r,a8,G,O,trivial⟩
      ·rcases a3 with a3|a3
       ·rcases j with j|j|j
        ·rcases a2 with a2|a2
         ·rcases b8 with b8|b8
          {rcases e8 with e8|e8;{exact FQ.f17 frk24 4 ⟨hc,p,Q,q,S,w,f,z,h,F,N,d8,r,j,E,a2,b8,e8,trivial⟩};{rcases n with n|n|n;{exact FQ.f15 frk1 31 ⟨hc,I,q,S,w,f,z,h,L,j,n,u,a2,b8,a3,trivial⟩};{exact FQ.f15 frk26 0 ⟨hc,I,q,S,w,f,z,h,L,j,n,u,a2,b8,a3,trivial⟩};{exact FQ.f16 frk19 24 ⟨hc,I,q,b6,S,w,f,h,L,r,j,n,a2,b8,e8,a3,trivial⟩}}}
          ·rcases c1 with c1|c1
           ·rcases c2 with c2|c2
            ·rcases c with c|c|c
             ·exact FQ.f17 frk24 5 ⟨hc,S,w,f,x,h,f1,F,L,c,j,G,O,u,E,a2,b8,a3,trivial⟩
             ·rcases e5 with e5|e5
              ·exact FQ.f18 frk25 1 ⟨hc,I,Q,q,S,w,f,x,h,L,c,j,G,u,a2,e5,c1,c2,trivial⟩
              ·rcases b5 with b5|b5
               ·exact FQ.f18 frk25 2 ⟨hc,Q,q,S,w,f,x,f1,e4,L,c5,c,j,O,u,b5,a2,a3,c2,trivial⟩
               ·rcases d7 with d7|d7
                ·rcases h1 with h1|h1
                 ·rcases c3 with c3|c3
                  {rcases b3 with b3|b3;{exact FQ.f11 frk15 1 ⟨p,a0,z,x,N,c,O,d7,c3,b3,e5,c2,trivial⟩};{rcases c6 with c6|c6;{rcases b2 with b2|b2;{exact FQ.f16 frk19 25 ⟨hc,I,q,w,f,z,h,F,L,b2,j,u,b5,b3,E,a2,a3,trivial⟩};{rcases g9 with g9|g9;{rcases B with B|B;{rcases a6 with a6|a6;{exact FQ.f17 frk24 6 ⟨hc,p,w,f,z,F,L,b2,a6,j,u,g9,c3,E,a2,e5,a3,trivial⟩};{exact FQ.f18 frk25 3 ⟨hc,I,d1,w,f,L,r,b2,a6,j,B,g9,c3,b3,a2,c6,a3,c2,trivial⟩}};{rcases a6 with a6|a6;{exact FQ.f17 frk24 7 ⟨hc,p,w,f,z,F,L,b2,a6,j,u,g9,c3,E,a2,e5,a3,trivial⟩};{exact FQ.f19 frk23 24 ⟨hc,I,d1,w,f,F,L,r,b2,a6,j,B,g9,c3,b3,E,a2,c6,a3,c2,trivial⟩}}};{exact FQ.f19 frk23 25 ⟨hc,I,q,w,c0,L,r,b2,c,j,G,g9,c3,b3,E,a2,c6,h1,a3,c2,trivial⟩}}};{exact FQ.f19 frk23 26 ⟨hc,p,q,M,w,f,z,x,h,F,N,d8,c,j,c3,E,a2,c6,e5,c2,trivial⟩}}}
                  {rcases P with P|P;{exact FQ.f18 frk25 4 ⟨hc,I,Q,q,w,f,x,h,L,c,j,G,O,u,a2,b8,P,a3,trivial⟩};{rcases K with K|K|K;{exact FQ.f1 frk4 26 ⟨K,c3,trivial⟩};{rcases V with V|V;{exact FQ.f20 frk21 14 ⟨hc,w,f,x,h,F,L,r,c,V,K.1,K.2,j,G,u,c3,E,a2,b8,c2,trivial⟩};{exact FQ.f13 frk8 3 ⟨f,h,F,c,V.1,V.2,K.1,K.2,G,c3,E,trivial⟩}};{rcases o6 with o6|o6;{exact FQ.f20 frk21 15 ⟨hc,I,Q,w,x,a7,c0,L,c9,c,K.1,K.2,j,u,b5,a2,e5,h1,c2,o6,trivial⟩};{rcases a9 with a9|a9;{rcases b3 with b3|b3;{exact FQ.f11 frk15 2 ⟨Q,a0,z,x,N,c,O,d7,a9,b3,e5,c2,trivial⟩};{rcases c6 with c6|c6;{rcases n with n|n|n;{exact FQ.f18 frk25 5 ⟨hc,I,w,y,f,z,h,F,L,j,n,u,b5,c3,b3,E,a2,b8,P,trivial⟩};{exact FQ.f18 frk25 6 ⟨hc,a0,M,y,f,z,h,F,N,j,n,u,b5,d7,a9,c3,E,P,o6,trivial⟩};{exact FQ.f19 frk23 27 ⟨hc,I,q,w,y,f,h,L,r,K.1,K.2,j,n,c3,b3,E,a2,c6,P,h1,trivial⟩}};{exact FQ.f19 frk23 28 ⟨hc,Q,q,M,w,f,z,x,h,F,N,d8,c,j,a9,E,a2,c6,e5,c2,trivial⟩}}};{exact FQ.f19 frk23 29 ⟨hc,Q,q,S,w,f,x,h,L,r,c,j,G,a9,E,a2,h1,a3,c2,trivial⟩}}}}}
                 ·exact FQ.f19 frk23 30 ⟨hc,Q,M,f,x,h,c8,F,L,c5,c,j,O,u,b5,d7,a2,h1,a3,c2,trivial⟩
                {rcases n with n|n|n;{exact FQ.f15 frk26 1 ⟨hc,I,q,S,f,z,h,L,j,n,O,u,d7,a2,a3,trivial⟩};{exact FQ.f17 frk24 8 ⟨hc,I,y,f,z,h,a7,F,L,j,n,O,u,b5,d7,E,a2,a3,trivial⟩};{rcases B with B|B;{exact FQ.f19 frk23 31 ⟨hc,I,Q,d5,e1,f,x,h,a7,L,r,c,j,n,B,b5,d7,a2,a3,c2,trivial⟩};{exact FQ.f19 frk27 0 ⟨hc,I,Q,q,d5,f,x,h,a7,L,r,c,j,n,B,d7,a2,a3,c2,trivial⟩}}}
             ·exact FQ.f17 frk24 9 ⟨hc,S,d4,y,f,x,h,f1,c8,L,c,j,G,O,u,a2,b8,a3,trivial⟩
            ·rcases e8 with e8|e8
             {rcases j4 with j4|j4;{rcases f0 with f0|f0;{rcases c with c|c|c;{exact FQ.f16 frk19 26 ⟨hc,q,S,w,f,x,h,L,c,j,G,O,u,a4,a2,b8,trivial⟩};{exact FQ.f18 frk25 7 ⟨hc,Q,q,M,w,f,z,x,h,F,e0,c9,c,j,E,a2,e8,c1,f0,trivial⟩};{exact FQ.f18 frk25 8 ⟨hc,p,S,d4,y,f,x,h,a7,f1,c8,L,e0,c,j,a2,e8,a3,c2,trivial⟩}};{rcases a9 with a9|a9;{rcases V with V|V;{rcases a6 with a6|a6;{exact FQ.f18 frk25 9 ⟨hc,p,a0,q,w,y,f,z,F,N,c9,r,a6,j,a9,E,e8,j4,f0,trivial⟩};{exact FQ.f19 frk27 1 ⟨hc,p,a0,q,w,y,f,z,F,N,e0,r,a6,V,j,a9,E,e8,j4,f0,trivial⟩}};{rcases B with B|B;{exact FQ.f16 frk19 27 ⟨hc,w,y,f,z,f1,c8,c9,c5,r,V.1,V.2,j,B,a9,a2,e8,trivial⟩};{exact FQ.f17 frk24 10 ⟨hc,I,p,q,S,w,y,f,z,c9,c5,r,V.1,V.2,j,B,a2,e8,trivial⟩}}};{rcases b4 with b4|b4;{rcases B with B|B;{exact FQ.f17 frk24 11 ⟨hc,p,Q,q,S,w,e1,y,z,h,a7,e0,r,j,B,b4,a2,e8,trivial⟩};{exact FQ.f19 frk27 2 ⟨hc,p,S,w,z,h,F,N,c9,r,j,B,b4,a9,E,a2,e8,j4,f0,trivial⟩}};{rcases a1 with a1|a1;{exact FQ.f18 frk25 10 ⟨hc,p,Q,q,M,f,z,h,F,L,d8,r,a1,j,a2,b8,j4,c1,f0,trivial⟩};{exact FQ.f17 frk24 12 ⟨hc,p,Q,q,S,w,e1,y,f,z,h,e0,c5,r,a1,j,b4,a2,trivial⟩}}}}};{exact FQ.f16 frk19 28 ⟨hc,I,q,S,w,f,z,h,F,L,e0,r,j,E,a2,j4,c1,trivial⟩}}
             {rcases o0 with o0|o0;{exact FQ.f2 frk7 16 ⟨I,f1,o0,trivial⟩};{rcases e9 with e9|e9;{rcases B with B|B;{exact FQ.f18 frk25 11 ⟨hc,I,p,d1,e1,f,h,c8,L,d8,r,j,B,a2,b8,e8,e9,a3,c2,trivial⟩};{exact FQ.f19 frk27 3 ⟨hc,I,p,d1,w,f,h,F,L,d8,r,j,B,E,a2,b8,e8,e9,c1,c2,trivial⟩}};{rcases n with n|n|n;{exact FQ.f18 frk25 12 ⟨hc,I,p,S,w,y,f,z,h,f1,F,L,j,n,u,E,a2,b8,c2,trivial⟩};{exact FQ.f16 frk19 29 ⟨hc,p,d4,w,y,f,z,h,f1,F,j,n,u,E,c2,trivial⟩};{exact FQ.f17 frk24 13 ⟨hc,I,p,S,w,e1,y,h,a7,F,r,j,n,E,e8,e9,o0,c2,trivial⟩}}}}
           {rcases U with U|U|U;{exact FQ.f16 frk19 30 ⟨hc,I,q,S,w,f,h,F,L,d8,j,u,E,a2,b8,c1,U,trivial⟩};{rcases i5 with i5|i5;{rcases i2 with i2|i2;{exact FQ.f16 frk19 31 ⟨hc,I,q,S,w,f,z,h,F,L,c5,j,E,a2,i2,i5,U,trivial⟩};{rcases b3 with b3|b3;{exact FQ.f17 frk24 14 ⟨hc,p,Q,a0,q,f,z,h,F,N,c9,r,j,b3,E,c1,i2,U,trivial⟩};{exact FQ.f16 frk28 0 ⟨hc,q,w,f,z,h,F,L,d8,r,j,b3,E,a2,b8,c1,U,trivial⟩}}};{exact FQ.f16 frk28 1 ⟨hc,I,q,S,w,f,z,h,F,L,e0,r,j,E,a2,b8,i5,trivial⟩}};{exact FQ.f16 frk28 2 ⟨hc,I,q,S,w,f,z,h,F,L,c5,j,E,a2,b8,c1,U,trivial⟩}}
         ·rcases V with V|V
          ·rcases n with n|n|n
           ·exact FQ.f15 frk26 2 ⟨hc,I,p,q,S,w,y,f,z,h,j,a8,n,O,u,trivial⟩
           ·exact FQ.f15 frk26 3 ⟨hc,q,w,y,f,z,h,a7,c8,F,j,n,O,u,E,trivial⟩
           ·rcases c with c|c|c
            ·exact FQ.f17 frk24 15 ⟨hc,p,D,q,S,w,y,f,z,h,r,c,j,a8,G,O,a2,trivial⟩
            {rcases b4 with b4|b4;{rcases g7 with g7|g7;{exact FQ.f17 frk24 16 ⟨hc,I,p,D,q,S,w,y,f,z,h,L,j,a8,O,u,g7,trivial⟩};{rcases U with U|U|U;{rcases e8 with e8|e8;{exact FQ.f19 frk27 4 ⟨hc,I,p,D,q,S,w,y,f,x,h,F,c5,c,V,j,b4,E,e8,U,trivial⟩};{rcases j3 with j3|j3;{rcases o1 with o1|o1;{rcases g6 with g6|g6;{exact FQ.f16 frk28 3 ⟨p,y,f,h,F,N,c,V,a8,n,G,b4,a2,g6,j3,o1,U,trivial⟩};{exact FQ.f20 frk21 16 ⟨hc,I,p,D,q,M,f,x,h,F,L,c,V,j,G,b4,u,E,g6,j3,trivial⟩}};{exact FQ.f19 frk27 5 ⟨hc,D,q,M,z,h,F,r,c,V,j,a8,n,G,b4,E,a2,j3,e8,o1,trivial⟩}};{rcases k9 with k9|k9;{rcases P with P|P;{rcases e6 with e6|e6;{rcases d7 with d7|d7;{rcases a5 with a5|a5;{exact FQ.f4 frk12 4 ⟨a8,a5,trivial⟩};{rcases K with K|K|K;{exact FQ.f18 frk25 13 ⟨hc,I,q,f,x,h,N,c,K,j,G,a5,O,u,d7,a2,P,g7,trivial⟩};{rcases g6 with g6|g6;{exact FQ.f19 frk27 6 ⟨hc,D,y,f,h,N,c,K.1,K.2,j,a8,G,a5,u,d7,a2,g6,g7,U,trivial⟩};{exact FQ.f20 frk21 17 ⟨hc,I,Q,D,w,f,x,h,L,c,K.1,K.2,j,G,u,k9,E,g6,P,g7,trivial⟩}};{exact FQ.f4 frk12 5 ⟨K.1,K.2,b4,e6,trivial⟩}}};{exact FQ.f17 frk24 17 ⟨hc,I,p,q,b6,d5,y,f,h,r,j,a8,n,d7,E,j3,e8,trivial⟩}};{exact FQ.f19 frk27 7 ⟨hc,I,q,M,w,y,z,h,N,r,c,j,G,u,k9,E,a2,e6,P,trivial⟩}};{exact FQ.f17 frk24 18 ⟨hc,I,p,q,S,w,y,f,h,F,r,V,j,n,b4,E,e8,P,trivial⟩}};{exact FQ.f20 frk21 18 ⟨hc,I,p,D,q,w,f,x,h,F,L,r,c,V,j,G,b4,u,k9,E,j3,trivial⟩}}}};{exact FQ.f19 frk27 8 ⟨hc,I,p,D,q,S,w,f,z,h,F,c9,r,c,V,j,G,b4,E,U,trivial⟩};{exact FQ.f19 frk27 9 ⟨hc,I,p,D,q,S,w,y,f,x,h,F,c9,c,V,j,O,b4,E,U,trivial⟩}}};{exact FQ.f18 frk25 14 ⟨hc,I,p,q,S,w,f,z,x,h,F,r,c,V,j,n,b4,u,E,trivial⟩}}
            ·exact FQ.f18 frk25 15 ⟨hc,p,D,q,w,y,f,z,x,h,e4,c,V,j,a8,n,O,u,a2,trivial⟩
          ·rcases f9 with f9|f9
           {rcases U with U|U|U;{exact FQ.f16 frk28 4 ⟨hc,D,q,w,y,f,z,h,f1,c8,e4,r,V.1,V.2,j,a2,f9,U,trivial⟩};{rcases b5 with b5|b5;{exact FQ.f3 frk14 5 ⟨D,f1,b5,a2,trivial⟩};{rcases n with n|n|n;{exact FQ.f13 frk8 4 ⟨hc,I,q,S,w,f,z,h,k7,j,n,u,U,trivial⟩};{exact FQ.f16 frk28 5 ⟨hc,I,M,w,e1,y,f,z,h,F,V.1,V.2,j,n,u,b5,E,U,trivial⟩};{rcases e2 with e2|e2;{exact FQ.f2 frk7 17 ⟨f,e2,f9,trivial⟩};{rcases b3 with b3|b3;{rcases B with B|B;{exact FQ.f15 frk26 4 ⟨hc,I,S,y,f,z,h,e4,r,V.1,V.2,j,n,B,b5,b3,U,trivial⟩};{exact FQ.f16 frk28 6 ⟨hc,I,S,f,z,h,r,V.1,V.2,j,n,B,e2,b5,b3,f9,trivial⟩}};{rcases l6 with l6|l6;{rcases B with B|B;{exact FQ.f14 frk16 7 ⟨hc,M,f,z,h,c8,e4,r,j,n,B,b5,l6,U,trivial⟩};{exact FQ.f17 frk24 19 ⟨hc,p,D,f,z,h,c8,r,V.1,V.2,j,n,B,b5,a2,f9,l6,trivial⟩}};{exact FQ.f14 frk16 8 ⟨hc,I,q,w,f,z,h,r,j,n,b3,f9,l6,trivial⟩}}}}}};{exact FQ.f16 frk28 7 ⟨hc,I,D,q,S,w,e1,y,f,z,h,d8,V.1,V.2,j,f9,U,trivial⟩}}
           ·rcases n with n|n|n
            ·exact FQ.f15 frk26 5 ⟨hc,I,p,q,S,w,y,f,z,h,j,a8,n,O,u,trivial⟩
            ·exact FQ.f15 frk26 6 ⟨hc,D,f,z,h,f1,c8,F,r,j,n,O,E,a2,trivial⟩
            ·rcases b4 with b4|b4
             ·rcases n0 with n0|n0
              ·exact FQ.f17 frk24 20 ⟨hc,I,p,q,b6,S,w,y,f,z,F,r,j,a8,n,E,n0,trivial⟩
              ·rcases c with c|c|c
               ·exact FQ.f13 frk8 5 ⟨p,D,S,f,x,h,c,V.1,V.2,a8,n,G,O,n0,a2,trivial⟩
               ·rcases e3 with e3|e3
                ·exact FQ.f7 frk2 8 ⟨p,D,S,d5,y,a8,e3,a2,trivial⟩
                {rcases a5 with a5|a5;{exact FQ.f4 frk12 6 ⟨a8,a5,trivial⟩};{rcases P with P|P;{rcases b8 with b8|b8;{exact FQ.f20 frk21 19 ⟨hc,I,q,w,f,x,h,F,N,r,c,V.1,V.2,j,G,a5,b4,e3,E,a2,b8,P,trivial⟩};{exact FQ.f20 frk21 20 ⟨hc,I,D,q,x,h,F,L,c,V.1,V.2,j,G,a5,O,b4,u,E,b8,f9,P,a3,trivial⟩}};{rcases j7 with j7|j7;{rcases B with B|B;{exact FQ.f18 frk25 16 ⟨hc,I,w,y,z,h,a7,f1,e4,r,c,V.1,V.2,j,G,B,a5,b4,a2,j7,trivial⟩};{exact FQ.f19 frk27 10 ⟨hc,I,q,w,z,h,f1,e4,F,r,c,V.1,V.2,j,G,B,a5,b4,E,a2,j7,trivial⟩}};{rcases U with U|U|U;{rcases m1 with m1|m1;{rcases c1 with c1|c1;{rcases c2 with c2|c2;{rcases g4 with g4|g4;{exact FQ.f13 frk8 6 ⟨x,h,F,c,V.1,V.2,G,O,b4,E,c1,g4,c2,trivial⟩};{rcases e5 with e5|e5;{exact FQ.f20 frk21 21 ⟨hc,I,D,q,w,f,h,F,L,r,c,V.1,V.2,j,n,G,E,e5,c1,g4,c2,U,trivial⟩};{rcases B with B|B;{exact FQ.f18 frk25 17 ⟨hc,I,D,d1,z,h,c,V.1,V.2,j,G,B,a5,O,b4,u,P,j7,trivial⟩};{rcases d9 with d9|d9;{exact FQ.f13 frk8 7 ⟨I,p,D,z,x,N,c,V.1,V.2,B,O,d9,e5,P,j7,trivial⟩};{rcases j0 with j0|j0;{exact FQ.f18 frk25 18 ⟨hc,I,d1,y,h,F,c,V.1,V.2,j,G,a5,b4,u,d9,E,c2,U,j0,trivial⟩};{exact FQ.f16 frk28 8 ⟨I,p,d1,y,h,F,N,V.1,V.2,n,B,b4,E,a2,e5,P,U,j0,trivial⟩}}}}}};{exact FQ.f12 frk29 0 ⟨I,p,S,e1,h,F,V.1,V.2,n,b4,E,c2,U,trivial⟩}};{rcases h3 with h3|h3;{rcases B with B|B;{exact FQ.f8 frk17 2 ⟨I,p,d1,V.1,V.2,B,h3,P,trivial⟩};{exact FQ.f13 frk8 8 ⟨I,p,d1,S,f,h,F,V.1,V.2,n,B,h3,E,P,U,trivial⟩}};{exact FQ.f18 frk25 19 ⟨hc,I,p,w,z,h,F,r,c,V.1,V.2,j,n,G,b4,h3,m1,c1,U,trivial⟩}}};{exact FQ.f14 frk16 9 ⟨I,p,D,q,S,h,F,V.1,V.2,n,b4,m1,E,P,j7,U,trivial⟩}};{exact FQ.f19 frk27 11 ⟨hc,I,p,D,q,b6,S,w,z,x,h,F,c9,r,c,V.1,V.2,j,b4,E,U,trivial⟩};{exact FQ.f19 frk27 12 ⟨hc,I,p,D,q,S,w,f,z,x,h,F,c9,c,V.1,V.2,j,O,b4,E,U,trivial⟩}}}}}
               ·exact FQ.f18 frk25 20 ⟨hc,p,D,S,d4,y,x,h,f1,c8,c,V.1,V.2,j,a8,G,O,b4,u,a2,trivial⟩
             ·exact FQ.f16 frk28 9 ⟨hc,I,D,q,w,y,z,h,a7,c9,r,V.1,V.2,j,b4,f9,trivial⟩
        ·exact FQ.f4 frk12 7 ⟨p,S,j,a8,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f18 frk25 21 ⟨hc,A,p,D,q,S,w,f,x,h,L,r,c,j,a8,G,O,a3,trivial⟩
         ·rcases n with n|n|n
          ·exact FQ.f18 frk25 22 ⟨hc,A,p,D,q,S,w,f,x,h,L,r,c,j,a8,n,O,a3,trivial⟩
          ·exact FQ.f18 frk25 23 ⟨hc,A,p,D,q,S,w,f,x,h,a7,L,c,j,n,O,u,a3,trivial⟩
          ·rcases b2 with b2|b2
           ·exact FQ.f18 frk25 24 ⟨hc,A,p,D,q,S,w,f,x,h,L,r,b2,c,j,a8,O,a3,trivial⟩
           ·rcases c4 with c4|c4|c4
            {rcases V with V|V;{exact FQ.f18 frk25 25 ⟨hc,I,p,q,S,w,f,x,h,F,r,c,V,j,n,G,c4,u,E,trivial⟩};{rcases P with P|P;{exact FQ.f16 frk28 10 ⟨hc,I,Q,q,M,f,x,h,c,j,G,c4,O,u,P,trivial⟩};{rcases f9 with f9|f9;{exact FQ.f18 frk25 26 ⟨hc,I,p,D,q,w,f,x,h,a7,c9,r,c,V.1,V.2,j,c4,f9,trivial⟩};{rcases a6 with a6|a6;{exact FQ.f17 frk24 21 ⟨hc,I,p,q,S,w,f,x,F,r,c,a6,j,G,c4,E,P,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk24 22 ⟨hc,I,p,x,f1,c8,r,b2,c,a6,V.1,V.2,j,B,c4,u,f9,trivial⟩};{exact FQ.f17 frk24 23 ⟨hc,I,p,q,S,w,x,r,b2,c,a6,j,B,c4,u,f9,trivial⟩}}}}}}
            ·exact FQ.f4 frk12 8 ⟨p,a8,c4,trivial⟩
            ·rcases a6 with a6|a6
             {rcases K with K|K|K;{exact FQ.f17 frk24 24 ⟨hc,A,p,q,S,w,f,x,h,F,r,c,a6,K,j,G,u,E,trivial⟩};{exact FQ.f20 frk21 22 ⟨hc,A,p,D,S,w,f,x,h,F,L,r,c,a6,K.1,K.2,j,G,u,E,a3,trivial⟩};{exact FQ.f20 frk21 23 ⟨hc,A,p,D,q,S,w,f,x,h,F,L,r,c,a6,K.1,K.2,j,n,u,E,a3,trivial⟩}}
             {rcases P with P|P;{rcases K with K|K|K;{exact FQ.f17 frk24 25 ⟨hc,A,p,q,b6,M,f,x,b2,c,a6,K,j,O,u,P,trivial⟩};{exact FQ.f19 frk27 13 ⟨hc,A,Q,D,M,w,f,x,h,L,c,K.1,K.2,j,G,O,u,P,a3,trivial⟩};{exact FQ.f19 frk27 14 ⟨hc,A,Q,D,q,M,w,f,x,L,b2,c,a6,K.1,K.2,j,O,u,P,a3,trivial⟩}};{rcases k5 with k5|k5;{exact FQ.f17 frk24 26 ⟨hc,A,p,q,d4,w,e1,f,x,a7,f1,r,b2,c,a6,c4,u,k5,trivial⟩};{rcases V with V|V;{rcases K with K|K|K;{exact FQ.f18 frk25 27 ⟨hc,A,p,q,b6,S,w,f,x,F,r,b2,c,a6,V,K,j,E,P,trivial⟩};{exact FQ.f20 frk21 24 ⟨hc,A,p,D,w,f,x,h,F,L,r,c,V,K.1,K.2,j,G,c4,E,P,a3,trivial⟩};{exact FQ.f20 frk21 25 ⟨hc,A,p,D,q,w,f,x,F,L,r,b2,c,a6,V,K.1,K.2,j,c4,E,P,a3,trivial⟩}};{rcases c2 with c2|c2;{rcases b4 with b4|b4;{rcases B with B|B;{exact FQ.f19 frk27 15 ⟨hc,A,p,D,M,w,x,h,L,c,V.1,V.2,j,G,B,O,b4,u,a3,c2,trivial⟩};{exact FQ.f18 frk25 28 ⟨hc,A,p,w,x,h,F,r,c,V.1,V.2,j,G,B,c4,b4,E,P,trivial⟩}};{exact FQ.f19 frk27 16 ⟨hc,A,Q,D,q,M,w,f,x,h,L,r,c,V.1,V.2,j,n,b4,k5,a3,c2,trivial⟩}};{rcases e2 with e2|e2;{rcases B with B|B;{exact FQ.f9 frk0 3 ⟨p0,A,p,d1,V.1,V.2,B,e2,c2,trivial⟩};{exact FQ.f18 frk25 29 ⟨hc,A,p,w,f,x,h,F,r,c,V.1,V.2,j,G,B,e2,c4,E,c2,trivial⟩}};{rcases U with U|U|U;{exact FQ.f17 frk24 27 ⟨hc,A,p,a0,D,d1,M,w,f,h,a7,r,V.1,V.2,j,n,e2,c2,U,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk24 28 ⟨hc,A,p,d1,M,f,x,h,r,c,V.1,V.2,j,n,B,c4,k5,U,trivial⟩};{exact FQ.f18 frk25 30 ⟨hc,A,p,a0,D,q,w,f,x,r,b2,c,a6,V.1,V.2,j,B,c4,k5,U,trivial⟩}};{exact FQ.f19 frk27 17 ⟨hc,A,Q,D,q,M,w,f,x,h,L,e0,c,a6,V.1,V.2,j,e2,c4,a3,U,trivial⟩}}}}}}}
         ·exact FQ.f18 frk25 31 ⟨hc,A,p,D,S,d4,w,f,x,h,f1,L,r,c,j,a8,G,O,a3,trivial⟩
       ·rcases h7 with h7|h7
        ·exact FQ.f17 frk24 29 ⟨hc,A,p,D,S,d4,w,y,f,z,h,f1,L,a8,O,u,a4,h7,trivial⟩
        ·rcases j with j|j|j
         ·rcases V with V|V
          {rcases n with n|n|n;{exact FQ.f15 frk26 7 ⟨hc,I,p,q,S,w,y,f,z,h,j,a8,n,O,u,trivial⟩};{exact FQ.f16 frk28 11 ⟨hc,a0,q,M,w,y,f,z,h,a7,N,j,n,O,u,a3,trivial⟩};{rcases c with c|c|c;{exact FQ.f16 frk28 12 ⟨hc,I,p,q,S,w,y,f,x,h,c,j,a8,G,O,u,trivial⟩};{rcases d9 with d9|d9;{exact FQ.f19 frk27 18 ⟨hc,p,a0,q,S,w,y,f,x,h,N,r,c,V,j,a8,n,O,d9,a3,trivial⟩};{rcases b4 with b4|b4;{rcases h0 with h0|h0;{exact FQ.f19 frk27 19 ⟨hc,p,a0,q,w,y,f,x,h,N,r,c,j,a8,G,E,h0,a3,trivial⟩};{rcases n1 with n1|n1;{exact FQ.f14 frk16 10 ⟨p,D,y,h,F,L,c,V,a8,G,b4,n1,h0,a3,trivial⟩};{rcases a9 with a9|a9;{rcases a5 with a5|a5;{exact FQ.f4 frk12 9 ⟨a8,a5,trivial⟩};{rcases i6 with i6|i6;{exact FQ.f20 frk21 26 ⟨hc,I,p,a0,q,z,h,F,N,c,V,j,a8,G,a5,O,b4,u,i6,E,a3,trivial⟩};{exact FQ.f19 frk27 20 ⟨hc,a0,b6,f,z,h,F,N,r,j,a8,n,a5,a9,i6,E,a3,trivial⟩}}};{exact FQ.f20 frk21 27 ⟨hc,p,D,q,w,f,x,h,F,L,r,c,V,j,G,b4,a9,E,n1,h0,trivial⟩}}}};{exact FQ.f20 frk21 28 ⟨hc,p,a0,q,M,w,f,z,x,h,F,N,r,c,V,j,n,b4,d9,E,a3,trivial⟩}}};{exact FQ.f19 frk27 21 ⟨hc,p,S,d4,w,y,f,x,h,N,d8,c,V,j,a8,n,O,u,h7,a3,trivial⟩}}}
          {rcases n with n|n|n;{exact FQ.f13 frk8 9 ⟨hc,I,q,S,w,f,z,h,k7,j,n,O,u,trivial⟩};{exact FQ.f16 frk28 13 ⟨hc,q,w,e1,y,f,z,h,c8,F,V.1,V.2,j,n,O,u,E,trivial⟩};{rcases b4 with b4|b4;{rcases c with c|c|c;{exact FQ.f16 frk28 14 ⟨hc,I,p,q,S,w,y,f,x,h,c,j,a8,G,O,u,trivial⟩};{rcases e8 with e8|e8;{exact FQ.f19 frk27 22 ⟨hc,p,Q,a0,q,M,y,f,x,h,F,N,d8,c5,r,c,j,E,e8,a3,trivial⟩};{rcases n2 with n2|n2;{exact FQ.f18 frk30 0 ⟨p,a0,q,y,h,F,N,r,c,V.1,V.2,a8,n,G,b4,E,n2,e8,a3,trivial⟩};{rcases a5 with a5|a5;{exact FQ.f4 frk12 10 ⟨a8,a5,trivial⟩};{rcases d6 with d6|d6;{rcases B with B|B;{exact FQ.f20 frk21 29 ⟨hc,a0,e1,y,z,h,F,N,d8,c,V.1,V.2,j,G,B,a5,b4,u,E,a3,trivial⟩};{exact FQ.f19 frk27 23 ⟨hc,p,a0,D,y,z,h,N,c,j,G,B,a5,b4,u,d6,a3,trivial⟩}};{exact FQ.f20 frk21 30 ⟨hc,p,a0,y,f,z,h,F,N,r,c,V.1,V.2,j,G,a5,b4,u,d6,E,n2,a3,trivial⟩}}}}};{exact FQ.f16 frk28 15 ⟨hc,d4,w,y,z,x,h,c,V.1,V.2,j,n,O,b4,u,trivial⟩}};{exact FQ.f18 frk30 1 ⟨hc,p,Q,a0,q,d4,M,y,f,z,h,N,c5,r,V.1,V.2,j,n,b4,a3,trivial⟩}}}
         ·exact FQ.f4 frk12 11 ⟨p,S,j,a8,trivial⟩
         {rcases c with c|c|c;{exact FQ.f18 frk30 2 ⟨hc,A,p,D,q,S,w,f,x,h,L,c,j,a8,G,O,u,a4,trivial⟩};{rcases n with n|n|n;{exact FQ.f19 frk27 24 ⟨hc,A,p,D,q,S,w,f,x,h,F,L,c,j,a8,n,u,a4,E,h7,trivial⟩};{exact FQ.f17 frk24 30 ⟨hc,A,p,Q,q,d4,w,f,x,h,F,c,j,n,O,u,E,trivial⟩};{rcases b4 with b4|b4;{rcases c4 with c4|c4|c4;{rcases B with B|B;{exact FQ.f19 frk27 25 ⟨hc,p,a0,M,w,e1,x,h,N,c5,r,c,j,G,B,c4,b4,u,a3,trivial⟩};{exact FQ.f19 frk27 26 ⟨hc,p,a0,q,M,w,f,x,h,N,r,c,j,G,B,c4,b4,u,a3,trivial⟩}};{exact FQ.f4 frk12 12 ⟨p,a8,c4,trivial⟩};{rcases V with V|V;{rcases K with K|K|K;{exact FQ.f20 frk21 31 ⟨hc,A,p,a0,q,M,f,x,h,F,N,c,V,K,j,n,G,u,E,a3,trivial⟩};{rcases i3 with i3|i3;{exact FQ.f17 frk24 31 ⟨hc,A,p,M,w,f,x,h,F,r,c,j,G,c4,i3,E,trivial⟩};{exact FQ.f20 frk31 0 ⟨hc,A,p,a0,M,f,x,h,F,N,c,V,K.1,K.2,j,a8,G,u,i3,E,a3,trivial⟩}};{exact FQ.f18 frk30 3 ⟨hc,A,p,q,M,w,x,h,F,r,c,V,K.1,K.2,j,G,c4,b4,u,E,trivial⟩}};{rcases B with B|B;{exact FQ.f20 frk31 1 ⟨hc,A,p,a0,M,e1,x,h,F,N,c,V.1,V.2,j,G,B,b4,u,E,a3,trivial⟩};{exact FQ.f20 frk31 2 ⟨hc,A,p,a0,M,x,h,F,N,r,c,V.1,V.2,j,a8,G,B,b4,E,a3,trivial⟩}}}};{exact FQ.f19 frk27 27 ⟨hc,A,p,Q,a0,q,M,f,x,h,a7,N,r,c,j,n,b4,a3,trivial⟩}}};{exact FQ.f16 frk28 16 ⟨hc,A,p,Q,q,d4,w,f,x,h,c,j,a8,G,O,u,h7,trivial⟩}}
      ·rcases j with j|j|j
       ·rcases P with P|P
        ·rcases c with c|c|c
         ·exact FQ.f16 frk28 17 ⟨hc,I,p,q,S,w,y,f,x,h,c,j,a8,G,O,u,trivial⟩
         ·rcases a5 with a5|a5
          ·exact FQ.f4 frk12 13 ⟨a8,a5,trivial⟩
          ·rcases a3 with a3|a3
           ·rcases a2 with a2|a2
            ·exact FQ.f18 frk30 4 ⟨hc,I,Q,q,S,w,f,x,h,L,r,c,j,G,O,a2,P,a3,trivial⟩
            ·rcases d9 with d9|d9
             {rcases K with K|K|K;{exact FQ.f16 frk28 18 ⟨hc,I,q,w,f,z,x,h,e4,c,K,j,a5,O,u,d9,P,trivial⟩};{exact FQ.f7 frk2 9 ⟨p,S,e1,K.1,K.2,a8,d9,trivial⟩};{rcases n with n|n|n;{exact FQ.f15 frk26 8 ⟨hc,I,q,S,f,z,h,j,a8,n,a5,O,u,trivial⟩};{exact FQ.f17 frk32 0 ⟨hc,Q,q,f,z,x,h,c8,F,c,j,n,O,u,E,P,trivial⟩};{rcases V with V|V;{exact FQ.f18 frk30 5 ⟨hc,D,q,S,w,f,z,x,h,c,V,K.1,K.2,j,n,a5,O,u,d9,a2,trivial⟩};{exact FQ.f17 frk32 1 ⟨hc,I,Q,q,f,z,x,h,c,V.1,V.2,j,n,a5,O,u,d9,P,trivial⟩}}}}
             ·rcases k3 with k3|k3
              ·exact FQ.f16 frk28 19 ⟨hc,D,q,S,f,z,h,j,a8,G,a5,O,u,a2,k3,trivial⟩
              ·rcases g4 with g4|g4
               ·exact FQ.f16 frk28 20 ⟨hc,I,Q,q,w,f,x,h,c,j,G,O,u,k3,P,g4,trivial⟩
               ·rcases g8 with g8|g8
                ·exact FQ.f5 frk13 9 ⟨I,D,L,k3,g4,g8,trivial⟩
                ·rcases b3 with b3|b3
                 {rcases l8 with l8|l8;{rcases h1 with h1|h1;{rcases c1 with c1|c1;{rcases e5 with e5|e5;{exact FQ.f19 frk27 28 ⟨hc,I,Q,D,f,x,h,F,L,c,j,G,u,b3,E,e5,c1,P,g8,l8,trivial⟩};{rcases o7 with o7|o7;{exact FQ.f19 frk27 29 ⟨hc,I,D,q,f,x,h,L,r,c,j,G,O,b3,E,P,h1,a3,o7,trivial⟩};{exact FQ.f17 frk32 2 ⟨hc,Q,D,q,y,f,z,h,N,r,j,a8,G,b3,a2,e5,o7,trivial⟩}}};{rcases U with U|U|U;{exact FQ.f15 frk26 9 ⟨hc,I,q,f,z,h,N,j,G,u,b3,a2,c1,g8,U,trivial⟩};{exact FQ.f16 frk28 21 ⟨hc,I,Q,q,y,f,x,h,r,c,j,G,b3,P,U,trivial⟩};{exact FQ.f17 frk32 3 ⟨hc,I,q,y,f,x,h,c,j,G,b3,c1,P,g4,a3,g8,U,trivial⟩}}};{rcases n4 with n4|n4;{exact FQ.f19 frk27 30 ⟨hc,I,Q,D,f,z,x,h,F,L,c5,c,j,O,u,b3,n4,P,a3,l8,trivial⟩};{rcases K with K|K|K;{exact FQ.f19 frk27 31 ⟨hc,I,D,q,f,x,h,F,L,c5,c,K,j,O,u,b3,n4,P,h1,a3,trivial⟩};{rcases V with V|V;{exact FQ.f20 frk31 3 ⟨hc,p,D,d1,f,z,x,h,F,L,r,c,V,K.1,K.2,j,a8,G,a4,b3,E,h1,trivial⟩};{exact FQ.f20 frk31 4 ⟨hc,I,Q,D,d1,f,x,h,F,L,c,V.1,V.2,K.1,K.2,j,G,O,u,b3,P,h1,a3,trivial⟩}};{rcases a6 with a6|a6;{exact FQ.f18 frk30 6 ⟨hc,D,q,f,z,e4,F,a6,j,a8,a5,u,b3,E,a2,k3,h1,a3,trivial⟩};{exact FQ.f20 frk31 5 ⟨hc,I,Q,D,f,x,F,L,c9,r,c,a6,K.1,K.2,j,O,b3,d9,P,h1,a3,trivial⟩}}}}};{exact FQ.f18 frk30 7 ⟨hc,I,Q,D,q,f,x,h,L,r,c,j,G,O,b3,d9,P,g8,l8,trivial⟩}}
                 {rcases K with K|K|K;{exact FQ.f16 frk28 22 ⟨hc,I,q,f,x,h,r,c,K,j,G,a5,O,b3,P,trivial⟩};{rcases o8 with o8|o8;{exact FQ.f19 frk33 0 ⟨hc,I,M,e1,f,x,h,N,d8,c,K.1,K.2,j,a8,a5,O,u,a2,g8,o8,trivial⟩};{rcases B with B|B;{exact FQ.f19 frk33 1 ⟨hc,I,D,d1,y,f,x,h,N,c9,r,c,K.1,K.2,j,a8,B,a5,b3,g8,o8,trivial⟩};{rcases U with U|U|U;{exact FQ.f19 frk33 2 ⟨hc,I,d1,f,x,h,N,c,K.1,K.2,j,a8,G,B,a5,u,b3,a2,g8,U,trivial⟩};{exact FQ.f17 frk32 4 ⟨hc,I,Q,M,y,f,x,h,r,c,K.1,K.2,j,G,P,U,trivial⟩};{exact FQ.f20 frk31 6 ⟨hc,I,f,z,x,h,F,N,d8,c,K.1,K.2,j,a8,B,a5,b3,E,a2,g8,U,trivial⟩}}}};{rcases n with n|n|n;{exact FQ.f16 frk28 23 ⟨hc,I,S,f,z,h,F,r,j,a8,n,a5,b3,d9,E,trivial⟩};{exact FQ.f18 frk30 8 ⟨hc,I,y,f,x,h,F,c,K.1,K.2,j,a8,n,a5,u,b3,d9,E,trivial⟩};{rcases c1 with c1|c1;{rcases o5 with o5|o5;{exact FQ.f19 frk33 3 ⟨hc,I,Q,D,q,M,f,x,h,L,c,K.1,K.2,j,n,O,u,c1,P,o5,trivial⟩};{rcases d6 with d6|d6;{exact FQ.f19 frk33 4 ⟨hc,I,Q,D,q,M,f,x,h,L,r,c,K.1,K.2,j,n,O,d6,P,a3,trivial⟩};{exact FQ.f19 frk33 5 ⟨hc,Q,q,M,y,f,x,h,N,r,c,j,n,a5,O,d6,a2,P,o5,trivial⟩}}};{exact FQ.f19 frk33 6 ⟨hc,I,q,M,y,f,x,h,N,r,c,K.1,K.2,j,n,a5,a2,c1,P,g8,trivial⟩}}}}
           {rcases d9 with d9|d9;{exact FQ.f18 frk30 9 ⟨hc,Q,a0,q,S,f,z,x,N,c9,c5,r,c,j,a5,O,d9,P,a3,trivial⟩};{rcases h0 with h0|h0;{exact FQ.f19 frk33 7 ⟨hc,p,a0,q,S,y,f,x,h,N,r,c,j,a8,G,a5,E,h0,a3,trivial⟩};{rcases d2 with d2|d2;{exact FQ.f19 frk33 8 ⟨hc,D,S,w,y,f,x,h,F,N,c5,r,c,j,a8,a5,d2,d9,h0,a3,trivial⟩};{rcases o3 with o3|o3;{exact FQ.f18 frk30 10 ⟨hc,Q,D,q,d5,f,x,h,L,c,j,G,O,d2,u,a4,P,o3,trivial⟩};{rcases a9 with a9|a9;{rcases c1 with c1|c1;{rcases c3 with c3|c3;{rcases a2 with a2|a2;{exact FQ.f18 frk30 11 ⟨hc,I,q,f,x,h,L,c,j,G,a5,O,u,a4,c3,a2,c1,P,trivial⟩};{rcases b3 with b3|b3;{rcases n6 with n6|n6;{exact FQ.f19 frk33 9 ⟨hc,q,f,z,x,F,N,c5,c,j,O,u,a9,c3,b3,E,a2,P,n6,a3,trivial⟩};{exact FQ.f16 frk28 24 ⟨hc,f,z,h,F,N,c5,r,j,G,u,a9,b3,E,a2,n6,a3,trivial⟩}};{exact FQ.f16 frk28 25 ⟨hc,I,q,f,x,h,r,c,j,G,a5,O,c3,b3,P,trivial⟩}}};{rcases K with K|K|K;{exact FQ.f1 frk4 27 ⟨K,c3,trivial⟩};{rcases B with B|B;{exact FQ.f18 frk30 12 ⟨hc,a0,d1,e1,y,f,z,N,d8,c5,r,K.1,K.2,j,a8,B,a5,a9,c3,a3,trivial⟩};{exact FQ.f19 frk33 10 ⟨hc,d1,f,z,h,F,N,d8,r,K.1,K.2,j,a8,G,B,a5,a9,c3,E,c1,a3,trivial⟩}};{rcases n with n|n|n;{exact FQ.f18 frk30 13 ⟨hc,a0,q,d4,y,f,z,h,F,N,j,a8,n,a5,u,a9,c3,E,a3,trivial⟩};{exact FQ.f18 frk30 14 ⟨hc,a0,q,d4,y,f,z,h,F,N,j,a8,n,a5,u,a9,c3,E,a3,trivial⟩};{rcases b4 with b4|b4;{exact FQ.f20 frk31 7 ⟨hc,Q,a0,q,z,x,h,F,N,d8,c,K.1,K.2,j,n,a5,b4,u,a9,E,P,a3,trivial⟩};{exact FQ.f18 frk30 15 ⟨hc,I,Q,q,f,z,x,h,F,c,j,n,a5,b4,u,d9,E,P,trivial⟩}}}}};{exact FQ.f17 frk32 5 ⟨hc,a0,q,f,z,h,N,r,j,a8,G,a5,u,a9,c1,a3,trivial⟩}};{exact FQ.f16 frk28 26 ⟨hc,Q,q,f,x,h,c,j,G,a5,O,u,a9,P,o3,trivial⟩}}}}}}
         ·exact FQ.f17 frk32 6 ⟨hc,p,D,d4,w,y,f,x,h,f1,c8,e4,c5,r,c,j,a8,O,trivial⟩
        ·rcases b5 with b5|b5
         {rcases a3 with a3|a3;{rcases d6 with d6|d6;{exact FQ.f9 frk0 4 ⟨a0,D,q,d4,y,a7,N,b5,d6,trivial⟩};{exact FQ.f15 frk26 10 ⟨hc,D,q,S,w,f,z,f1,e4,L,c5,r,j,b5,d6,a3,trivial⟩}};{exact FQ.f9 frk0 5 ⟨p,Q,a0,q,d4,y,N,b5,P,a3,trivial⟩}}
         ·rcases c7 with c7|c7
          ·rcases b2 with b2|b2
           ·exact FQ.f15 frk26 11 ⟨hc,I,p,q,S,w,y,f,z,h,a7,b2,j,u,P,trivial⟩
           ·rcases U with U|U|U
            {rcases a2 with a2|a2;{exact FQ.f18 frk30 16 ⟨hc,I,p,q,S,w,y,f,h,L,j,G,u,E,a2,P,c7,U,trivial⟩};{rcases e7 with e7|e7;{rcases h4 with h4|h4;{exact FQ.f18 frk30 17 ⟨hc,I,p,D,b6,w,y,z,h,e4,F,d8,r,j,e7,E,h4,P,U,trivial⟩};{rcases n with n|n|n;{exact FQ.f16 frk28 27 ⟨hc,I,p,S,w,y,f,z,h,F,r,j,n,e7,E,P,trivial⟩};{exact FQ.f16 frk28 28 ⟨hc,I,D,S,w,f,z,h,F,L,j,n,O,u,e7,E,c7,trivial⟩};{rcases c6 with c6|c6;{rcases n7 with n7|n7;{rcases f8 with f8|f8;{rcases a1 with a1|a1;{exact FQ.f18 frk30 18 ⟨hc,p,D,q,M,y,f,h,L,r,a1,j,G,E,c6,f8,P,c7,trivial⟩};{rcases V with V|V;{exact FQ.f19 frk33 11 ⟨hc,I,p,D,q,M,f,h,F,L,r,a1,V,j,n,E,c6,f8,P,c7,trivial⟩};{rcases o2 with o2|o2;{exact FQ.f19 frk33 12 ⟨hc,I,p,q,d5,y,c0,N,r,a1,j,n,a2,c6,f8,P,n7,c7,o2,trivial⟩};{rcases g8 with g8|g8;{exact FQ.f18 frk30 19 ⟨hc,I,p,D,d1,S,w,f,h,F,L,c5,V.1,V.2,E,f8,P,g8,o2,trivial⟩};{exact FQ.f16 frk28 29 ⟨hc,I,q,M,f,h,N,r,j,G,E,a2,c6,c7,g8,trivial⟩}}}}};{exact FQ.f15 frk26 12 ⟨hc,I,p,q,S,w,y,f,h,r,j,G,c6,f8,P,trivial⟩}};{exact FQ.f17 frk32 7 ⟨hc,I,D,S,w,z,c0,L,b2,j,n,u,e7,E,h4,n7,c7,U,trivial⟩}};{exact FQ.f16 frk28 30 ⟨hc,I,D,q,S,M,f,z,h,F,L,d8,j,E,c6,c7,U,trivial⟩}}}};{exact FQ.f16 frk28 31 ⟨hc,I,D,q,S,w,z,e4,c0,L,j,u,e7,E,c7,U,trivial⟩}}}
            ·rcases h6 with h6|h6
             ·rcases c with c|c|c
              ·exact FQ.f16 frk34 0 ⟨hc,I,p,q,w,y,f,x,h,k7,c,j,G,u,P,U,trivial⟩
              ·rcases f0 with f0|f0
               {rcases a2 with a2|a2;{exact FQ.f18 frk30 20 ⟨hc,Q,q,w,f,z,x,h,F,d8,c9,r,c,j,E,a2,f0,U,trivial⟩};{rcases a5 with a5|a5;{exact FQ.f4 frk12 14 ⟨a5,P,trivial⟩};{rcases f2 with f2|f2;{rcases e6 with e6|e6;{rcases l7 with l7|l7;{exact FQ.f16 frk34 1 ⟨hc,I,q,M,f,x,h,r,c,j,G,a5,f0,l7,U,trivial⟩};{rcases b3 with b3|b3;{rcases d7 with d7|d7;{rcases l9 with l9|l9;{exact FQ.f16 frk34 2 ⟨hc,I,q,S,f,z,h,N,r,j,G,l9,b3,E,a2,U,trivial⟩};{rcases i4 with i4|i4;{exact FQ.f10 frk6 2 ⟨I,Q,D,S,z,x,L,c,i4,f0,U,trivial⟩};{exact FQ.f16 frk34 3 ⟨hc,I,q,f,z,h,F,N,c9,r,j,l9,d7,b3,i4,E,a2,trivial⟩}}};{exact FQ.f18 frk30 21 ⟨hc,I,Q,D,q,f,z,x,h,F,c9,r,c,j,d7,b3,E,f0,U,trivial⟩}};{rcases K with K|K|K;{exact FQ.f2 frk7 18 ⟨K,b3,l7,trivial⟩};{exact FQ.f19 frk33 13 ⟨hc,I,Q,D,w,f,z,x,h,F,e0,r,c,K.1,K.2,j,b3,E,f0,U,trivial⟩};{rcases a1 with a1|a1;{exact FQ.f17 frk32 8 ⟨hc,D,q,w,y,f,x,h,r,c,a1,j,G,b3,a2,l7,U,trivial⟩};{exact FQ.f18 frk30 22 ⟨hc,I,Q,q,M,y,x,c0,r,b2,c,a1,K.1,K.2,j,e6,f0,f2,U,trivial⟩}}}}};{exact FQ.f18 frk30 23 ⟨hc,I,Q,D,q,w,y,x,h,F,d8,c9,r,c,j,E,e6,f0,U,trivial⟩}};{exact FQ.f18 frk30 24 ⟨hc,I,D,q,S,w,y,f,x,h,F,e0,r,c,j,a5,f0,f2,U,trivial⟩}}}}
               {rcases c1 with c1|c1;{rcases V with V|V;{rcases a6 with a6|a6;{exact FQ.f18 frk30 25 ⟨hc,p,a0,D,q,S,w,y,f,x,F,r,b2,c,a6,j,E,c1,f0,trivial⟩};{exact FQ.f19 frk33 14 ⟨hc,p,a0,D,q,S,M,y,f,x,F,r,b2,c,a6,V,j,E,c1,f0,trivial⟩}};{rcases B with B|B;{exact FQ.f20 frk31 8 ⟨hc,I,p,D,S,w,y,x,c0,L,d8,r,b2,c,V.1,V.2,j,B,c1,c7,f0,trivial⟩};{exact FQ.f19 frk33 15 ⟨hc,I,D,S,w,y,z,c0,L,c9,r,V.1,V.2,j,B,c1,c7,h6,U,trivial⟩}}};{rcases o9 with o9|o9;{rcases g2 with g2|g2;{exact FQ.f17 frk32 9 ⟨hc,I,p,D,q,S,w,y,f,z,h,F,c9,r,j,g2,f0,o9,trivial⟩};{rcases i2 with i2|i2;{rcases f2 with f2|f2;{rcases a2 with a2|a2;{exact FQ.f19 frk33 16 ⟨hc,I,p,q,S,w,y,f,x,h,F,L,d8,r,c,j,E,a2,i2,f0,trivial⟩};{rcases e6 with e6|e6;{rcases h2 with h2|h2;{exact FQ.f15 frk26 13 ⟨hc,I,p,q,S,w,y,f,z,h,r,j,c1,f0,h2,trivial⟩};{rcases i5 with i5|i5;{rcases i4 with i4|i4;{rcases n9 with n9|n9;{exact FQ.f16 frk34 4 ⟨p0,p,D,d1,d5,y,f,h,F,L,e0,i4,E,a2,i5,n9,f0,trivial⟩};{exact FQ.f16 frk34 5 ⟨hc,I,D,S,d5,f,h,F,L,c9,j,i4,E,c1,n9,h2,U,trivial⟩}};{exact FQ.f19 frk33 17 ⟨hc,I,Q,q,w,f,x,h,F,N,d8,r,c,j,i4,E,a2,i2,i5,h6,trivial⟩}};{rcases i6 with i6|i6;{exact FQ.f14 frk16 11 ⟨hc,I,q,S,w,z,c0,r,b2,j,i6,e6,i5,f2,trivial⟩};{exact FQ.f17 frk32 10 ⟨hc,p,D,S,w,y,f,z,h,F,c9,r,j,i6,E,f0,trivial⟩}}}};{exact FQ.f18 frk30 26 ⟨hc,I,p,D,q,S,w,y,z,h,F,L,c9,r,j,E,e6,i2,f0,trivial⟩}}};{exact FQ.f17 frk32 11 ⟨hc,I,p,D,q,S,w,y,f,z,h,F,d8,r,j,g2,f0,f2,trivial⟩}};{exact FQ.f19 frk33 18 ⟨hc,p,a0,D,q,w,y,f,x,h,F,N,d8,r,c,j,E,c1,i2,f0,trivial⟩}}};{exact FQ.f18 frk30 27 ⟨hc,I,p,D,q,S,w,y,f,x,h,F,c9,r,c,j,c1,f0,o9,trivial⟩}}}
              ·exact FQ.f19 frk33 19 ⟨hc,I,p,D,S,w,y,x,c8,c0,L,d8,r,b2,c,j,b5,P,c7,U,trivial⟩
             {rcases V with V|V;{rcases a6 with a6|a6;{exact FQ.f16 frk34 6 ⟨hc,p,q,S,w,y,f,z,F,r,a6,j,G,E,h6,trivial⟩};{exact FQ.f17 frk32 12 ⟨hc,p,q,S,w,y,f,z,F,r,a6,V,j,G,E,h6,trivial⟩}};{rcases B with B|B;{exact FQ.f19 frk33 20 ⟨hc,I,p,D,q,S,w,y,f,z,c0,L,d8,r,V.1,V.2,j,B,c7,h6,trivial⟩};{exact FQ.f19 frk33 21 ⟨hc,I,p,D,q,S,w,y,f,z,h,c0,L,c9,r,V.1,V.2,j,B,c7,h6,trivial⟩}}}
            ·exact FQ.f18 frk30 28 ⟨hc,I,p,D,q,S,w,y,f,z,h,F,L,c9,j,E,P,c7,U,trivial⟩
          ·rcases b8 with b8|b8
           {rcases U with U|U|U;{exact FQ.f18 frk30 29 ⟨hc,p,a0,q,S,w,y,f,h,F,N,c5,j,G,u,b8,P,c7,U,trivial⟩};{exact FQ.f17 frk32 13 ⟨hc,p,Q,a0,q,M,f,z,h,F,N,d8,r,j,G,b8,c7,U,trivial⟩};{exact FQ.f18 frk30 30 ⟨hc,p,a0,D,q,w,y,f,z,h,F,N,c5,j,G,b8,P,c7,U,trivial⟩}}
           ·rcases c2 with c2|c2
            ·rcases c with c|c|c
             ·exact FQ.f18 frk30 31 ⟨hc,p,S,w,y,f,x,h,c8,F,r,c,j,G,O,b5,b8,P,c7,trivial⟩
             ·rcases c3 with c3|c3
              ·rcases c1 with c1|c1
               ·rcases a5 with a5|a5
                ·exact FQ.f4 frk12 15 ⟨a5,P,trivial⟩
                ·rcases a2 with a2|a2
                 ·rcases d6 with d6|d6
                  {rcases j6 with j6|j6;{rcases e7 with e7|e7;{rcases U with U|U|U;{rcases b4 with b4|b4;{rcases V with V|V;{exact FQ.f19 frk33 22 ⟨hc,p,a0,d5,h,F,N,d8,V,j,b4,u,a4,d6,c3,E,P,U,trivial⟩};{exact FQ.f19 frk33 23 ⟨hc,p,a0,e1,z,h,F,N,c5,V.1,V.2,j,a5,b4,u,c3,E,P,j6,U,trivial⟩}};{rcases a6 with a6|a6;{exact FQ.f18 frk35 0 ⟨hc,p,a0,q,d5,f,z,F,N,c9,a6,j,a5,u,a4,d6,c3,E,P,trivial⟩};{exact FQ.f19 frk33 24 ⟨hc,I,a0,q,f,z,F,N,c9,a6,j,a5,b4,u,c3,e7,E,j6,c2,trivial⟩}}};{exact FQ.f18 frk35 1 ⟨hc,I,q,f,x,h,L,r,c,j,G,a5,a4,c3,a2,c1,c2,U,trivial⟩};{exact FQ.f18 frk35 2 ⟨hc,p,a0,f,z,h,F,N,c5,j,a5,b5,c3,E,P,j6,U,trivial⟩}};{exact FQ.f10 frk6 3 ⟨p,a0,q,d4,d5,N,a5,c3,e7,P,j6,trivial⟩}};{exact FQ.f18 frk35 3 ⟨hc,I,q,M,f,x,h,L,c,j,G,O,u,d6,c3,a2,j6,c2,trivial⟩}}
                  {rcases g4 with g4|g4;{exact FQ.f7 frk2 10 ⟨x,c,O,c3,c1,g4,c2,trivial⟩};{rcases U with U|U|U;{rcases e7 with e7|e7;{rcases f2 with f2|f2;{rcases g9 with g9|g9;{rcases b3 with b3|b3;{exact FQ.f16 frk34 7 ⟨hc,I,f,h,F,L,j,G,u,d6,g9,b3,E,a2,b8,g4,U,trivial⟩};{rcases c6 with c6|c6;{rcases B with B|B;{rcases a6 with a6|a6;{exact FQ.f17 frk32 14 ⟨hc,p,f,c8,F,L,e0,r,a6,j,d6,g9,c3,b3,E,a2,b8,c6,trivial⟩};{exact FQ.f19 frk33 25 ⟨hc,I,a0,d1,f,F,N,e0,r,a6,j,B,a5,d6,g9,c3,b3,E,c6,P,trivial⟩}};{rcases a6 with a6|a6;{exact FQ.f17 frk32 15 ⟨hc,p,f,c8,F,L,e0,r,a6,j,d6,g9,c3,b3,E,a2,b8,c6,trivial⟩};{exact FQ.f19 frk33 26 ⟨hc,I,a0,d1,f,F,N,r,a6,j,G,B,a5,g9,c3,b3,E,c6,P,c7,trivial⟩}}};{exact FQ.f18 frk35 4 ⟨hc,I,q,w,f,h,F,L,c5,j,a5,d6,b3,E,a2,c6,P,U,trivial⟩}}};{rcases h2 with h2|h2;{exact FQ.f18 frk35 5 ⟨hc,I,f,h,F,L,r,j,a5,d6,e7,E,a2,b8,P,g4,h2,U,trivial⟩};{exact FQ.f16 frk34 8 ⟨hc,I,w,f,c0,L,d8,c9,j,G,d6,g9,a2,g4,h2,f2,U,trivial⟩}}};{exact FQ.f17 frk32 16 ⟨hc,p,d4,f,h,c8,F,L,c5,j,u,c3,e7,a2,b8,g4,f2,U,trivial⟩}};{exact FQ.f17 frk32 17 ⟨hc,I,q,f,h,L,d8,j,a5,u,d6,e7,a2,b8,P,g4,U,trivial⟩}};{exact FQ.f19 frk33 27 ⟨hc,I,q,f,x,h,F,L,c5,r,c,j,a5,d6,c3,E,a2,b8,c2,U,trivial⟩};{exact FQ.f19 frk33 28 ⟨hc,I,q,f,z,x,h,F,L,c5,c,j,a5,d6,c3,E,a2,b8,g4,U,trivial⟩}}}
                 {rcases f4 with f4|f4;{exact FQ.f19 frk33 29 ⟨hc,p,d4,w,f,x,h,a7,e4,F,N,c,j,u,b5,f4,c3,a2,c7,c2,trivial⟩};{rcases e9 with e9|e9;{rcases B with B|B;{exact FQ.f17 frk32 18 ⟨hc,I,p,D,d1,e1,y,f,z,c9,c5,r,j,B,a5,e9,c1,P,trivial⟩};{exact FQ.f19 frk33 30 ⟨hc,I,p,D,d1,f,z,h,F,N,c9,r,j,B,a5,b8,e9,c1,P,c7,trivial⟩}};{rcases n with n|n|n;{exact FQ.f18 frk35 6 ⟨hc,p,d4,f,z,h,F,N,j,n,a5,O,u,b5,c3,a2,c1,P,c7,trivial⟩};{exact FQ.f18 frk35 7 ⟨hc,I,f,z,h,a7,F,N,j,n,a5,O,u,b5,c3,E,a2,P,c7,trivial⟩};{rcases V with V|V;{exact FQ.f20 frk31 9 ⟨hc,p,q,z,x,h,F,N,r,c,V,j,n,a5,u,c3,E,a2,e9,P,c7,trivial⟩};{rcases b4 with b4|b4;{rcases a6 with a6|a6;{exact FQ.f20 frk31 10 ⟨hc,p,q,z,x,e4,F,N,c,a6,V.1,V.2,j,a8,a5,u,c3,E,a2,b8,e9,c7,trivial⟩};{rcases d9 with d9|d9;{rcases b2 with b2|b2;{exact FQ.f18 frk35 8 ⟨hc,f,z,h,F,N,b2,j,a8,a5,O,u,b5,f4,a2,b8,c7,trivial⟩};{exact FQ.f17 frk32 19 ⟨hc,I,q,z,x,b2,c,a6,V.1,V.2,j,a5,O,b4,u,c3,d9,c2,trivial⟩}};{exact FQ.f17 frk32 20 ⟨hc,I,z,F,r,a6,V.1,V.2,j,n,a5,c3,d9,E,e9,c2,trivial⟩}}};{exact FQ.f17 frk32 21 ⟨hc,I,f,z,x,h,r,c,V.1,V.2,j,n,a5,b4,b5,c3,c2,trivial⟩}}}}}}
               ·exact FQ.f19 frk33 31 ⟨hc,I,D,w,f,x,h,e4,F,L,c9,r,c,j,b5,c3,b8,c1,c7,c2,trivial⟩
              ·rcases K with K|K|K
               ·exact FQ.f1 frk4 28 ⟨K,c3,trivial⟩
               {rcases B with B|B;{exact FQ.f19 frk36 0 ⟨hc,D,d1,M,e1,y,f,z,h,F,N,c9,r,K.1,K.2,j,B,c3,b8,P,c7,trivial⟩};{exact FQ.f20 frk31 11 ⟨hc,D,d1,M,e1,f,z,x,h,F,L,d8,r,c,K.1,K.2,j,B,c3,b8,P,c7,trivial⟩}}
               {rcases U with U|U|U;{rcases d7 with d7|d7;{rcases b3 with b3|b3;{rcases a9 with a9|a9;{rcases e5 with e5|e5;{exact FQ.f17 frk32 22 ⟨hc,f,h,F,N,c5,r,K.1,K.2,j,b5,d7,a9,b3,b8,e5,c7,U,trivial⟩};{exact FQ.f11 frk15 3 ⟨Q,a0,z,x,N,c,O,d7,a9,b3,e5,c2,trivial⟩}};{exact FQ.f18 frk35 9 ⟨hc,Q,D,q,f,x,h,L,r,c,j,G,O,d7,a9,b3,b8,c2,trivial⟩}};{rcases d6 with d6|d6;{exact FQ.f11 frk15 4 ⟨p,Q,a0,M,y,x,N,c,O,d6,d7,c2,trivial⟩};{rcases e9 with e9|e9;{exact FQ.f4 frk12 16 ⟨f,K.1,K.2,e9,trivial⟩};{rcases n with n|n|n;{exact FQ.f17 frk32 23 ⟨hc,I,w,y,f,x,h,F,r,c,j,n,b5,c3,b3,E,P,trivial⟩};{exact FQ.f18 frk35 10 ⟨hc,I,M,y,f,x,h,F,r,c,K.1,K.2,j,n,b5,c3,E,P,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk32 24 ⟨hc,y,h,c8,F,r,K.1,K.2,j,n,B,b5,c3,E,e9,P,U,trivial⟩};{exact FQ.f19 frk36 1 ⟨hc,D,w,y,h,F,L,r,K.1,K.2,j,n,B,b5,d6,c3,b3,E,e9,P,U,trivial⟩}}}}}};{rcases f2 with f2|f2;{rcases a1 with a1|a1;{exact FQ.f18 frk35 11 ⟨hc,D,q,y,f,h,L,a1,j,G,u,d7,c3,b8,P,c7,f2,U,trivial⟩};{rcases B with B|B;{rcases n with n|n|n;{exact FQ.f18 frk35 12 ⟨hc,I,S,y,f,x,h,F,c,j,a8,n,u,b5,d7,c3,E,b8,c7,trivial⟩};{exact FQ.f17 frk32 25 ⟨hc,d4,y,f,x,h,F,c,j,n,u,b5,d7,c3,E,P,trivial⟩};{exact FQ.f17 frk32 26 ⟨hc,y,a7,c0,a1,K.1,K.2,j,n,B,u,b5,d7,c3,P,f2,U,trivial⟩}};{exact FQ.f18 frk35 13 ⟨hc,D,d5,y,c0,c9,a1,K.1,K.2,j,B,u,b5,d7,c3,P,f2,U,trivial⟩}}};{exact FQ.f17 frk32 27 ⟨hc,I,D,d4,d5,y,f,h,F,c5,r,j,b5,d7,c3,P,f2,U,trivial⟩}}};{exact FQ.f16 frk34 9 ⟨hc,I,Q,q,M,y,f,x,h,r,c,j,G,c2,U,trivial⟩};{exact FQ.f19 frk36 2 ⟨hc,D,q,w,y,f,x,h,a7,F,N,e0,c9,c,j,c3,E,P,c7,U,trivial⟩}}
             ·exact FQ.f16 frk34 10 ⟨hc,p,d4,w,y,f,x,h,c8,e4,c,j,G,O,u,b5,P,trivial⟩
            ·rcases U with U|U|U
             {rcases e9 with e9|e9;{rcases V with V|V;{exact FQ.f14 frk16 12 ⟨p,d1,S,f,h,F,V,G,E,b8,e9,c7,c2,U,trivial⟩};{exact FQ.f13 frk8 10 ⟨I,p,d1,S,e1,f,h,F,V.1,V.2,G,E,e9,c2,U,trivial⟩}};{rcases n with n|n|n;{exact FQ.f17 frk32 28 ⟨hc,I,p,S,w,y,f,z,h,F,j,n,u,b5,E,b8,c7,c2,trivial⟩};{exact FQ.f18 frk35 14 ⟨hc,I,p,a0,y,f,z,h,a7,c8,F,N,j,n,u,b5,E,c7,c2,trivial⟩};{exact FQ.f17 frk32 29 ⟨hc,I,p,S,w,e1,y,h,a7,F,r,j,n,b5,E,e9,c2,U,trivial⟩}}}
             ·rcases i0 with i0|i0
              ·rcases c with c|c|c
               ·exact FQ.f17 frk32 30 ⟨hc,I,D,M,f,x,h,c8,F,L,c5,c,j,u,b5,b8,c7,U,trivial⟩
               ·rcases a9 with a9|a9
                {rcases a1 with a1|a1;{exact FQ.f18 frk35 15 ⟨hc,p,D,q,M,f,z,h,F,N,d8,r,a1,j,a9,b8,c7,c2,U,trivial⟩};{rcases B with B|B;{rcases a6 with a6|a6;{exact FQ.f18 frk35 16 ⟨hc,p,q,M,y,f,z,F,N,c9,a6,j,u,a9,E,b8,c7,c2,U,trivial⟩};{exact FQ.f16 frk34 11 ⟨hc,I,D,w,y,f,z,c8,c9,r,a6,a1,j,B,b5,U,trivial⟩}};{rcases n with n|n|n;{exact FQ.f18 frk35 17 ⟨hc,p,a0,y,f,z,h,c8,F,N,r,j,n,b5,a9,c7,c2,U,trivial⟩};{exact FQ.f14 frk16 13 ⟨hc,f,z,h,c8,F,r,j,n,b5,E,U,trivial⟩};{rcases a2 with a2|a2;{exact FQ.f17 frk32 31 ⟨hc,I,p,q,S,w,y,f,z,d8,c5,r,a1,j,B,a2,U,i0,trivial⟩};{rcases b3 with b3|b3;{exact FQ.f20 frk31 12 ⟨hc,q,S,f,z,x,h,F,N,c9,r,c,j,n,B,a9,b3,a2,c7,U,i0,trivial⟩};{rcases a5 with a5|a5;{exact FQ.f4 frk12 17 ⟨a5,c2,trivial⟩};{exact FQ.f17 frk37 0 ⟨hc,I,q,w,f,z,x,h,r,c,a1,j,n,B,a5,b5,b3,U,trivial⟩}}}}}}}
                {rcases K with K|K|K;{exact FQ.f2 frk7 19 ⟨p,K,a9,trivial⟩};{rcases V with V|V;{exact FQ.f20 frk31 13 ⟨hc,p,D,d1,M,f,z,x,h,F,L,r,c,V,K.1,K.2,j,G,E,b8,c7,U,trivial⟩};{exact FQ.f20 frk31 14 ⟨hc,p,D,f,z,x,h,F,N,e0,c5,r,c,V.1,V.2,K.1,K.2,j,a9,E,c7,U,trivial⟩}};{rcases e2 with e2|e2;{exact FQ.f3 frk14 6 ⟨K.1,K.2,e2,trivial⟩};{rcases h6 with h6|h6;{rcases a5 with a5|a5;{exact FQ.f4 frk12 18 ⟨a5,c2,trivial⟩};{rcases f2 with f2|f2;{rcases a1 with a1|a1;{exact FQ.f19 frk36 3 ⟨hc,p,D,q,y,f,x,h,L,r,c,a1,j,G,a5,b8,c7,f2,U,trivial⟩};{exact FQ.f19 frk36 4 ⟨hc,Q,D,q,y,z,c0,N,c9,r,a1,K.1,K.2,j,e2,a5,a9,c7,f2,U,trivial⟩}};{exact FQ.f18 frk35 18 ⟨hc,Q,D,q,S,y,f,x,h,F,c5,r,c,j,a5,a9,h6,f2,U,trivial⟩}}};{rcases a1 with a1|a1;{exact FQ.f19 frk36 5 ⟨hc,p,a0,D,q,S,M,y,f,x,h,F,N,c5,r,c,a1,j,c7,h6,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk37 1 ⟨hc,p,D,M,w,y,f,z,c9,c5,r,a1,K.1,K.2,j,B,b5,a9,h6,trivial⟩};{exact FQ.f17 frk37 2 ⟨hc,p,D,q,S,w,y,f,z,c9,c5,r,a1,j,B,a9,U,trivial⟩}}}}}}
               ·exact FQ.f18 frk35 19 ⟨hc,D,S,d4,y,f,x,c8,e4,F,N,c5,c,j,u,b5,b8,c7,U,trivial⟩
              {rcases f4 with f4|f4;{exact FQ.f16 frk34 12 ⟨hc,p,D,w,y,f,z,h,a7,c8,e4,c5,r,j,b5,f4,i0,trivial⟩};{rcases e2 with e2|e2;{rcases B with B|B;{exact FQ.f19 frk36 6 ⟨hc,p,d1,M,e1,y,f,z,h,e4,F,N,d8,r,j,B,e2,c7,U,i0,trivial⟩};{exact FQ.f19 frk36 7 ⟨hc,p,d1,w,y,f,z,h,F,N,e0,c9,r,j,B,e2,b8,c7,i0,trivial⟩}};{rcases a1 with a1|a1;{exact FQ.f18 frk35 20 ⟨hc,p,D,q,M,f,z,h,F,L,d8,r,a1,j,b5,b8,c7,i0,trivial⟩};{rcases n with n|n|n;{exact FQ.f17 frk37 3 ⟨hc,I,p,S,y,f,z,h,c8,F,j,n,u,b5,E,b8,c7,i0,trivial⟩};{exact FQ.f16 frk34 13 ⟨hc,I,p,S,d4,y,f,z,h,c8,F,r,j,n,b5,E,i0,trivial⟩};{rcases e5 with e5|e5;{exact FQ.f19 frk36 8 ⟨hc,I,D,q,S,w,f,z,h,F,L,c9,r,j,n,e2,e5,c7,i0,trivial⟩};{rcases B with B|B;{exact FQ.f18 frk35 21 ⟨hc,I,p,D,M,y,f,z,h,c8,N,c5,r,j,n,B,f4,e5,i0,trivial⟩};{exact FQ.f18 frk35 22 ⟨hc,p,D,w,y,f,z,h,N,d8,c9,r,a1,j,B,b5,f4,e5,i0,trivial⟩}}}}}}}
             ·exact FQ.f18 frk35 23 ⟨hc,p,D,q,M,w,y,f,z,h,a7,F,N,e0,j,E,c7,c2,U,trivial⟩
       ·exact FQ.f4 frk12 19 ⟨p,S,j,a8,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f18 frk35 24 ⟨hc,A,p,D,q,S,w,f,x,h,L,c,j,a8,G,O,u,a4,trivial⟩
        ·rcases n with n|n|n
         ·exact FQ.f16 frk34 14 ⟨hc,A,p,Q,q,S,w,f,x,h,r,c,j,a8,n,O,trivial⟩
         ·exact FQ.f17 frk37 4 ⟨hc,A,p,Q,q,d4,w,f,x,h,F,r,c,j,n,O,E,trivial⟩
         ·rcases c4 with c4|c4|c4
          {rcases P with P|P;{exact FQ.f16 frk34 15 ⟨hc,I,Q,q,M,f,x,h,r,c,j,G,c4,O,P,trivial⟩};{rcases b5 with b5|b5;{exact FQ.f17 frk37 5 ⟨hc,p,q,S,w,e1,f,x,h,a7,f1,r,c,j,n,c4,O,b5,trivial⟩};{rcases V with V|V;{exact FQ.f18 frk35 25 ⟨hc,I,p,q,S,w,f,x,h,F,r,c,V,j,n,G,c4,E,P,trivial⟩};{rcases a6 with a6|a6;{exact FQ.f17 frk37 6 ⟨hc,I,p,q,S,w,f,x,F,r,c,a6,j,G,c4,E,P,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk37 7 ⟨hc,I,p,f,x,c8,r,c,a6,V.1,V.2,j,n,B,c4,u,b5,trivial⟩};{exact FQ.f17 frk37 8 ⟨hc,I,p,q,S,w,f,x,r,c,a6,V.1,V.2,j,n,B,c4,u,b5,trivial⟩}}}}}}
          ·exact FQ.f4 frk12 20 ⟨p,a8,c4,trivial⟩
          ·rcases b5 with b5|b5
           ·exact FQ.f17 frk37 9 ⟨hc,A,p,q,d4,w,e1,f,x,h,a7,f1,r,c,n,c4,O,b5,trivial⟩
           ·rcases a3 with a3|a3
            ·rcases b2 with b2|b2
             ·exact FQ.f18 frk35 26 ⟨hc,A,p,D,q,S,w,f,x,h,L,r,b2,c,j,a8,O,a3,trivial⟩
             ·rcases e2 with e2|e2
              {rcases K with K|K|K;{rcases B with B|B;{exact FQ.f18 frk35 27 ⟨hc,A,p,D,w,f,x,h,c8,c9,r,c,K,j,B,e2,u,trivial⟩};{exact FQ.f17 frk37 10 ⟨hc,A,p,S,w,f,x,h,r,c,K,j,n,G,B,e2,u,trivial⟩}};{rcases P with P|P;{exact FQ.f19 frk36 9 ⟨hc,A,Q,D,b6,M,w,f,x,h,L,c,K.1,K.2,j,n,O,u,P,a3,trivial⟩};{rcases a6 with a6|a6;{exact FQ.f20 frk31 15 ⟨hc,A,p,D,b6,w,f,x,F,L,r,c,a6,K.1,K.2,j,n,c4,E,P,a3,trivial⟩};{rcases B with B|B;{exact FQ.f19 frk36 10 ⟨hc,A,p,D,d1,w,e1,f,x,h,L,e0,r,c,K.1,K.2,j,B,c4,P,a3,trivial⟩};{rcases U with U|U|U;{exact FQ.f16 frk34 16 ⟨hc,A,p,d1,S,w,f,r,a6,K.1,K.2,j,n,B,P,U,trivial⟩};{exact FQ.f18 frk35 28 ⟨hc,A,p,a0,D,w,f,x,r,b2,c,a6,K.1,K.2,j,B,c4,U,trivial⟩};{exact FQ.f19 frk36 11 ⟨hc,A,p,D,S,w,f,x,L,b2,c,a6,K.1,K.2,j,B,P,a3,U,trivial⟩}}}}};{exact FQ.f3 frk14 7 ⟨K.1,K.2,e2,trivial⟩}}
              {rcases a6 with a6|a6;{rcases K with K|K|K;{exact FQ.f17 frk37 11 ⟨hc,A,p,q,S,w,f,x,h,F,r,c,a6,K,j,G,u,E,trivial⟩};{exact FQ.f20 frk31 16 ⟨hc,A,p,D,b6,w,f,x,h,F,L,r,c,a6,K.1,K.2,j,n,c4,u,E,a3,trivial⟩};{exact FQ.f20 frk31 17 ⟨hc,A,p,D,q,S,w,f,x,h,F,L,r,c,a6,K.1,K.2,j,n,u,E,a3,trivial⟩}};{rcases V with V|V;{rcases K with K|K|K;{exact FQ.f18 frk35 29 ⟨hc,A,p,q,b6,S,w,f,x,F,r,b2,c,a6,V,K,j,u,E,trivial⟩};{rcases P with P|P;{exact FQ.f20 frk31 18 ⟨hc,A,Q,D,b6,w,f,x,F,L,b2,c,a6,V,K.1,K.2,j,O,u,E,P,a3,trivial⟩};{rcases U with U|U|U;{exact FQ.f17 frk37 12 ⟨hc,A,p,S,w,f,h,F,r,a6,V,K.1,K.2,j,n,E,P,U,trivial⟩};{exact FQ.f19 frk36 12 ⟨hc,A,p,a0,D,b6,w,f,x,h,F,r,c,V,K.1,K.2,j,n,c4,E,U,trivial⟩};{exact FQ.f20 frk31 19 ⟨hc,A,p,D,b6,S,w,f,x,F,L,b2,c,a6,V,K.1,K.2,j,c4,E,a3,U,trivial⟩}}};{exact FQ.f20 frk31 20 ⟨hc,A,p,D,q,w,f,x,F,L,r,b2,c,a6,V,K.1,K.2,j,c4,u,E,a3,trivial⟩}};{rcases c2 with c2|c2;{rcases d3 with d3|d3;{rcases B with B|B;{exact FQ.f17 frk37 13 ⟨hc,I,M,f,x,c8,r,b2,c,a6,j,B,e2,u,b5,d3,trivial⟩};{exact FQ.f17 frk37 14 ⟨hc,I,p,q,w,f,x,r,b2,c,a6,V.1,V.2,j,B,e2,u,d3,trivial⟩}};{exact FQ.f19 frk36 13 ⟨hc,A,Q,D,d1,w,f,x,h,L,r,c,V.1,V.2,n,G,e2,c4,d3,a3,c2,trivial⟩}};{rcases U with U|U|U;{exact FQ.f17 frk37 15 ⟨hc,A,p,a0,D,d1,M,w,f,h,a7,r,V.1,V.2,j,n,e2,c2,U,trivial⟩};{rcases B with B|B;{exact FQ.f17 frk37 16 ⟨hc,A,p,M,w,e1,f,x,h,r,c,j,n,B,c4,b5,U,trivial⟩};{exact FQ.f17 frk37 17 ⟨hc,A,p,q,M,w,f,x,h,r,c,V.1,V.2,j,n,B,c4,b5,U,trivial⟩}};{exact FQ.f19 frk36 14 ⟨hc,A,Q,D,q,M,w,f,x,h,L,e0,c,V.1,V.2,j,n,e2,c4,a3,U,trivial⟩}}}}}
            {rcases V with V|V;{rcases j0 with j0|j0;{exact FQ.f19 frk36 15 ⟨hc,A,p,a0,q,M,w,f,x,h,N,c,V,j,n,c4,O,u,a3,j0,trivial⟩};{rcases K with K|K|K;{exact FQ.f20 frk31 21 ⟨hc,A,p,a0,q,M,f,x,h,F,N,c,V,K,j,n,G,u,E,a3,trivial⟩};{rcases i3 with i3|i3;{rcases U with U|U|U;{exact FQ.f19 frk36 16 ⟨hc,A,p,a0,d1,b6,w,f,h,F,N,j,a8,n,c4,u,i3,E,a3,U,trivial⟩};{exact FQ.f20 frk31 22 ⟨hc,A,p,a0,b6,M,f,x,h,F,N,r,c,V,K.1,K.2,j,n,c4,E,a3,U,trivial⟩};{exact FQ.f18 frk35 30 ⟨hc,A,p,b6,M,w,f,x,h,F,c,j,n,c4,i3,E,U,trivial⟩}};{exact FQ.f20 frk31 23 ⟨hc,A,p,a0,M,f,x,h,F,N,r,c,V,K.1,K.2,j,a8,n,i3,E,a3,trivial⟩}};{exact FQ.f20 frk31 24 ⟨hc,A,p,a0,q,M,f,x,h,F,N,r,c,V,K.1,K.2,j,n,c4,E,a3,j0,trivial⟩}}};{rcases f9 with f9|f9;{exact FQ.f19 frk36 17 ⟨hc,A,p,Q,a0,q,M,f,x,h,a7,N,r,c,j,n,f9,a3,trivial⟩};{rcases b4 with b4|b4;{rcases j1 with j1|j1;{rcases P with P|P;{exact FQ.f17 frk37 18 ⟨hc,A,Q,q,M,x,h,c,j,n,G,O,b4,u,j1,P,trivial⟩};{rcases U with U|U|U;{exact FQ.f15 frk26 14 ⟨p,a0,e1,h,F,N,V.1,V.2,j,n,b4,E,P,a3,U,trivial⟩};{exact FQ.f20 frk31 25 ⟨hc,A,p,a0,q,M,x,h,F,N,e0,r,c,V.1,V.2,j,c4,b4,E,j1,a3,U,trivial⟩};{exact FQ.f19 frk36 18 ⟨hc,A,p,a0,q,M,x,h,N,e0,c,V.1,V.2,j,c4,b4,b5,j1,P,a3,U,trivial⟩}}};{rcases c6 with c6|c6;{rcases l1 with l1|l1;{exact FQ.f18 frk35 31 ⟨hc,A,p,d1,f,x,h,F,r,c,V.1,V.2,a8,G,c4,E,l1,j1,c6,trivial⟩};{rcases B with B|B;{exact FQ.f12 frk29 1 ⟨A,p,Q,M,x,c,V.1,V.2,B,O,l1,j1,trivial⟩};{exact FQ.f16 frk34 17 ⟨A,p,Q,M,w,f,x,h,F,c,V.1,V.2,G,B,O,E,l1,j1,trivial⟩}}};{exact FQ.f20 frk31 26 ⟨hc,A,p,a0,D,q,M,f,x,h,F,N,e0,r,c,V.1,V.2,j,b4,E,c6,a3,trivial⟩}}};{exact FQ.f19 frk36 19 ⟨hc,A,p,Q,a0,q,d4,M,x,h,N,e0,r,c,V.1,V.2,j,n,b4,f9,a3,trivial⟩}}}}
        ·exact FQ.f16 frk34 18 ⟨hc,A,p,Q,S,d4,w,f,x,h,f1,r,c,j,a8,G,O,trivial⟩
