import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 4))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 2))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 5)))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 0))) (.mul 3 (.v 4))) (.v 2))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 7)) (.v 3)))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 8))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 2))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 1))) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 5)) (.v 2)))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 6))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 4 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 11))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 12)) (.mul 4 (.v 5))) (.mul 2 (.v 1))) (.mul 2 (.v 11)))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 6))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 3)) (.mul 2 (.v 13))) (.mul 2 (.v 2)))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 12))) (.v 9))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 2))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 3 (.v 1))) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 4))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 5))) (.v 4)) (.v 3))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 0))) (.mul 4 (.v 5))) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 8))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 6)))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 1)) (.v 3))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 6) (.mul 2 (.v 7))) (.mul 4 (.v 4))) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 8))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 6)) (.mul 2 (.v 10))) (.mul 2 (.v 5)))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 2))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 4))) (.v 3))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 3))) (.mul 2 (.v 2)))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr59:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.v 2)) (.v 3))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 5) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 10))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 6))) (.v 12)) (.mul 4 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 10)))
private noncomputable def fr67:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 12))) (.mul 9 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 1))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr68:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 12))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr71:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 5)) (.mul 2 (.v 18))) (.mul 2 (.v 4)))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 12)) (.mul 4 (.v 2))) (.v 19))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr74:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 5)) (.mul 3 (.v 11))) (.v 6)) (.mul 13 (.v 13))) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 17)))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 7)) (.v 15)) (.k 0))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 8))) (.mul 1 (.v 15))))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 13))) (.v 19))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 0)) (.v 1)) (.v 2))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 4) (.mul 2 (.v 5))) (.mul 4 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 5))) (.v 11)) (.mul 4 (.v 6))) (.mul 2 (.v 1))) (.mul 2 (.v 9)))
private noncomputable def fr84:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 11))) (.mul 9 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 0))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr85:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 17))) (.mul 2 (.v 3)))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 1))) (.v 18))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 4)) (.mul 3 (.v 10))) (.v 5)) (.mul 13 (.v 12))) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 6)) (.v 14)) (.k 0))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 7))) (.mul 1 (.v 14))))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 12))) (.v 18))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 12))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 13) (.mul 2 (.v 8))) (.v 14)) (.mul 4 (.v 9))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr99:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 14))) (.mul 9 (.v 2))) (.mul 4 (.v 15))) (.mul 2 (.v 4))) (.mul 3 (.v 3))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 10))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 14))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr103:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 18))) (.mul 2 (.v 7)))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 14)) (.mul 4 (.v 5))) (.v 19))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 1)) (.mul 3 (.v 13))) (.v 8)) (.mul 13 (.v 2))) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 17)))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 9) (.mul 4 (.v 10))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 19))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 11))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 7))) (.v 13)) (.mul 4 (.v 8))) (.mul 2 (.v 4))) (.mul 2 (.v 11)))
private noncomputable def fr115:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr116:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 9))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 17))) (.mul 2 (.v 6)))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 13)) (.mul 4 (.v 4))) (.v 18))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 0)) (.mul 3 (.v 12))) (.v 7)) (.mul 13 (.v 1))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 16)))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 4 (.v 9))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 18))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 7))) (.mul 3 (.v 8)))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 9))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 9)))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 4))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr129:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 12))) (.mul 2 (.v 0)))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.add (.k 1) (.v 10))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr134:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 3)) (.mul 1 (.v 1))) (.mul 9 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 6))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr137:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 4)) (.v 3)) (.mul 2 (.v 15))) (.mul 2 (.v 2)))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 16))) (.v 17))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 8))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 5)) (.v 11)) (.k 0))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 16)) (.v 10)) (.v 14))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 17))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.add (.k 1) (.v 13))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.v 5) (.v 6))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 7))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 7)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr148:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 12)) (.mul 1 (.v 7))) (.mul 9 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 3 (.v 9))) (.mul 1 (.v 15))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 6)) (.v 17))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 10))) (.v 3))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 7))) (.v 2))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 4))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 9)))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 10)) (.v 14)) (.v 16))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr157:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.add (.v 10) (.v 11))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 12)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.v 8))) (.v 14))
private noncomputable def fr162:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 12))) (.mul 9 (.v 2))) (.mul 4 (.v 15))) (.mul 2 (.v 7))) (.mul 3 (.v 6))) (.mul 1 (.v 16))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr163:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 17))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.add (.add (.add (.v 18) (.v 12)) (.mul 2 (.v 6))) (.mul 2 (.v 8)))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 11)) (.v 19))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 12))) (.v 2))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 5)) (.mul 3 (.v 18))) (.v 1)) (.mul 13 (.v 2))) (.mul 2 (.v 13))) (.mul 4 (.v 17))) (.mul 2 (.v 10)))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 6))) (.v 4))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 13)) (.v 6)))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.add (.v 7) (.v 8))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 10)) (.mul 2 (.v 11))) (.v 3)) (.mul 2 (.v 5))) (.v 12))
private noncomputable def fr176:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 10))) (.mul 9 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 3 (.v 3))) (.mul 1 (.v 14))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr177:FQ.R:=.le (.k 0) (.add (.add (.add (.v 15) (.v 10)) (.mul 2 (.v 3))) (.mul 2 (.v 5)))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 8)) (.v 16))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr180:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 0))) (.mul 3 (.v 10))) (.v 2))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 1)) (.mul 3 (.v 15))) (.v 9)) (.mul 13 (.v 2))) (.mul 2 (.v 11))) (.mul 4 (.v 17))) (.mul 2 (.v 7)))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 2 (.v 0)))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 11)) (.v 3)))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 17))) (.mul 1 (.v 3))))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 6)) (.mul 2 (.v 3))) (.v 7)) (.mul 2 (.v 0))) (.v 12))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 13))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 8)) (.v 14))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 15))) (.mul 3 (.v 6))) (.v 10))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 15)))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 3) (.mul 4 (.v 4))) (.mul 1 (.v 7))))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 2))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 4 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 8)) (.mul 2 (.v 5))) (.v 2)) (.mul 2 (.v 3))) (.v 10))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 9)) (.v 11))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr204:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 12))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 5) (.mul 4 (.v 6))) (.mul 1 (.v 2))))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 2))) (.v 7))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 8)) (.v 9))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 4))) (.v 7))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 2)) (.v 3)))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 2) (.mul 4 (.v 10))) (.mul 1 (.v 3))))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 2)) (.mul 2 (.v 6))) (.v 3)) (.mul 2 (.v 0))) (.v 7))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 4)) (.v 8))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 10))) (.mul 3 (.v 2))) (.v 11))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 10)))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 9))) (.mul 1 (.v 3))))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.add (.v 1) (.k 1))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.k 3))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 1))) (.v 0))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 1)) (.v 2)))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 1) (.mul 4 (.v 0))) (.mul 1 (.v 2))))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 5)))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 4)) (.mul 2 (.v 7))) (.v 2)) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 5)) (.v 10))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 7)) (.v 2)))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 11))) (.mul 1 (.v 2))))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 1))) (.v 5))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.add (.v 6) (.v 7))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 6)) (.v 10))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 9)) (.mul 2 (.v 11))) (.v 5)) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr239:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 9))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 3 (.v 5))) (.mul 1 (.v 16))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 18))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.add (.add (.add (.v 19) (.v 9)) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 7)) (.v 20))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.v 20)
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 8))) (.mul 3 (.v 9))) (.v 1))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 19)) (.mul 2 (.v 0))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 10)))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 5))) (.v 3))
private noncomputable def fr249:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 11)) (.v 5)))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 4 (.v 18))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 12)) (.v 15)) (.v 17))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 0) (.v 4)) (.v 5)) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 1))) (.v 10))
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 4))
private noncomputable def fr256:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 12)) (.v 13)) (.v 8))
private noncomputable def fr257:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 9)) (.mul 1 (.v 4))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 5))) (.mul 3 (.v 10))) (.mul 1 (.v 15))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr258:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 17))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.add (.add (.add (.v 18) (.v 4)) (.mul 2 (.v 10))) (.mul 2 (.v 7)))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 11))) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 18)) (.mul 2 (.v 0))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 13)))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 3))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 6)) (.v 10)))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 4 (.v 17))) (.mul 1 (.v 10))) (.k 4))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 7)) (.v 5)) (.v 16))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 10)) (.mul 2 (.v 11))) (.v 3)) (.mul 2 (.v 4))) (.v 12))
private noncomputable def fr269:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 10))) (.mul 9 (.v 2))) (.mul 4 (.v 13))) (.mul 2 (.v 5))) (.mul 3 (.v 3))) (.mul 1 (.v 14))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr270:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 5)) (.mul 2 (.v 11))) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 8)) (.v 15))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.add (.k 1) (.v 7))
private noncomputable def fr274:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 4))) (.mul 9 (.v 2))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 3 (.v 3))) (.mul 1 (.v 7))) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr275:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.v 6)) (.v 9)) (.v 10))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.mul 2 (.v 0))) (.mul 3 (.v 4))) (.v 2))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 2))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 7) (.v 9)) (.v 6)) (.v 10))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.k 1) (.v 8))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 4))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 14)) (.mul 2 (.v 3))) (.mul 2 (.v 7))) (.mul 2 (.v 0)))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 16))) (.mul 3 (.v 6))) (.v 10))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 16)))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 6))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 11)) (.mul 2 (.v 5))) (.mul 2 (.v 2))) (.mul 2 (.v 3)))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 9)) (.v 12))
private noncomputable def fr288:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 13))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 13)))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.add (.v 3) (.v 4))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 7) (.v 6)) (.mul 2 (.v 8))) (.v 2)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr293:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 6))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 2))) (.mul 1 (.v 13))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr294:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 15))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 12)) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 4)) (.v 16))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 5))) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 2)))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 4 (.v 15))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 9)) (.v 12)) (.v 14))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 2))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.add (.sub (.v 3) (.v 6)) (.v 0))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 2))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 3))) (.v 8))
private noncomputable def fr307:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 2))
private noncomputable def fr308:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 9)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 10)) (.v 11))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 5))) (.v 8))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 3)) (.v 4)))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 4))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 5))) (.mul 2 (.v 3))) (.mul 2 (.v 6)))
private noncomputable def fr314:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 7) (.v 5)) (.mul 2 (.v 8))) (.v 3)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr315:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 11)) (.mul 2 (.v 8))) (.mul 2 (.v 3))) (.mul 2 (.v 9)))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 6)) (.v 12))
private noncomputable def fr317:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.v 2))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 1))) (.mul 2 (.v 2))) (.mul 2 (.v 3)))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 1)) (.mul 2 (.v 5))) (.v 2)) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 8)) (.mul 2 (.v 5))) (.mul 2 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 3)) (.v 9))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 10))) (.mul 3 (.v 1))) (.v 11))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 10)))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 1))) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 1)) (.mul 2 (.v 6))) (.v 3)) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 9))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 11))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def fr330:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 10))) (.mul 1 (.v 3))))
private noncomputable def fr331:FQ.R:=.le (.k 0) (.add (.v 2) (.k 1))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 6))) (.mul 2 (.v 2))) (.mul 2 (.v 4)))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 4)) (.v 15))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr335:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 5)) (.mul 2 (.v 10))) (.mul 2 (.v 6))) (.mul 2 (.v 11)))
private noncomputable def fr336:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 10)) (.mul 2 (.v 12))) (.v 6)) (.mul 2 (.v 8))) (.v 13))
private noncomputable def fr337:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 10))) (.mul 9 (.v 2))) (.mul 4 (.v 14))) (.mul 2 (.v 7))) (.mul 3 (.v 6))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr338:FQ.R:=.le (.k 0) (.add (.add (.add (.v 18) (.v 10)) (.mul 2 (.v 6))) (.mul 2 (.v 8)))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 11)) (.v 19))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 8))) (.v 3))
private noncomputable def fr341:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 10))) (.v 2))
private noncomputable def fr342:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 5)) (.mul 3 (.v 18))) (.v 1)) (.mul 13 (.v 2))) (.mul 2 (.v 12))) (.mul 4 (.v 17))) (.mul 2 (.v 16)))
private noncomputable def fr343:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr344:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 12)) (.v 6)))
private noncomputable def fr345:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 6))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 6)) (.v 3))
private noncomputable def fr348:FQ.R:=.le (.k 0) (.add (.v 11) (.v 12))
private noncomputable def fr349:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 13))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 13)) (.mul 2 (.v 10))) (.v 5)) (.mul 2 (.v 8))) (.v 14))
private noncomputable def fr351:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 7))) (.mul 3 (.v 5))) (.mul 1 (.v 16))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr352:FQ.R:=.le (.k 0) (.add (.add (.add (.v 17) (.v 13)) (.mul 2 (.v 5))) (.mul 2 (.v 8)))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 12)) (.v 18))
private noncomputable def fr354:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 19))) (.mul 3 (.v 13))) (.v 1))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr356:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 4)) (.mul 3 (.v 17))) (.v 0)) (.mul 13 (.v 1))) (.mul 2 (.v 10))) (.mul 4 (.v 20))) (.mul 2 (.v 11)))
private noncomputable def fr357:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.mul 2 (.v 19)))
private noncomputable def fr358:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 10)) (.v 5)))
private noncomputable def fr359:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 20))) (.mul 1 (.v 5))))
private noncomputable def fr360:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 6)) (.v 7)) (.v 8))
private noncomputable def fr361:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 9))) (.mul 9 (.v 1))) (.mul 4 (.v 10))) (.mul 2 (.v 6))) (.mul 3 (.v 5))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr362:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 13))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.add (.add (.add (.v 14) (.v 9)) (.mul 2 (.v 5))) (.mul 2 (.v 7)))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 4)) (.mul 3 (.v 14))) (.v 0)) (.mul 13 (.v 1))) (.mul 2 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 12)))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 15)) (.v 5)))
private noncomputable def fr367:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 15) (.mul 4 (.v 13))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr368:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.add (.k 1) (.v 12))
private noncomputable def fr370:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 5)) (.mul 2 (.v 4))) (.mul 2 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 8) (.v 4)) (.mul 2 (.v 9))) (.v 6)) (.mul 2 (.v 0))) (.v 10))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 6))) (.mul 2 (.v 0)))
private noncomputable def fr374:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 7)) (.v 11))
private noncomputable def fr375:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 12))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr377:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr378:FQ.R:=.le (.k 0) (.add (.v 4) (.v 5))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 5)))
private noncomputable def fr381:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 8) (.v 7)) (.mul 2 (.v 9))) (.v 2)) (.mul 2 (.v 3))) (.v 10))
private noncomputable def fr382:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 2))) (.mul 1 (.v 13))) (.mul 1 (.v 4))) (.k 0)
private noncomputable def fr383:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 5)) (.v 15))
private noncomputable def fr384:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 6))) (.mul 3 (.v 7))) (.v 1))
private noncomputable def fr385:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 9)) (.v 2)))
private noncomputable def fr387:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 3)) (.v 12)) (.v 14))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 0)) (.v 1)) (.v 2))
private noncomputable def fr389:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 2 (.v 6))) (.mul 2 (.v 8))) (.mul 2 (.v 4)))
private noncomputable def fr390:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 6))) (.mul 9 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 0))) (.mul 3 (.v 8))) (.mul 1 (.v 11))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr391:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr394:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 1)))
private noncomputable def fr395:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 13))) (.mul 2 (.v 2))) (.mul 2 (.v 8)))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 14))
private noncomputable def fr398:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 9))) (.v 13)) (.mul 4 (.v 10))) (.mul 2 (.v 4))) (.mul 2 (.v 14)))
private noncomputable def fr399:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 5))) (.mul 3 (.v 2))) (.mul 1 (.v 16))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr400:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 11))
private noncomputable def fr401:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 8)) (.mul 2 (.v 1))) (.mul 2 (.v 9))) (.mul 2 (.v 2)))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.v 9)) (.v 11))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 6)) (.v 3))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.add (.v 13) (.v 14))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 15))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 4) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 2 (.v 8))) (.mul 2 (.v 5))) (.mul 2 (.v 14)))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 18))
private noncomputable def fr410:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 0))) (.v 8)) (.mul 4 (.v 12))) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def fr411:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 8))) (.mul 9 (.v 1))) (.mul 4 (.v 19))) (.mul 2 (.v 10))) (.mul 3 (.v 5))) (.mul 1 (.v 20))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr412:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 15))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.neg (.v 19))
private noncomputable def fr414:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 12) (.mul 4 (.v 16))) (.mul 1 (.v 5))))
private noncomputable def fr415:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 20) (.v 9)) (.v 10)) (.v 11))
private noncomputable def fr416:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 5)) (.v 6)) (.mul 2 (.v 1))) (.mul 2 (.v 7))) (.mul 2 (.v 2)))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 10))) (.v 4)) (.v 3))
private noncomputable def fr419:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 13))
private noncomputable def fr420:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 14) (.mul 2 (.v 0))) (.mul 4 (.v 10))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr421:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 14) (.mul 2 (.v 6))) (.mul 2 (.v 17))) (.mul 2 (.v 12)))
private noncomputable def fr422:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 18))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 0))) (.v 6)) (.mul 4 (.v 10))) (.mul 2 (.v 7))) (.mul 2 (.v 18)))
private noncomputable def fr424:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 14)) (.mul 1 (.v 6))) (.mul 9 (.v 1))) (.mul 4 (.v 19))) (.mul 2 (.v 8))) (.mul 3 (.v 17))) (.mul 1 (.v 20))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr425:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 6))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 13))) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr427:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 19))
private noncomputable def fr428:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 15))) (.mul 1 (.v 17))))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 20) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 8))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 7)))
private noncomputable def fr435:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 8))) (.mul 9 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr436:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 12)) (.v 2)))
private noncomputable def fr437:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 12) (.mul 4 (.v 11))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr438:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 10) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr439:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr440:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 11))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.v 5)) (.v 7))
private noncomputable def fr442:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 8))) (.v 4)) (.v 3))
private noncomputable def fr443:FQ.R:=.le (.k 0) (.add (.v 9) (.v 10))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 11) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr445:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 10)))
private noncomputable def fr446:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 14)) (.mul 2 (.v 8))) (.v 15)) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr447:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 14))) (.mul 9 (.v 1))) (.mul 4 (.v 17))) (.mul 2 (.v 6))) (.mul 3 (.v 15))) (.mul 1 (.v 18))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr448:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 12))
private noncomputable def fr449:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 10)) (.v 19))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 15))) (.v 3))
private noncomputable def fr451:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr452:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr453:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 14))) (.mul 9 (.v 1))) (.mul 4 (.v 16))) (.mul 2 (.v 5))) (.mul 3 (.v 15))) (.mul 1 (.v 17))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr454:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fr456:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 6))) (.mul 9 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 1))) (.mul 3 (.v 8))) (.mul 1 (.v 11))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr457:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 0)) (.v 1)) (.v 2))
private noncomputable def fr458:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr459:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 10)) (.v 9)) (.v 11))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr461:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr462:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 8))) (.mul 9 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 4))) (.mul 3 (.v 2))) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr463:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 10) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr464:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fr465:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 14))) (.mul 9 (.v 1))) (.mul 4 (.v 16))) (.mul 2 (.v 6))) (.mul 3 (.v 15))) (.mul 1 (.v 17))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr466:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr467:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 6))
private noncomputable def fr468:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 7) (.v 4)) (.mul 2 (.v 8))) (.v 9)) (.mul 2 (.v 2))) (.v 5))
private noncomputable def fr469:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 4))) (.mul 9 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 3 (.v 9))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr470:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 7)) (.mul 2 (.v 11))) (.mul 4 (.v 8))) (.v 15))
private noncomputable def fr471:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr472:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 2))) (.v 15))
private noncomputable def fr473:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 4)) (.v 1)) (.v 8)) (.v 2)) (.v 6))
private noncomputable def fr474:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 0))) (.mul 3 (.v 4))) (.v 11))
private noncomputable def fr475:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 16))
private noncomputable def fr476:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 8) (.mul 4 (.v 18))) (.mul 1 (.v 9))))
private noncomputable def fr477:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr478:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.add (.k 1) (.v 14))
private noncomputable def fr480:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 5))
private noncomputable def fr481:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 5))) (.mul 9 (.v 2))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 3 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr482:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 13))
private noncomputable def fr483:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.v 3))
private noncomputable def fr484:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.v 2))
private noncomputable def fr485:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 15)) (.v 9)))
private noncomputable def fr486:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 15) (.mul 4 (.v 13))) (.mul 1 (.v 9))) (.k 4))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 10) (.v 14)) (.v 8)) (.v 12))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.add (.k 1) (.v 11))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 11))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 12)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.v 8))) (.v 10))
private noncomputable def fr492:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 12))) (.mul 9 (.v 2))) (.mul 4 (.v 15))) (.mul 2 (.v 7))) (.mul 3 (.v 6))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr493:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 10)) (.v 14)) (.v 19))
private noncomputable def fr495:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 12)) (.v 7)) (.v 13)) (.v 8)) (.v 11))
private noncomputable def fr496:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 18))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.add (.k 1) (.v 17))
private noncomputable def fr498:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 13)) (.mul 1 (.v 14))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 5))) (.mul 3 (.v 16))) (.mul 1 (.v 17))) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr499:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.mul 2 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 10)) (.v 12)) (.v 20))
private noncomputable def fr501:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 14)) (.v 5)) (.v 8)) (.v 6)) (.v 11))
private noncomputable def fr502:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 14)) (.mul 2 (.v 8))) (.v 16)) (.mul 2 (.v 6))) (.v 10))
private noncomputable def fr503:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 9))) (.mul 3 (.v 14))) (.v 1))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 19))
private noncomputable def fr505:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr506:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.mul 2 (.v 9)))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 0))
private noncomputable def fr508:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 16)))
private noncomputable def fr509:FQ.R:=.le (.k 0) (.add (.k 1) (.v 18))
private noncomputable def fr510:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 2 (.v 1))) (.k 1))
private noncomputable def fr511:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr512:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 9))
private noncomputable def fr513:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 15))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 16)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 17))
private noncomputable def fr516:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 16) (.mul 2 (.v 0))) (.v 19)) (.mul 4 (.v 8))) (.mul 2 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr518:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 19))) (.mul 9 (.v 1))) (.mul 4 (.v 20))) (.mul 2 (.v 6))) (.mul 3 (.v 21))) (.mul 1 (.v 22))) (.mul 1 (.v 23))) (.k 0)
private noncomputable def fr519:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 19))
private noncomputable def fr520:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 14)) (.v 18)) (.v 10))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 19)) (.v 6)) (.v 8)) (.v 5)) (.v 15))
private noncomputable def fr522:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr523:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 8) (.mul 4 (.v 12))) (.mul 1 (.v 21))))
private noncomputable def fr524:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 22) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr525:FQ.R:=.le (.k 0) (.add (.k 1) (.v 23))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr527:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 13))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr529:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 15)) (.mul 2 (.v 9))) (.v 16)) (.mul 2 (.v 6))) (.v 12))
private noncomputable def fr530:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 17))
private noncomputable def fr531:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 15)) (.mul 4 (.v 9))) (.mul 2 (.v 6))) (.mul 2 (.v 17)))
private noncomputable def fr532:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 15))) (.mul 9 (.v 2))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.mul 3 (.v 16))) (.mul 1 (.v 19))) (.mul 1 (.v 20))) (.k 0)
private noncomputable def fr533:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.v 3))
private noncomputable def fr534:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 15)) (.v 5)) (.v 9)) (.v 6)) (.v 13))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 15))) (.v 2))
private noncomputable def fr536:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private noncomputable def fr537:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 16))) (.v 4))
private noncomputable def fr538:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.k 0))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 9) (.mul 4 (.v 10))) (.mul 1 (.v 16))))
private noncomputable def fr540:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fr541:FQ.R:=.le (.k 0) (.add (.k 1) (.v 20))
private noncomputable def fr542:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 6)) (.v 3))
private noncomputable def fr543:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 8))
private noncomputable def fr544:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 4) (.mul 2 (.v 0))) (.mul 4 (.v 7))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 11))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr546:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 11))
private noncomputable def fr547:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 9))) (.mul 1 (.v 5))))
private noncomputable def fr548:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 8))
private noncomputable def fr549:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 10)) (.mul 2 (.v 11))) (.v 3)) (.mul 2 (.v 5))) (.v 7))
private noncomputable def fr550:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 10))) (.mul 9 (.v 2))) (.mul 4 (.v 12))) (.mul 2 (.v 4))) (.mul 3 (.v 3))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr551:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.v 15))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 10)) (.v 4)) (.v 11)) (.v 5)) (.v 8))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 16))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr556:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.k 0))
private noncomputable def fr557:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 18))) (.mul 1 (.v 3))))
private noncomputable def fr558:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr559:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr560:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 5))
private noncomputable def fr561:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.v 7)) (.v 8))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 5)) (.v 4))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 14))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 15)) (.mul 2 (.v 9))) (.v 16)) (.mul 2 (.v 7))) (.v 13))
private noncomputable def fr566:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 15))) (.mul 9 (.v 2))) (.mul 4 (.v 17))) (.mul 2 (.v 6))) (.mul 3 (.v 16))) (.mul 1 (.v 18))) (.mul 1 (.v 19))) (.k 0)
private noncomputable def fr567:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 15)) (.v 6)) (.v 9)) (.v 7)) (.v 14))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 9) (.mul 4 (.v 11))) (.mul 1 (.v 16))))
private noncomputable def fr569:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def fr570:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.add (.k 1) (.v 19))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 0)) (.mul 2 (.v 1))) (.mul 4 (.v 4))) (.v 2))
private noncomputable def fr573:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 4)) (.v 5)))
private noncomputable def fr574:FQ.R:=.le (.k 0) (.add (.v 10) (.k 1))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 6) (.mul 2 (.v 1))) (.mul 4 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr576:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 11))) (.mul 9 (.v 2))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr577:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 18)) (.v 10)) (.v 5))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 11)) (.mul 2 (.v 7))) (.v 14)) (.mul 2 (.v 19))) (.v 18))
private noncomputable def fr579:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 11))) (.v 2))
private noncomputable def fr580:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 4))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 7)) (.v 14)))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 8))) (.mul 1 (.v 14))))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 19)) (.v 13)) (.v 17))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.add (.k 1) (.v 16))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 10)))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 16)) (.mul 2 (.v 8))) (.v 17)) (.mul 2 (.v 5))) (.v 14))
private noncomputable def fr587:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 16))) (.mul 9 (.v 1))) (.mul 4 (.v 18))) (.mul 2 (.v 6))) (.mul 3 (.v 17))) (.mul 1 (.v 19))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr588:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 16)) (.v 6)) (.v 8)) (.v 5)) (.v 15))
private noncomputable def fr589:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 8) (.mul 4 (.v 12))) (.mul 1 (.v 17))))
private noncomputable def fr590:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 8) (.mul 4 (.v 12))) (.mul 1 (.v 15))))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.add (.v 11) (.k 1))
private noncomputable def fr593:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 9) (.mul 2 (.v 0))) (.mul 4 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr594:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 8)))
private noncomputable def fr595:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 9)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 4))) (.mul 3 (.v 14))) (.mul 1 (.v 16))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr596:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 3))
private noncomputable def fr597:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 10)) (.v 14)))
private noncomputable def fr598:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 11))) (.mul 1 (.v 14))))
private noncomputable def fr599:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 10))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 5))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr600:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 16))
private noncomputable def fr601:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 7)) (.v 9)) (.v 6))
private noncomputable def fr602:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 10)) (.v 12)) (.v 17)) (.v 18)) (.v 8))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 17)) (.v 5)))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 17) (.mul 4 (.v 16))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 18)) (.v 12)) (.v 15))
private noncomputable def fr606:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 10))) (.mul 9 (.v 2))) (.mul 4 (.v 11))) (.mul 2 (.v 7))) (.mul 3 (.v 6))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr607:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr608:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr609:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr610:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 5))) (.mul 9 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 0))) (.mul 3 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr611:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 11)) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr612:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.mul 2 (.v 3))) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr613:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 3)))
private noncomputable def fr614:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private noncomputable def fr615:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 13)) (.k 1))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 12) (.mul 4 (.v 14))) (.mul 1 (.v 8))))
private noncomputable def fr617:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr618:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 6))
private noncomputable def fr619:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr620:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 8))
private noncomputable def fr621:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 5) (.mul 4 (.v 11))) (.mul 1 (.v 9))))
private noncomputable def fr624:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 4) (.mul 2 (.v 0))) (.mul 4 (.v 10))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr625:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 2 (.v 16))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr626:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 17))
private noncomputable def fr627:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 18) (.mul 2 (.v 0))) (.v 16)) (.mul 4 (.v 10))) (.mul 2 (.v 8))) (.mul 2 (.v 17)))
private noncomputable def fr628:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 16))) (.mul 9 (.v 1))) (.mul 4 (.v 19))) (.mul 2 (.v 7))) (.mul 3 (.v 5))) (.mul 1 (.v 20))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr629:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 21)) (.v 12)) (.v 13))
private noncomputable def fr630:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 16)) (.mul 2 (.v 10))) (.v 5)) (.mul 2 (.v 8))) (.v 21))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 4)) (.mul 3 (.v 18))) (.v 0)) (.mul 13 (.v 1))) (.mul 2 (.v 10))) (.mul 4 (.v 14))) (.mul 2 (.v 11)))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 14))) (.mul 1 (.v 5))))
private noncomputable def fr633:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 20) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr634:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr635:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 12)) (.mul 2 (.v 10))) (.v 5)) (.mul 2 (.v 8))) (.v 13))
private noncomputable def fr636:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 12))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 7))) (.mul 3 (.v 5))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr637:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 12)) (.v 7)) (.v 10)) (.v 8)) (.v 14))
private noncomputable def fr638:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 11))) (.mul 3 (.v 12))) (.v 1))
private noncomputable def fr639:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 18))) (.mul 1 (.v 5))))
private noncomputable def fr640:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 6))) (.v 3))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 7))) (.v 4))
private noncomputable def fr642:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 6)) (.v 7)))
private noncomputable def fr643:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 7))
private noncomputable def fr644:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 11))) (.mul 2 (.v 4))) (.mul 2 (.v 6)))
private noncomputable def fr645:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 10))) (.mul 9 (.v 1))) (.mul 4 (.v 12))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr646:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 1))) (.mul 4 (.v 11))) (.v 15))
private noncomputable def fr647:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr648:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 10)) (.v 3)) (.v 11)) (.v 4)) (.v 7))
private noncomputable def fr649:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 0)) (.mul 3 (.v 8))) (.v 9)) (.mul 13 (.v 1))) (.mul 2 (.v 11))) (.mul 4 (.v 18))) (.mul 2 (.v 14)))
private noncomputable def fr650:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 18))) (.mul 1 (.v 2))))
private noncomputable def fr651:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr652:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 12))) (.mul 9 (.v 1))) (.mul 4 (.v 13))) (.mul 2 (.v 5))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr653:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr654:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 19)) (.v 10)) (.v 18))
private noncomputable def fr655:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 12)) (.mul 2 (.v 8))) (.v 14)) (.mul 2 (.v 6))) (.v 19))
private noncomputable def fr656:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 9))) (.mul 3 (.v 12))) (.v 1))
private noncomputable def fr657:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 17))
private noncomputable def fr658:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.mul 2 (.v 9)))
private noncomputable def fr659:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 14)))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 10))) (.mul 2 (.v 5))) (.mul 2 (.v 11)))
private noncomputable def fr662:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 10))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 12)) (.v 11)) (.v 9))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 10)) (.mul 2 (.v 7))) (.v 5)) (.mul 2 (.v 13))) (.v 12))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 15)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr666:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 13))
private noncomputable def fr667:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 15) (.mul 2 (.v 1))) (.v 16)) (.mul 4 (.v 9))) (.mul 2 (.v 7))) (.mul 2 (.v 13)))
private noncomputable def fr668:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 16))) (.mul 9 (.v 2))) (.mul 4 (.v 17))) (.mul 2 (.v 6))) (.mul 3 (.v 18))) (.mul 1 (.v 19))) (.mul 1 (.v 20))) (.k 0)
private noncomputable def fr669:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 16)) (.v 6)) (.v 9)) (.v 7)) (.v 14))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 16))) (.v 2))
private noncomputable def fr671:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr672:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 9) (.mul 4 (.v 11))) (.mul 1 (.v 18))))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr674:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr675:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 1))
private noncomputable def fr676:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 7) (.v 10)) (.v 6)) (.v 9))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 6))) (.v 5)) (.v 4))
private noncomputable def fr678:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 6))) (.mul 4 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr679:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.sub (.sub (.v 10) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 8))) (.mul 1 (.v 11))))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.add (.v 7) (.k 1))
private noncomputable def fr683:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr684:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 5)) (.mul 2 (.v 7))) (.mul 2 (.v 6))) (.mul 2 (.v 8)))
private noncomputable def fr685:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 9))
private noncomputable def fr686:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 10)) (.v 6)))
private noncomputable def fr687:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 10) (.mul 4 (.v 9))) (.mul 1 (.v 6))) (.k 4))
private noncomputable def fr688:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 9))
private noncomputable def fr689:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 10))) (.mul 2 (.v 2))) (.mul 2 (.v 7)))
private noncomputable def fr690:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 1))) (.mul 3 (.v 12)))
private noncomputable def fr691:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 13))) (.v 10)) (.mul 4 (.v 14))) (.mul 2 (.v 4))) (.mul 2 (.v 8)))
private noncomputable def fr692:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 10))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 16))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr693:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 13)) (.v 10)) (.v 3)) (.v 14)) (.v 4)) (.v 9))
private noncomputable def fr694:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.k 0))
private noncomputable def fr695:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 14)) (.v 2)))
private noncomputable def fr696:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr697:FQ.R:=.le (.k 0) (.add (.k 1) (.v 6))
private noncomputable def fr698:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 11))
private noncomputable def fr699:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 13) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr700:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 13) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 10)))
private noncomputable def fr701:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 18)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr702:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 19))
private noncomputable def fr703:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 18) (.mul 2 (.v 0))) (.v 16)) (.mul 4 (.v 8))) (.mul 2 (.v 5))) (.mul 2 (.v 19)))
private noncomputable def fr704:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 13)) (.mul 1 (.v 16))) (.mul 9 (.v 1))) (.mul 4 (.v 20))) (.mul 2 (.v 6))) (.mul 3 (.v 17))) (.mul 1 (.v 21))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr705:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 14))
private noncomputable def fr706:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 16))
private noncomputable def fr707:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 22)) (.v 10)) (.v 12))
private noncomputable def fr708:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 16)) (.mul 2 (.v 8))) (.v 17)) (.mul 2 (.v 5))) (.v 22))
private noncomputable def fr709:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 17))) (.v 3))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 21) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 0))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr712:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 4))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr713:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 10))
private noncomputable def fr714:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 18)) (.v 12)) (.v 7))
private noncomputable def fr715:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 13)) (.mul 2 (.v 9))) (.v 15)) (.mul 2 (.v 5))) (.v 18))
private noncomputable def fr716:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 9)) (.v 15)))
private noncomputable def fr717:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.mul 2 (.v 11))) (.k 1))
private noncomputable def fr718:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 5) (.mul 2 (.v 0))) (.mul 4 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr719:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr720:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 9))) (.mul 9 (.v 1))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 3 (.v 10))) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.k 0)
private noncomputable def fr721:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 7))
private noncomputable def fr722:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 11)) (.v 4))
private noncomputable def fr723:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 9)) (.mul 2 (.v 6))) (.v 10)) (.mul 2 (.v 18))) (.v 17))
private noncomputable def fr724:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 18)) (.v 13)) (.v 16))
private noncomputable def fr725:FQ.R:=.le (.k 0) (.add (.k 1) (.v 15))
private noncomputable def fr726:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 0)) (.mul 3 (.v 8))) (.v 9)) (.mul 13 (.v 1))) (.mul 2 (.v 11))) (.mul 4 (.v 16))) (.mul 2 (.v 14)))
private noncomputable def fr727:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 1))
private noncomputable def fr728:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 16))) (.mul 1 (.v 2))))
private noncomputable def fr729:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 15))
private noncomputable def fr730:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr731:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 10)) (.mul 2 (.v 8))) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr732:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 8))) (.mul 9 (.v 1))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 3 (.v 11))) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.k 0)
private noncomputable def fr733:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 12)) (.v 9))
private noncomputable def fr734:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 8)) (.mul 2 (.v 18))) (.v 11)) (.mul 2 (.v 5))) (.v 17))
private noncomputable def fr735:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 7))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 11))) (.v 3))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 18)) (.v 11)))
private noncomputable def fr738:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 18) (.mul 4 (.v 16))) (.mul 1 (.v 11))) (.k 4))
private noncomputable def fr739:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr740:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 4))) (.mul 9 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 1))) (.mul 3 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr741:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr742:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.mul 2 (.v 0))) (.mul 3 (.v 4))) (.v 6))
private noncomputable def fr743:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 14))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 12) (.mul 4 (.v 16))) (.mul 1 (.v 8))))
private noncomputable def fr745:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 6))) (.v 13))
private noncomputable def fr747:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 1)))
private noncomputable def fr748:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 4)) (.v 3))
private noncomputable def fr749:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 0))) (.v 11)) (.mul 4 (.v 9))) (.mul 2 (.v 7))) (.mul 2 (.v 12)))
private noncomputable def fr752:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 14)) (.mul 1 (.v 11))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 6))) (.mul 3 (.v 16))) (.mul 1 (.v 17))) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr753:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 11)) (.v 6)) (.v 9)) (.v 7)) (.v 13))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.v 1))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 9) (.mul 4 (.v 19))) (.mul 1 (.v 16))))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr758:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 6)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 3)))
private noncomputable def fr759:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.v 8)) (.v 10))
private noncomputable def fr760:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 5)) (.v 4))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 7)) (.mul 4 (.v 11))) (.mul 2 (.v 8))) (.mul 2 (.v 12)))
private noncomputable def fr762:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 14)) (.mul 1 (.v 7))) (.mul 9 (.v 2))) (.mul 4 (.v 15))) (.mul 2 (.v 9))) (.mul 3 (.v 16))) (.mul 1 (.v 17))) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr763:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.v 3))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 7)) (.v 9)) (.v 11)) (.v 8)) (.v 13))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 14) (.mul 2 (.v 2))) (.v 3)) (.k 1))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 19))) (.mul 1 (.v 16))))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 8)) (.v 9)) (.v 10))
private noncomputable def fr768:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 5))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr769:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 16)) (.v 9)) (.v 8))
private noncomputable def fr770:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 7)) (.mul 2 (.v 17))) (.v 5)) (.mul 2 (.v 18))) (.v 16))
private noncomputable def fr771:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 3 (.v 7))) (.v 1))
private noncomputable def fr772:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 17) (.mul 4 (.v 15))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr773:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 18)) (.v 11)) (.v 14))
private noncomputable def fr774:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 17)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr775:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 18))
private noncomputable def fr776:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 17) (.mul 2 (.v 0))) (.v 16)) (.mul 4 (.v 10))) (.mul 2 (.v 7))) (.mul 2 (.v 18)))
private noncomputable def fr777:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 16))) (.mul 9 (.v 1))) (.mul 4 (.v 19))) (.mul 2 (.v 8))) (.mul 3 (.v 5))) (.mul 1 (.v 20))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr778:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 16)) (.mul 2 (.v 10))) (.v 5)) (.mul 2 (.v 7))) (.v 21))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr780:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr781:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr782:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 13) (.mul 2 (.v 0))) (.v 16)) (.mul 4 (.v 8))) (.mul 2 (.v 6))) (.mul 2 (.v 14)))
private noncomputable def fr783:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 16))) (.mul 9 (.v 1))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.mul 3 (.v 18))) (.mul 1 (.v 19))) (.mul 1 (.v 20))) (.k 0)
private noncomputable def fr784:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 4))
private noncomputable def fr785:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 21)) (.v 15)) (.v 9))
private noncomputable def fr786:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 16)) (.mul 2 (.v 8))) (.v 18)) (.mul 2 (.v 6))) (.v 21))
private noncomputable def fr787:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 18))) (.v 3))
private noncomputable def fr788:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 18)))
private noncomputable def fr789:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 14))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 5))) (.mul 3 (.v 16))) (.mul 1 (.v 17))) (.mul 1 (.v 18))) (.k 0)
private noncomputable def fr790:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 19)) (.v 13)) (.v 9))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 14)) (.mul 2 (.v 8))) (.v 16)) (.mul 2 (.v 6))) (.v 19))
private noncomputable def fr792:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 16))) (.v 3))
private noncomputable def fr793:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 12))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 8))) (.mul 3 (.v 5))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr794:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 18)) (.v 14)) (.v 13))
private noncomputable def fr795:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 12)) (.mul 2 (.v 10))) (.v 5)) (.mul 2 (.v 7))) (.v 18))
private noncomputable def fr796:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr797:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 4))) (.mul 3 (.v 2))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr798:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 7))
private noncomputable def fr799:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr800:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr801:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr802:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 12) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 10)))
private noncomputable def fr803:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 18))
private noncomputable def fr804:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 17) (.mul 2 (.v 0))) (.v 15)) (.mul 4 (.v 8))) (.mul 2 (.v 5))) (.mul 2 (.v 18)))
private noncomputable def fr805:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 12)) (.mul 1 (.v 15))) (.mul 9 (.v 1))) (.mul 4 (.v 19))) (.mul 2 (.v 6))) (.mul 3 (.v 16))) (.mul 1 (.v 20))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr806:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 21)) (.v 10)) (.v 11))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 15)) (.mul 2 (.v 8))) (.v 16)) (.mul 2 (.v 5))) (.v 21))
private noncomputable def fr808:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 20) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr809:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 11))) (.mul 9 (.v 1))) (.mul 4 (.v 12))) (.mul 2 (.v 6))) (.mul 3 (.v 5))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr810:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 15)) (.v 10)) (.v 9))
private noncomputable def fr811:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 11)) (.mul 2 (.v 16))) (.v 5)) (.mul 2 (.v 7))) (.v 15))
private noncomputable def fr812:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 16)) (.v 5)))
private noncomputable def fr813:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr814:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 7))) (.mul 9 (.v 2))) (.mul 4 (.v 8))) (.mul 2 (.v 5))) (.mul 3 (.v 3))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr815:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr816:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr817:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 5)) (.v 4))
private noncomputable def fr818:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 9) (.mul 2 (.v 1))) (.mul 4 (.v 7))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 9)) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr820:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 16))
private noncomputable def fr821:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 15) (.mul 2 (.v 1))) (.v 12)) (.mul 4 (.v 7))) (.mul 2 (.v 6))) (.mul 2 (.v 16)))
private noncomputable def fr822:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 14)) (.v 8))
private noncomputable def fr823:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 12)) (.mul 2 (.v 7))) (.v 13)) (.mul 2 (.v 6))) (.v 17))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr825:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 10))) (.mul 1 (.v 13))))
private noncomputable def fr826:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 1))) (.mul 4 (.v 6))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr827:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 8)) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 15))
private noncomputable def fr829:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 11)) (.mul 4 (.v 6))) (.mul 2 (.v 16))) (.mul 2 (.v 15)))
private noncomputable def fr830:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 13)) (.v 7))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 11)) (.mul 2 (.v 6))) (.v 12)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 9))) (.mul 1 (.v 12))))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.add (.v 8) (.k 1))
private noncomputable def fr834:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 14))
private noncomputable def fr835:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr836:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 14))) (.mul 9 (.v 1))) (.mul 4 (.v 16))) (.mul 2 (.v 8))) (.mul 3 (.v 5))) (.mul 1 (.v 17))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr837:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 18)) (.v 12)) (.v 15))
private noncomputable def fr838:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 14)) (.mul 2 (.v 10))) (.v 5)) (.mul 2 (.v 7))) (.v 18))
private noncomputable def fr839:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 13))) (.mul 3 (.v 14))) (.v 1))
private noncomputable def fr840:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr841:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr842:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.mul 2 (.v 22))) (.k 1))
private noncomputable def fr843:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 5) (.v 0)) (.v 8)) (.v 22)) (.v 15))
private noncomputable def fr844:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 4) (.mul 2 (.v 0))) (.mul 4 (.v 10))) (.mul 4 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr845:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr846:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 15))) (.mul 9 (.v 1))) (.mul 4 (.v 16))) (.mul 2 (.v 7))) (.mul 3 (.v 5))) (.mul 1 (.v 17))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr847:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.mul 2 (.v 18))) (.k 1))
private noncomputable def fr848:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 8) (.v 0)) (.v 10)) (.v 18)) (.v 15))
private noncomputable def fr849:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr850:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr851:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr852:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 2 (.v 8))) (.mul 2 (.v 11))) (.mul 2 (.v 6)))
private noncomputable def fr853:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 8))) (.mul 9 (.v 0))) (.mul 4 (.v 12))) (.mul 2 (.v 2))) (.mul 3 (.v 11))) (.mul 1 (.v 13))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr854:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 14)) (.v 6)) (.v 9))
private noncomputable def fr855:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 15)) (.v 8)) (.mul 2 (.v 16))) (.v 11)) (.mul 2 (.v 3))) (.v 14))
private noncomputable def fr856:FQ.R:=.le (.k 0) (.sub (.add (.mul 4 (.sub (.add (.add (.add (.v 3) (.v 15)) (.v 16)) (.v 7)) (.v 8))) (.mul 2 (.add (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 15)) (.v 1)) (.v 0)) (.k 1)))) (.v 17))
private noncomputable def fr857:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr858:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 0))) (.v 17))
private noncomputable def fr859:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 8)) (.v 3))
private noncomputable def fr860:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 11) (.mul 2 (.v 0))) (.mul 4 (.v 7))) (.mul 4 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr861:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr862:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 15))
private noncomputable def fr863:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 0))) (.v 17)) (.mul 4 (.v 7))) (.mul 2 (.v 4))) (.mul 2 (.v 15)))
private noncomputable def fr864:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 17))) (.mul 9 (.v 1))) (.mul 4 (.v 18))) (.mul 2 (.v 5))) (.mul 3 (.v 19))) (.mul 1 (.v 20))) (.mul 1 (.v 21))) (.k 0)
private noncomputable def fr865:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 8))
private noncomputable def fr866:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 22)) (.v 16)) (.v 10))
private noncomputable def fr867:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 17)) (.mul 2 (.v 7))) (.v 19)) (.mul 2 (.v 4))) (.v 22))
private noncomputable def fr868:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.mul 2 (.v 9))) (.k 1))
private noncomputable def fr869:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 19))) (.v 3))
private noncomputable def fr870:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 20) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr871:FQ.R:=.le (.k 0) (.add (.k 1) (.v 21))
private noncomputable def fr872:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 10)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 6))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr873:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.mul 2 (.v 9))) (.k 1))
private noncomputable def fr874:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 15)))
private noncomputable def fr875:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 5)) (.v 6)) (.v 7))
private noncomputable def fr876:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr877:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.mul 2 (.v 6))) (.k 1))
private noncomputable def fr878:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr879:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr880:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 6))) (.mul 9 (.v 1))) (.mul 4 (.v 7))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr881:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 4))) (.v 10))
private noncomputable def fr882:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 8) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr883:FQ.R:=.le (.k 0) (.add (.k 1) (.v 9))
private noncomputable def fr884:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr885:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 11)) (.mul 1 (.v 12))) (.mul 9 (.v 1))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr886:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.v 8))
private noncomputable def fr887:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 18)) (.v 10)) (.v 9))
private noncomputable def fr888:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 12)) (.mul 2 (.v 7))) (.v 14)) (.mul 2 (.v 5))) (.v 18))
private noncomputable def fr889:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr890:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 1))) (.v 13))
private noncomputable def fr891:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 17))
private noncomputable def fr892:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 18) (.mul 2 (.v 0))) (.v 15)) (.mul 4 (.v 8))) (.mul 2 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr893:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 12)) (.mul 3 (.v 18))) (.v 0)) (.mul 13 (.v 1))) (.mul 2 (.v 8))) (.mul 4 (.v 13))) (.mul 2 (.v 9)))
private noncomputable def fr894:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr895:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 8) (.mul 4 (.v 13))) (.mul 1 (.v 16))))
private noncomputable def fr896:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 12))) (.mul 9 (.v 1))) (.mul 4 (.v 13))) (.mul 2 (.v 7))) (.mul 3 (.v 5))) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.k 0)
private noncomputable def fr897:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 16))) (.mul 1 (.v 5))))
private noncomputable def fr898:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 8)) (.v 7)) (.v 9))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 16)) (.v 10)) (.v 9))
private noncomputable def fr900:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 11)) (.mul 2 (.v 17))) (.v 5)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr901:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 2)) (.mul 1 (.v 1))) (.mul 9 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 3 (.v 6))) (.mul 1 (.v 7))) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr902:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 3))) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr903:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr904:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 16))) (.v 11))
private noncomputable def fr905:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 3))
private noncomputable def fr906:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 13))
private noncomputable def fr907:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 10) (.mul 4 (.v 15))) (.mul 1 (.v 6))))
private noncomputable def fr908:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 7) (.v 16)) (.v 5)) (.v 12))
private noncomputable def fr909:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 11))
private noncomputable def fr910:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 7))) (.mul 9 (.v 2))) (.mul 4 (.v 8))) (.mul 2 (.v 4))) (.mul 3 (.v 3))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr911:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 11)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr912:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.mul 2 (.v 0))) (.mul 3 (.v 7))) (.v 2))
private noncomputable def fr913:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 12) (.mul 4 (.v 14))) (.mul 1 (.v 3))))
private noncomputable def fr914:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr915:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 13))
private noncomputable def fr916:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 2)) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr917:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 2))
private noncomputable def fr918:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 8))) (.v 2)) (.v 4))
private noncomputable def fr919:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 9)) (.mul 1 (.v 10))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 5))) (.mul 3 (.v 12))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr920:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 15)) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.v 3))
private noncomputable def fr921:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.mul 2 (.v 0))) (.mul 3 (.v 10))) (.v 1))
private noncomputable def fr922:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 8) (.mul 4 (.v 16))) (.mul 1 (.v 12))))
private noncomputable def fr923:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 6)) (.v 5)) (.v 7))
private noncomputable def fr924:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr925:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr926:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 1)) (.v 3))
private noncomputable def fr927:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 9))) (.mul 9 (.v 0))) (.mul 4 (.v 10))) (.mul 2 (.v 4))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr928:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 5))) (.v 2))
private noncomputable def fr929:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 14))) (.mul 1 (.v 11))))
private noncomputable def fr930:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 5)) (.v 4)) (.v 6))
private noncomputable def fr931:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr932:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 0))) (.v 2)) (.k 1))
private noncomputable def fr933:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 3))) (.mul 9 (.v 1))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 3 (.v 2))) (.mul 1 (.v 6))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr934:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.v 5)) (.v 8)) (.v 9))
private noncomputable def fr935:FQ.R:=.le (.k 0) (.add (.k 1) (.v 3))
private noncomputable def fr936:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 6) (.v 8)) (.v 5)) (.v 9))
private noncomputable def fr937:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr938:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 7) (.v 6)) (.mul 2 (.v 8))) (.v 3)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr939:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 6))) (.mul 9 (.v 2))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 3))) (.mul 1 (.v 13))) (.mul 1 (.v 4))) (.k 0)
private noncomputable def fr940:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 15))
private noncomputable def fr941:FQ.R:=.le (.k 0) (.add (.add (.add (.v 16) (.v 6)) (.mul 2 (.v 3))) (.mul 2 (.v 9)))
private noncomputable def fr942:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 5)) (.v 17))
private noncomputable def fr943:FQ.R:=.le (.k 0) (.add (.sub (.v 12) (.v 9)) (.v 14))
private noncomputable def fr944:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 0))) (.mul 3 (.v 6))) (.v 2))
private noncomputable def fr945:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 1)) (.mul 3 (.v 16))) (.v 7)) (.mul 13 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 4)))
private noncomputable def fr946:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 8)) (.v 3)))
private noncomputable def fr947:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 4 (.v 15))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr948:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 9))) (.mul 4 (.v 6))) (.v 10))
private noncomputable def fr949:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 11))
private noncomputable def fr950:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 12)) (.mul 2 (.v 6))) (.mul 2 (.v 3))) (.mul 2 (.v 7)))
private noncomputable def fr951:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 4)) (.v 13))
private noncomputable def fr952:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 9))
private noncomputable def fr953:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 6)) (.v 3)))
private noncomputable def fr954:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 4 (.v 11))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr955:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr956:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 7)) (.v 9))
private noncomputable def fr957:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 10) (.v 11)) (.mul 2 (.v 12))) (.v 3)) (.mul 2 (.v 5))) (.v 13))
private noncomputable def fr958:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 11))) (.mul 9 (.v 2))) (.mul 4 (.v 14))) (.mul 2 (.v 4))) (.mul 3 (.v 3))) (.mul 1 (.v 15))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr959:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 11))
private noncomputable def fr960:FQ.R:=.le (.k 0) (.add (.add (.add (.v 16) (.v 11)) (.mul 2 (.v 3))) (.mul 2 (.v 5)))
private noncomputable def fr961:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 8)) (.v 17))
private noncomputable def fr962:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 16)) (.mul 2 (.v 10))) (.v 11)) (.mul 4 (.v 12))) (.mul 2 (.v 5))) (.mul 2 (.v 9)))
private noncomputable def fr963:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr964:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 8))) (.v 9))
private noncomputable def fr965:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.v 5)) (.v 10))
private noncomputable def fr966:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 13)) (.v 6))
private noncomputable def fr967:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 8))) (.mul 3 (.v 15)))
private noncomputable def fr968:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 4))) (.v 9)) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr969:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 2))) (.mul 9 (.v 8))) (.mul 4 (.v 17))) (.mul 2 (.v 3))) (.mul 3 (.v 9))) (.mul 1 (.v 18))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr970:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 19))
private noncomputable def fr971:FQ.R:=.le (.k 0) (.add (.add (.add (.v 14) (.v 2)) (.mul 2 (.v 9))) (.mul 2 (.v 5)))
private noncomputable def fr972:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 12)) (.v 20))
private noncomputable def fr973:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 5))) (.v 15))
private noncomputable def fr974:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 2))) (.v 8))
private noncomputable def fr975:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 14)) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 13)))
private noncomputable def fr976:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr977:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 4)) (.v 9)))
private noncomputable def fr978:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 19))) (.mul 1 (.v 9))) (.k 4))
private noncomputable def fr979:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 5)) (.v 3)) (.v 10))
private noncomputable def fr980:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 4))) (.mul 2 (.v 3))) (.mul 2 (.v 5)))
private noncomputable def fr981:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 4)) (.mul 2 (.v 7))) (.v 3)) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr982:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 4))) (.mul 9 (.v 2))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 3))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr983:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 11)) (.mul 2 (.v 7))) (.mul 2 (.v 3))) (.mul 2 (.v 8)))
private noncomputable def fr984:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 5)) (.v 16))
private noncomputable def fr985:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 4 (.v 15))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr986:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 8)) (.v 11)) (.v 14))
private noncomputable def fr987:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 0))) (.v 5))
private noncomputable def fr988:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr989:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 12) (.v 10)) (.mul 2 (.v 13))) (.v 5)) (.mul 2 (.v 7))) (.v 14))
private noncomputable def fr990:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 10))) (.mul 9 (.v 0))) (.mul 4 (.v 15))) (.mul 2 (.v 6))) (.mul 3 (.v 5))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr991:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 18))
private noncomputable def fr992:FQ.R:=.le (.k 0) (.add (.neg (.v 18)) (.v 1))
private noncomputable def fr993:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr994:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 12)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 0))
private noncomputable def fr995:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 13)) (.v 5)))
private noncomputable def fr996:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 13) (.mul 4 (.v 18))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr997:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr998:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr999:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 5))) (.mul 9 (.v 0))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 3 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr1000:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 12))
private noncomputable def fr1001:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.v 8)) (.v 13)) (.v 14))
private noncomputable def fr1002:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1003:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 15) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr1004:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 9))) (.v 3))
private noncomputable def fr1005:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 2)) (.k 1))
private noncomputable def fr1006:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 16)) (.v 9)))
private noncomputable def fr1007:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 16) (.mul 4 (.v 12))) (.mul 1 (.v 9))) (.k 4))
private noncomputable def fr1008:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 10) (.v 13)) (.v 8)) (.v 14))
private noncomputable def fr1009:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 2)) (.v 8)) (.v 12)) (.v 13))
private noncomputable def fr1010:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 14)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1011:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr1012:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 2)) (.v 15)) (.v 1)) (.v 0)) (.k 2))
private noncomputable def fr1013:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 10) (.v 12)) (.v 8)) (.v 13))
private noncomputable def fr1014:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 4)) (.v 2)) (.v 1)) (.v 0)))
private noncomputable def fr1015:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 4)) (.k 1))
private noncomputable def fr1016:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 3)) (.v 5))
private noncomputable def fr1017:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 7)) (.mul 2 (.v 8))) (.v 2)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1018:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 2))) (.mul 1 (.v 13))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr1019:FQ.R:=.le (.k 0) (.add (.add (.add (.v 16) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def fr1020:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 4)) (.v 17))
private noncomputable def fr1021:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 16)) (.mul 2 (.v 6))) (.v 7)) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 5)))
private noncomputable def fr1022:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 0)) (.mul 3 (.v 16))) (.v 6)) (.mul 13 (.v 1))) (.mul 2 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 3)))
private noncomputable def fr1023:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 4)) (.v 5))
private noncomputable def fr1024:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 7))) (.mul 9 (.v 0))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 4))) (.k 0)
private noncomputable def fr1025:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 13))
private noncomputable def fr1026:FQ.R:=.le (.k 0) (.add (.add (.add (.v 14) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 15)))
private noncomputable def fr1027:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 15)) (.v 12))
private noncomputable def fr1028:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 14)) (.mul 2 (.v 16))) (.v 7)) (.mul 4 (.v 17))) (.mul 2 (.v 15))) (.mul 2 (.v 5)))
private noncomputable def fr1029:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 16) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr1030:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 17) (.mul 4 (.v 13))) (.mul 1 (.v 10))) (.k 4))
private noncomputable def fr1031:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 15)) (.v 9)) (.v 12))
private noncomputable def fr1032:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 5)) (.v 8))
private noncomputable def fr1033:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 7)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr1034:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 14)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 3 (.v 11))) (.mul 1 (.v 17))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1035:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 19))
private noncomputable def fr1036:FQ.R:=.le (.k 0) (.add (.add (.add (.v 20) (.v 7)) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1037:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 6)) (.v 21))
private noncomputable def fr1038:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 12))) (.v 3))
private noncomputable def fr1039:FQ.R:=.le (.k 0) (.add (.sub (.v 16) (.v 12)) (.v 18))
private noncomputable def fr1040:FQ.R:=.le (.k 0) (.v 21)
private noncomputable def fr1041:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 0))) (.mul 3 (.v 7))) (.v 1))
private noncomputable def fr1042:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 22))
private noncomputable def fr1043:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 20)) (.mul 2 (.v 9))) (.v 7)) (.mul 4 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 8)))
private noncomputable def fr1044:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 3)) (.v 22)) (.v 2)) (.v 1)) (.k 2))
private noncomputable def fr1045:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 11))) (.v 4))
private noncomputable def fr1046:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 10) (.mul 4 (.v 19))) (.mul 1 (.v 11))) (.k 4))
private noncomputable def fr1047:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 12)) (.v 16)) (.v 18))
private noncomputable def fr1048:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 4)) (.v 6))
private noncomputable def fr1049:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 0))) (.mul 3 (.v 2)))
private noncomputable def fr1050:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr1051:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 14)) (.mul 1 (.v 9))) (.mul 9 (.v 0))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 3 (.v 11))) (.mul 1 (.v 17))) (.mul 1 (.v 4))) (.k 0)
private noncomputable def fr1052:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 19))
private noncomputable def fr1053:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.v 9)) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1054:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 5)) (.v 20))
private noncomputable def fr1055:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 21))
private noncomputable def fr1056:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 10))) (.mul 2 (.v 12))) (.mul 2 (.v 6)))
private noncomputable def fr1057:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 14) (.mul 2 (.v 0))) (.v 2)) (.v 21)) (.v 1)) (.v 0)) (.k 2))
private noncomputable def fr1058:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 14) (.mul 2 (.v 0))) (.v 2)) (.k 1))
private noncomputable def fr1059:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 5)) (.v 7))
private noncomputable def fr1060:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr1061:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 9) (.v 10)) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.v 14))
private noncomputable def fr1062:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 15)) (.mul 1 (.v 10))) (.mul 9 (.v 1))) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 3 (.v 12))) (.mul 1 (.v 18))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1063:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 1)) (.v 20))
private noncomputable def fr1064:FQ.R:=.le (.k 0) (.add (.add (.add (.v 8) (.v 10)) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr1065:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 6)) (.v 21))
private noncomputable def fr1066:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 2 (.v 7)))
private noncomputable def fr1067:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 1))) (.v 3)) (.v 22)) (.v 2)) (.v 1)) (.k 2))
private noncomputable def fr1068:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 4))
private noncomputable def fr1069:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 15) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr1070:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 4 (.v 20))) (.mul 1 (.v 12))) (.k 4))
private noncomputable def fr1071:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 13)) (.v 17)) (.v 19))
private noncomputable def fr1072:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr1073:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 7))) (.v 8))
private noncomputable def fr1074:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 9)) (.v 10)) (.v 5))
private noncomputable def fr1075:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 7))) (.mul 3 (.v 12)))
private noncomputable def fr1076:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 1))) (.mul 9 (.v 7))) (.mul 4 (.v 13))) (.mul 2 (.v 2))) (.mul 3 (.v 8))) (.mul 1 (.v 14))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr1077:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 16))
private noncomputable def fr1078:FQ.R:=.le (.k 0) (.add (.add (.add (.v 11) (.v 1)) (.mul 2 (.v 8))) (.mul 2 (.v 4)))
private noncomputable def fr1079:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 4))) (.v 12))
private noncomputable def fr1080:FQ.R:=.le (.k 0) (.add (.sub (.v 2) (.v 4)) (.v 15))
private noncomputable def fr1081:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 11)) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 10)))
private noncomputable def fr1082:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 3)) (.v 8)))
private noncomputable def fr1083:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 4 (.v 16))) (.mul 1 (.v 8))) (.k 4))
private noncomputable def fr1084:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 4)) (.v 2)) (.v 15))
private noncomputable def fr1085:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 4) (.v 5)) (.v 6)) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr1086:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 9))
private noncomputable def fr1087:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 0))) (.mul 3 (.v 2)))
private noncomputable def fr1088:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 13)) (.mul 1 (.v 5))) (.mul 9 (.v 0))) (.mul 4 (.v 14))) (.mul 2 (.v 6))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1089:FQ.R:=.le (.k 0) (.add (.add (.add (.v 12) (.v 5)) (.mul 2 (.v 15))) (.mul 2 (.v 8)))
private noncomputable def fr1090:FQ.R:=.le (.k 0) (.add (.sub (.v 6) (.v 8)) (.v 17))
private noncomputable def fr1091:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 12)) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 11)))
private noncomputable def fr1092:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 13) (.mul 2 (.v 0))) (.v 2)) (.k 1))
private noncomputable def fr1093:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 7)) (.v 15)))
private noncomputable def fr1094:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 4 (.v 18))) (.mul 1 (.v 15))) (.k 4))
private noncomputable def fr1095:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 8)) (.v 6)) (.v 17))
private noncomputable def fr1096:FQ.R:=.le (.k 0) (.add (.v 8) (.v 9))
private noncomputable def fr1097:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 4) (.mul 2 (.v 10))) (.mul 2 (.v 5))) (.mul 2 (.v 9)))
private noncomputable def fr1098:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 10))) (.mul 9 (.v 0))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 5))) (.mul 1 (.v 13))) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr1099:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 1))
private noncomputable def fr1100:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 7)) (.v 5)))
private noncomputable def fr1101:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 4 (.v 15))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr1102:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 6)) (.v 12)) (.v 14))
private noncomputable def fr1103:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr1104:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 1))) (.v 6))
private noncomputable def fr1105:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 7))) (.mul 9 (.v 1))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 6))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1106:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 9)) (.v 8))
private noncomputable def fr1107:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 18))) (.v 3))
private noncomputable def fr1108:FQ.R:=.le (.k 0) (.add (.sub (.v 11) (.v 18)) (.v 14))
private noncomputable def fr1109:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 16)) (.v 7)) (.mul 2 (.v 19))) (.v 6)) (.mul 2 (.v 18))) (.v 17))
private noncomputable def fr1110:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 16)) (.mul 2 (.v 0))) (.mul 3 (.v 7))) (.v 1))
private noncomputable def fr1111:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 19) (.mul 4 (.v 15))) (.mul 1 (.v 6))) (.k 4))
private noncomputable def fr1112:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 7))) (.mul 9 (.v 2))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 3 (.v 3))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr1113:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 12)) (.mul 2 (.v 2))) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr1114:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.v 4))
private noncomputable def fr1115:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 6)) (.v 5))
private noncomputable def fr1116:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 18))) (.v 14))
private noncomputable def fr1117:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 12)) (.v 7)) (.mul 2 (.v 13))) (.v 3)) (.mul 2 (.v 18))) (.v 17))
private noncomputable def fr1118:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 12)) (.mul 2 (.v 0))) (.mul 3 (.v 7))) (.v 2))
private noncomputable def fr1119:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 13) (.mul 4 (.v 16))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr1120:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 10) (.v 18)) (.v 9)) (.v 15))
private noncomputable def fr1121:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 9))) (.mul 2 (.v 5))) (.mul 2 (.v 10)))
private noncomputable def fr1122:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 9))) (.mul 9 (.v 0))) (.mul 4 (.v 11))) (.mul 2 (.v 6))) (.mul 3 (.v 5))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1123:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 14))
private noncomputable def fr1124:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 1))
private noncomputable def fr1125:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr1126:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 17)) (.v 10)) (.v 16))
private noncomputable def fr1127:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr1128:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 18)) (.v 9)) (.mul 2 (.v 19))) (.v 5)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1129:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 15))
private noncomputable def fr1130:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 19) (.mul 4 (.v 14))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr1131:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr1132:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 10))) (.mul 9 (.v 0))) (.mul 4 (.v 12))) (.mul 2 (.v 6))) (.mul 3 (.v 5))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr1133:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 15)) (.mul 2 (.v 0))) (.mul 4 (.v 16))) (.v 2))
private noncomputable def fr1134:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 17))
private noncomputable def fr1135:FQ.R:=.le (.k 0) (.add (.neg (.v 17)) (.v 1))
private noncomputable def fr1136:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 0))
private noncomputable def fr1137:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 16) (.mul 4 (.v 17))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr1138:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 7))) (.mul 9 (.v 0))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 5))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1139:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 15))
private noncomputable def fr1140:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 17)) (.v 7)) (.mul 2 (.v 18))) (.v 5)) (.mul 2 (.v 19))) (.v 16))
private noncomputable def fr1141:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 17)) (.mul 2 (.v 6))) (.mul 3 (.v 7))) (.v 0))
private noncomputable def fr1142:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 17) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr1143:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.mul 3 (.v 18)) (.v 5)))
private noncomputable def fr1144:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 18) (.mul 4 (.v 15))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr1145:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 19)) (.v 11)) (.v 14))
private noncomputable def fr1146:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 5))) (.mul 9 (.v 0))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1147:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 16)) (.v 7)) (.v 6))
private noncomputable def fr1148:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 17)) (.v 5)) (.mul 2 (.v 18))) (.v 11)) (.mul 2 (.v 19))) (.v 16))
private noncomputable def fr1149:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 17)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1150:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 18) (.mul 4 (.v 15))) (.mul 1 (.v 11))) (.k 4))
private noncomputable def fr1151:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 19)) (.v 10)) (.v 14))
private noncomputable def fr1152:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 5))) (.mul 9 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1153:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 17))) (.v 3))
private noncomputable def fr1154:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 18)) (.v 5)) (.mul 2 (.v 19))) (.v 11)) (.mul 2 (.v 17))) (.v 16))
private noncomputable def fr1155:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 18)) (.mul 2 (.v 0))) (.mul 3 (.v 5))) (.v 1))
private noncomputable def fr1156:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 20))
private noncomputable def fr1157:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 3)) (.v 20)) (.v 2)) (.v 1)) (.k 2))
private noncomputable def fr1158:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 19) (.mul 4 (.v 15))) (.mul 1 (.v 11))) (.k 4))
private noncomputable def fr1159:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 17)) (.v 10)) (.v 14))
private noncomputable def fr1160:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 9))) (.mul 9 (.v 1))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 6))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1161:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 16)) (.v 8)) (.v 7))
private noncomputable def fr1162:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 17))) (.v 3))
private noncomputable def fr1163:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 18)) (.v 9)) (.mul 2 (.v 19))) (.v 6)) (.mul 2 (.v 17))) (.v 16))
private noncomputable def fr1164:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 18)) (.mul 2 (.v 0))) (.mul 3 (.v 9))) (.v 1))
private noncomputable def fr1165:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 5) (.mul 2 (.v 1))) (.v 3)) (.v 20)) (.v 2)) (.v 1)) (.k 2))
private noncomputable def fr1166:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 17)) (.v 11)) (.v 14))
private noncomputable def fr1167:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 6))) (.mul 9 (.v 1))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 3 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr1168:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 14)) (.mul 2 (.v 0))) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr1169:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 5) (.mul 2 (.v 1))) (.v 3)) (.v 15)) (.v 2)) (.v 1)) (.k 2))
private noncomputable def fr1170:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 5) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr1171:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 7))) (.mul 9 (.v 0))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1172:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 15)) (.v 5)) (.v 4))
private noncomputable def fr1173:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 16))) (.v 2))
private noncomputable def fr1174:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 17)) (.v 7)) (.mul 2 (.v 18))) (.v 10)) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr1175:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 19))
private noncomputable def fr1176:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 2)) (.v 19)) (.v 1)) (.v 0)) (.k 2))
private noncomputable def fr1177:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 18) (.mul 4 (.v 14))) (.mul 1 (.v 10))) (.k 4))
private noncomputable def fr1178:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 16)) (.v 9)) (.v 13))
private noncomputable def fr1179:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 8))) (.mul 9 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.k 0)
private noncomputable def fr1180:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 16)) (.v 6)) (.v 5))
private noncomputable def fr1181:FQ.R:=.le (.k 0) (.add (.sub (.v 10) (.v 17)) (.v 14))
private noncomputable def fr1182:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 18)) (.v 8)) (.mul 2 (.v 19))) (.v 11)) (.mul 2 (.v 17))) (.v 16))
private noncomputable def fr1183:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr1184:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr1185:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 17) (.v 18)) (.v 19)) (.v 0)) (.v 8))
private noncomputable def fr1186:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 3)) (.v 20)) (.v 2)) (.v 1)) (.k 2))
private noncomputable def fr1187:FQ.R:=.le (.k 0) (.sub (.add (.mul 4 (.sub (.add (.add (.add (.v 17) (.v 18)) (.v 19)) (.v 0)) (.v 8))) (.mul 2 (.add (.add (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 18)) (.v 2)) (.v 1)) (.k 1)))) (.v 3))
private noncomputable def fr1188:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 8))) (.mul 9 (.v 0))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 5))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1189:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 17))) (.v 2))
private noncomputable def fr1190:FQ.R:=.le (.k 0) (.add (.sub (.v 10) (.v 17)) (.v 13))
private noncomputable def fr1191:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 15)) (.v 8)) (.mul 2 (.v 18))) (.v 5)) (.mul 2 (.v 17))) (.v 16))
private noncomputable def fr1192:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 18) (.mul 4 (.v 14))) (.mul 1 (.v 5))) (.k 4))
private noncomputable def fr1193:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 17)) (.v 10)) (.v 13))
private noncomputable def fr1194:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 6))) (.mul 2 (.v 2))) (.mul 2 (.v 5)))
private noncomputable def fr1195:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 6))) (.mul 9 (.v 1))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 3 (.v 2))) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.k 0)
private noncomputable def fr1196:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 3)) (.v 8)) (.v 10))
private noncomputable def fr1197:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 6)))
private noncomputable def fr1198:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 8))) (.mul 9 (.v 0))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 3 (.v 9))) (.mul 1 (.v 12))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1199:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 0))) (.v 2)) (.k 1))
private noncomputable def fr1200:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 15) (.mul 4 (.v 14))) (.mul 1 (.v 9))) (.k 4))
private noncomputable def fr1201:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 4)) (.v 11)) (.v 13))
private noncomputable def fr1202:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1203:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr1204:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 10)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 3))
private noncomputable def fr1205:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 16)) (.v 6)) (.k 0))
private noncomputable def fr1206:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 16) (.mul 4 (.v 13))) (.mul 1 (.v 6))))
private noncomputable def fr1207:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 7) (.v 14)) (.v 5)) (.v 9))
private noncomputable def fr1208:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 5))) (.v 11)) (.mul 4 (.v 6))) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def fr1209:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 11))) (.mul 9 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 1))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.k 0)
private noncomputable def fr1210:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 12))) (.mul 4 (.v 6))) (.v 17))
private noncomputable def fr1211:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 2))) (.v 17))
private noncomputable def fr1212:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 0))) (.mul 3 (.v 11))) (.v 12))
private noncomputable def fr1213:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr1214:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1215:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 2))) (.v 19))
private noncomputable def fr1216:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 17))
private noncomputable def fr1217:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr1218:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 4)) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr1219:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 9))) (.mul 9 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 1))) (.mul 3 (.v 10))) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.k 0)
private noncomputable def fr1220:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1221:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 0))) (.mul 3 (.v 9))) (.v 12))
private noncomputable def fr1222:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 16))
private noncomputable def fr1223:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 6)) (.v 10)) (.k 0))
private noncomputable def fr1224:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 7))) (.mul 1 (.v 10))))
private noncomputable def fr1225:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr1226:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 9))) (.mul 9 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 1))) (.mul 3 (.v 12))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.k 0)
private noncomputable def fr1227:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 7))
private noncomputable def fr1228:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 0))) (.mul 3 (.v 9))) (.v 10))
private noncomputable def fr1229:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 15))
private noncomputable def fr1230:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 6)) (.v 12)) (.k 0))
private noncomputable def fr1231:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 6) (.mul 4 (.v 7))) (.mul 1 (.v 12))))
private noncomputable def fr1232:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 16))) (.mul 1 (.v 3))))
private noncomputable def fr1233:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 17))
private noncomputable def fr1234:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 10)) (.mul 2 (.v 7))) (.v 11)) (.mul 2 (.v 1))) (.v 12))
private noncomputable def fr1235:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 6))) (.v 10)) (.mul 4 (.v 7))) (.mul 2 (.v 1))) (.mul 2 (.v 13)))
private noncomputable def fr1236:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 10))) (.mul 9 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 0))) (.mul 3 (.v 11))) (.mul 1 (.v 17))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr1237:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 4)) (.v 19))
private noncomputable def fr1238:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 1))) (.v 20))
private noncomputable def fr1239:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 18))
private noncomputable def fr1240:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 5)) (.mul 3 (.v 14))) (.v 6)) (.mul 13 (.v 15))) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 3)))
private noncomputable def fr1241:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 7)) (.v 11)) (.k 0))
private noncomputable def fr1242:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 7) (.mul 4 (.v 8))) (.mul 1 (.v 11))))
private noncomputable def fr1243:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr1244:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 10))) (.mul 9 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 0))) (.mul 3 (.v 11))) (.mul 1 (.v 15))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr1245:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1246:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 4)) (.v 17))
private noncomputable def fr1247:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 1))) (.v 18))
private noncomputable def fr1248:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 16))
private noncomputable def fr1249:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1250:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 13)) (.v 6)) (.v 12))
private noncomputable def fr1251:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 14)) (.v 7)) (.mul 2 (.v 15))) (.v 2)) (.mul 2 (.v 4))) (.v 13))
private noncomputable def fr1252:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 11))
private noncomputable def fr1253:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 15)) (.v 2)) (.k 0))
private noncomputable def fr1254:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 16))
private noncomputable def fr1255:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1256:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 13)) (.v 3)) (.v 12))
private noncomputable def fr1257:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 15)) (.v 5)) (.mul 2 (.v 16))) (.v 8)) (.mul 2 (.v 1))) (.v 13))
private noncomputable def fr1258:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 11))
private noncomputable def fr1259:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 16)) (.v 8)) (.k 0))
private noncomputable def fr1260:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.v 16) (.mul 4 (.v 14))) (.mul 1 (.v 8))))
private noncomputable def fr1261:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 17))
private noncomputable def fr1262:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 5)) (.v 6))
private noncomputable def fr1263:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 4))) (.mul 9 (.v 2))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 3 (.v 3))) (.mul 1 (.v 9))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1264:FQ.R:=.le (.k 0) (.add (.add (.add (.v 12) (.v 4)) (.mul 2 (.v 3))) (.mul 2 (.v 13)))
private noncomputable def fr1265:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1266:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 12)) (.mul 2 (.v 11))) (.v 4)) (.mul 4 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 6)))
private noncomputable def fr1267:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 16)) (.v 3)) (.k 0))
private noncomputable def fr1268:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 9) (.v 13)) (.v 8)) (.v 10))
private noncomputable def fr1269:FQ.R:=.le (.k 0) (.add (.k 1) (.v 5))
private noncomputable def fr1270:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 3))) (.mul 2 (.v 7)))
private noncomputable def fr1271:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 8) (.v 6)) (.mul 2 (.v 9))) (.v 3)) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr1272:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 6))) (.mul 9 (.v 2))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 3 (.v 3))) (.mul 1 (.v 14))) (.mul 1 (.v 4))) (.k 0)
private noncomputable def fr1273:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 16))
private noncomputable def fr1274:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 6))
private noncomputable def fr1275:FQ.R:=.le (.k 0) (.add (.add (.add (.v 17) (.v 6)) (.mul 2 (.v 3))) (.mul 2 (.v 10)))
private noncomputable def fr1276:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1277:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 7)) (.v 19))
private noncomputable def fr1278:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 18))
private noncomputable def fr1279:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 17)) (.mul 2 (.v 8))) (.v 6)) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 5)))
private noncomputable def fr1280:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 9)) (.v 3)) (.k 0))
private noncomputable def fr1281:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 9) (.mul 4 (.v 16))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr1282:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 10)) (.v 13)) (.v 15))
private noncomputable def fr1283:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 4))) (.mul 9 (.v 2))) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 3 (.v 3))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr1284:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 11))
private noncomputable def fr1285:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 0)) (.v 4))
private noncomputable def fr1286:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr1287:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 2)) (.v 14)) (.v 5)) (.v 13))
private noncomputable def fr1288:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 15)) (.v 4)) (.mul 2 (.v 16))) (.v 3)) (.mul 2 (.v 17))) (.v 14))
private noncomputable def fr1289:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 12))
private noncomputable def fr1290:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 16) (.mul 4 (.v 11))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr1291:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 8) (.v 17)) (.v 7)) (.v 10))
private noncomputable def fr1292:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 2)) (.v 3))
private noncomputable def fr1293:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 3))
private noncomputable def fr1294:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 9)) (.mul 4 (.v 6))) (.mul 2 (.v 10))) (.mul 2 (.v 3)))
private noncomputable def fr1295:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 4)) (.mul 1 (.v 9))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 13))) (.mul 1 (.v 14))) (.mul 1 (.v 2))) (.k 0)
private noncomputable def fr1296:FQ.R:=.le (.k 0) (.add (.add (.add (.v 0) (.v 9)) (.mul 2 (.v 13))) (.mul 2 (.v 10)))
private noncomputable def fr1297:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 4 (.v 7))) (.mul 1 (.v 13))) (.k 4))
private noncomputable def fr1298:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 10)) (.v 12)) (.v 15))
private noncomputable def fr1299:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 6))
private noncomputable def fr1300:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 4))) (.mul 9 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 2))) (.mul 1 (.v 13))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1301:FQ.R:=.le (.k 0) (.add (.add (.add (.v 15) (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 16)))
private noncomputable def fr1302:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1303:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1304:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 17))
private noncomputable def fr1305:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 15)) (.mul 2 (.v 7))) (.v 4)) (.mul 4 (.v 8))) (.mul 2 (.v 16))) (.mul 2 (.v 6)))
private noncomputable def fr1306:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 8)) (.v 2)) (.k 0))
private noncomputable def fr1307:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 16)) (.v 12)) (.v 14))
private noncomputable def fr1308:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 3)) (.v 4)) (.mul 2 (.v 1))) (.mul 2 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr1309:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 4))
private noncomputable def fr1310:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 8)) (.v 9))
private noncomputable def fr1311:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr1312:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 9))
private noncomputable def fr1313:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 4))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 3 (.v 2))) (.mul 1 (.v 16))) (.mul 1 (.v 8))) (.k 0)
private noncomputable def fr1314:FQ.R:=.le (.k 0) (.add (.add (.add (.v 3) (.v 4)) (.mul 2 (.v 2))) (.mul 2 (.v 5)))
private noncomputable def fr1315:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1316:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 10)) (.mul 2 (.v 7))) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1317:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 18))
private noncomputable def fr1318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 3)) (.mul 2 (.v 10))) (.v 4)) (.mul 4 (.v 11))) (.mul 2 (.v 5))) (.mul 2 (.v 9)))
private noncomputable def fr1319:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 4 (.v 12))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr1320:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 5)) (.v 15)) (.v 17))
private noncomputable def fr1321:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 0)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr1322:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr1323:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 6))
private noncomputable def fr1324:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 1))) (.mul 9 (.v 2))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1325:FQ.R:=.le (.k 0) (.add (.add (.add (.v 0) (.v 1)) (.mul 2 (.v 14))) (.mul 2 (.v 3)))
private noncomputable def fr1326:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 0)) (.mul 2 (.v 8))) (.v 1)) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 2 (.v 6)))
private noncomputable def fr1327:FQ.R:=.le (.k 0) (.add (.k 1) (.v 1))
private noncomputable def fr1328:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 2))) (.v 4)) (.k 1))
private noncomputable def fr1329:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 9)) (.v 14)) (.k 0))
private noncomputable def fr1330:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 9) (.mul 4 (.v 10))) (.mul 1 (.v 14))) (.k 4))
private noncomputable def fr1331:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 3)) (.v 13)) (.v 16))
private noncomputable def fr1332:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 0)) (.v 1))
private noncomputable def fr1333:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr1334:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 2)) (.mul 1 (.v 7))) (.mul 9 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 0))) (.k 0)
private noncomputable def fr1335:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 5))
private noncomputable def fr1336:FQ.R:=.le (.k 0) (.add (.add (.add (.v 14) (.v 7)) (.mul 2 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr1337:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 14)) (.mul 2 (.v 3))) (.v 7)) (.mul 4 (.v 4))) (.mul 2 (.v 15))) (.mul 2 (.v 1)))
private noncomputable def fr1338:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 4)) (.v 11)) (.k 0))
private noncomputable def fr1339:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 5))) (.mul 1 (.v 11))) (.k 4))
private noncomputable def fr1340:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 12) (.v 15)) (.v 10)) (.v 13))
private noncomputable def fr1341:FQ.R:=.le (.k 0) (.add (.k 1) (.v 0))
private noncomputable def fr1342:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.v 6)) (.v 7))
private noncomputable def fr1343:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr1344:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 12))) (.mul 2 (.v 2))) (.mul 2 (.v 13)))
private noncomputable def fr1345:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 7))
private noncomputable def fr1346:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 12))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 3))) (.mul 3 (.v 2))) (.mul 1 (.v 15))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr1347:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 16))
private noncomputable def fr1348:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 9)) (.v 2)) (.k 0))
private noncomputable def fr1349:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 9) (.mul 4 (.v 10))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr1350:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 4)))
private noncomputable def fr1351:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 5)) (.mul 1 (.v 10))) (.mul 9 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 0))) (.mul 3 (.v 11))) (.mul 1 (.v 14))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr1352:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 8))
private noncomputable def fr1353:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 4 (.v 8))) (.mul 1 (.v 11))) (.k 4))
private noncomputable def fr1354:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 1)) (.v 0)) (.v 2))
private noncomputable def fr1355:FQ.R:=.le (.k 0) (.add (.add (.add (.v 12) (.v 8)) (.mul 2 (.v 2))) (.mul 2 (.v 4)))
private noncomputable def fr1356:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr1357:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 13))
private noncomputable def fr1358:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 12)) (.mul 2 (.v 15))) (.v 8)) (.mul 4 (.v 16))) (.mul 2 (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fr1359:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 16)) (.v 2)) (.k 0))
private noncomputable def fr1360:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 16) (.mul 4 (.v 11))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr1361:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr1362:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 1)) (.mul 1 (.v 4))) (.mul 9 (.v 2))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 3))) (.mul 1 (.v 13))) (.mul 1 (.v 5))) (.k 0)
private noncomputable def fr1363:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 12)) (.mul 2 (.v 8))) (.mul 2 (.v 3))) (.mul 2 (.v 15)))
private noncomputable def fr1364:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 0))) (.mul 3 (.v 4))) (.v 2))
private noncomputable def fr1365:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 8)) (.v 3)) (.k 0))
private noncomputable def fr1366:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 15)) (.v 12)) (.v 14))
private noncomputable def fr1367:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 7)) (.mul 2 (.v 12))) (.mul 2 (.v 3))) (.mul 2 (.v 13)))
private noncomputable def fr1368:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 12)) (.v 3)) (.k 0))
private noncomputable def fr1369:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 12) (.mul 4 (.v 11))) (.mul 1 (.v 3))) (.k 4))
private noncomputable def fr1370:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 8) (.v 13)) (.v 7)) (.v 10))
private noncomputable def fr1371:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 1))
private noncomputable def fr1372:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 8)) (.mul 4 (.v 4))) (.mul 2 (.v 9))) (.mul 2 (.v 1)))
private noncomputable def fr1373:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 2)) (.mul 1 (.v 8))) (.mul 9 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 3 (.v 13))) (.mul 1 (.v 14))) (.mul 1 (.v 0))) (.k 0)
private noncomputable def fr1374:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 5))
private noncomputable def fr1375:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 12)) (.mul 2 (.v 4))) (.mul 2 (.v 13))) (.mul 2 (.v 9)))
private noncomputable def fr1376:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 2)) (.mul 3 (.v 7))) (.v 3)) (.mul 13 (.v 10))) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 0)))
private noncomputable def fr1377:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 4)) (.v 13)) (.k 0))
private noncomputable def fr1378:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 5))) (.mul 1 (.v 13))) (.k 4))
private noncomputable def fr1379:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 9)) (.v 12)) (.v 15))
private noncomputable def fr1380:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 2)) (.mul 1 (.v 1))) (.mul 9 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1381:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 5))
private noncomputable def fr1382:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 9)) (.mul 2 (.v 4))) (.mul 2 (.v 10))) (.mul 2 (.v 14)))
private noncomputable def fr1383:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 7))
private noncomputable def fr1384:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 4)) (.v 10)) (.k 0))
private noncomputable def fr1385:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 5))) (.mul 1 (.v 10))) (.k 4))
private noncomputable def fr1386:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 11) (.v 14)) (.v 9)) (.v 13))
private noncomputable def fr1387:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 2))) (.mul 2 (.v 4)))
private noncomputable def fr1388:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 0)) (.mul 1 (.v 5))) (.mul 9 (.v 1))) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 3 (.v 2))) (.mul 1 (.v 8))) (.mul 1 (.v 3))) (.k 0)
private noncomputable def fr1389:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 7)) (.mul 2 (.v 11))) (.mul 2 (.v 2))) (.mul 2 (.v 12)))
private noncomputable def fr1390:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 4 (.v 10))) (.mul 1 (.v 2))) (.k 4))
private noncomputable def fr1391:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 8) (.v 12)) (.v 7)) (.v 9))
private noncomputable def fr1392:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 13))
private noncomputable def fr1393:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 4))
private noncomputable def fr1394:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 1)))
private noncomputable def fr1395:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 5) (.mul 4 (.v 3))) (.mul 1 (.v 6))) (.k 4))
private noncomputable def fr1396:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr1397:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 6))
private noncomputable def fr1398:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 2))) (.mul 9 (.v 8))) (.mul 4 (.v 12))) (.mul 2 (.v 3))) (.mul 3 (.v 9))) (.mul 1 (.v 13))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1399:FQ.R:=.le (.k 0) (.add (.add (.add (.v 15) (.v 2)) (.mul 2 (.v 9))) (.mul 2 (.v 5)))
private noncomputable def fr1400:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1401:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 16))
private noncomputable def fr1402:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 15)) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 11)))
private noncomputable def fr1403:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 4)) (.v 9)) (.k 0))
private noncomputable def fr1404:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 5)) (.v 3)) (.v 14))
private noncomputable def fr1405:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 12)))
private noncomputable def fr1406:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 2))) (.mul 9 (.v 8))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 3 (.v 9))) (.mul 1 (.v 14))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1407:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 16))
private noncomputable def fr1408:FQ.R:=.le (.k 0) (.add (.add (.add (.v 17) (.v 2)) (.mul 2 (.v 9))) (.mul 2 (.v 5)))
private noncomputable def fr1409:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 17)) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 11)))
private noncomputable def fr1410:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 16))) (.mul 1 (.v 9))) (.k 4))
private noncomputable def fr1411:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 5)) (.v 3)) (.v 15))
private noncomputable def fr1412:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 4))
private noncomputable def fr1413:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 8))
private noncomputable def fr1414:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 0))) (.mul 4 (.v 6))) (.mul 4 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr1415:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 15) (.mul 2 (.v 0))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 11)))
private noncomputable def fr1416:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 12)) (.mul 1 (.v 4))) (.mul 9 (.v 1))) (.mul 4 (.v 16))) (.mul 2 (.v 5))) (.mul 3 (.v 17))) (.mul 1 (.v 18))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1417:FQ.R:=.le (.k 0) (.add (.add (.add (.v 15) (.v 4)) (.mul 2 (.v 17))) (.mul 2 (.v 7)))
private noncomputable def fr1418:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.mul 2 (.v 20))) (.mul 2 (.v 21)))
private noncomputable def fr1419:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 9))) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1420:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 20))
private noncomputable def fr1421:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 12)) (.mul 3 (.v 15))) (.v 0)) (.mul 13 (.v 1))) (.mul 2 (.v 6))) (.mul 4 (.v 13))) (.mul 2 (.v 10)))
private noncomputable def fr1422:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 4 (.v 13))) (.mul 1 (.v 17))) (.k 4))
private noncomputable def fr1423:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 7)) (.v 5)) (.v 19))
private noncomputable def fr1424:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr1425:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr1426:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr1427:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 12))
private noncomputable def fr1428:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 0))) (.v 13)) (.mul 4 (.v 8))) (.mul 2 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr1429:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 13))) (.mul 9 (.v 1))) (.mul 4 (.v 14))) (.mul 2 (.v 4))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 1 (.v 17))) (.k 0)
private noncomputable def fr1430:FQ.R:=.le (.k 0) (.add (.add (.add (.v 11) (.v 13)) (.mul 2 (.v 15))) (.mul 2 (.v 5)))
private noncomputable def fr1431:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1432:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 20))) (.mul 3 (.v 13))) (.v 1))
private noncomputable def fr1433:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 18))
private noncomputable def fr1434:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 7)) (.mul 3 (.v 11))) (.v 0)) (.mul 13 (.v 1))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 17)))
private noncomputable def fr1435:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.mul 2 (.v 20)))
private noncomputable def fr1436:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 4 (.v 9))) (.mul 1 (.v 15))) (.k 4))
private noncomputable def fr1437:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 15)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr1438:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.v 7)) (.v 9))
private noncomputable def fr1439:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 4))
private noncomputable def fr1440:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 11)) (.v 12)) (.v 8))
private noncomputable def fr1441:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 13) (.mul 2 (.v 0))) (.mul 4 (.v 6))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1442:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 13)) (.mul 1 (.v 4))) (.mul 9 (.v 1))) (.mul 4 (.v 17))) (.mul 2 (.v 5))) (.mul 3 (.v 18))) (.mul 1 (.v 19))) (.mul 1 (.v 11))) (.k 0)
private noncomputable def fr1443:FQ.R:=.le (.k 0) (.add (.add (.add (.v 16) (.v 4)) (.mul 2 (.v 18))) (.mul 2 (.v 7)))
private noncomputable def fr1444:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 10))) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1445:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 13) (.mul 2 (.v 1))) (.v 2)) (.k 1))
private noncomputable def fr1446:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 4 (.v 14))) (.mul 1 (.v 18))) (.k 4))
private noncomputable def fr1447:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 7)) (.v 5)) (.v 9))
private noncomputable def fr1448:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 2)) (.v 4)) (.v 9))
private noncomputable def fr1449:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 5))
private noncomputable def fr1450:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 7))) (.mul 3 (.v 13)))
private noncomputable def fr1451:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 1))) (.mul 9 (.v 7))) (.mul 4 (.v 14))) (.mul 2 (.v 2))) (.mul 3 (.v 8))) (.mul 1 (.v 15))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1452:FQ.R:=.le (.k 0) (.add (.add (.add (.v 12) (.v 1)) (.mul 2 (.v 8))) (.mul 2 (.v 4)))
private noncomputable def fr1453:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1454:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 4))) (.v 13))
private noncomputable def fr1455:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 12)) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 11)))
private noncomputable def fr1456:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 6)) (.mul 3 (.v 12))) (.v 0)) (.mul 13 (.v 7))) (.mul 2 (.v 3))) (.mul 4 (.v 16))) (.mul 2 (.v 10)))
private noncomputable def fr1457:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 4)) (.v 2)) (.v 9))
private noncomputable def fr1458:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 1))
private noncomputable def fr1459:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 1))) (.mul 9 (.v 7))) (.mul 4 (.v 12))) (.mul 2 (.v 2))) (.mul 3 (.v 8))) (.mul 1 (.v 13))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1460:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 15))
private noncomputable def fr1461:FQ.R:=.le (.k 0) (.add (.add (.add (.v 16) (.v 1)) (.mul 2 (.v 8))) (.mul 2 (.v 4)))
private noncomputable def fr1462:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 9))) (.mul 3 (.v 1))) (.v 7))
private noncomputable def fr1463:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 16)) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 11)))
private noncomputable def fr1464:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 3)) (.v 8)) (.k 0))
private noncomputable def fr1465:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 4 (.v 15))) (.mul 1 (.v 8))) (.k 4))
private noncomputable def fr1466:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 4)) (.v 2)) (.v 14))
private noncomputable def fr1467:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.v 8)) (.v 10))
private noncomputable def fr1468:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr1469:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 12)) (.v 13)) (.v 9))
private noncomputable def fr1470:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 14) (.mul 2 (.v 4))) (.mul 4 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr1471:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 13))
private noncomputable def fr1472:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 17) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 13)))
private noncomputable def fr1473:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 14)) (.mul 1 (.v 5))) (.mul 9 (.v 0))) (.mul 4 (.v 18))) (.mul 2 (.v 6))) (.mul 3 (.v 19))) (.mul 1 (.v 20))) (.mul 1 (.v 12))) (.k 0)
private noncomputable def fr1474:FQ.R:=.le (.k 0) (.add (.add (.add (.v 17) (.v 5)) (.mul 2 (.v 19))) (.mul 2 (.v 8)))
private noncomputable def fr1475:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.mul 2 (.v 21))) (.mul 2 (.v 22)))
private noncomputable def fr1476:FQ.R:=.le (.k 0) (.v 22)
private noncomputable def fr1477:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 11))) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1478:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 21))
private noncomputable def fr1479:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 14)) (.mul 3 (.v 17))) (.v 4)) (.mul 13 (.v 0))) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.mul 2 (.v 12)))
private noncomputable def fr1480:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 4 (.v 15))) (.mul 1 (.v 19))) (.k 4))
private noncomputable def fr1481:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 20) (.v 8)) (.v 6)) (.v 10))
private noncomputable def fr1482:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 12)) (.mul 1 (.v 5))) (.mul 9 (.v 0))) (.mul 4 (.v 13))) (.mul 2 (.v 6))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1483:FQ.R:=.le (.k 0) (.add (.add (.add (.v 18) (.v 5)) (.mul 2 (.v 14))) (.mul 2 (.v 8)))
private noncomputable def fr1484:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 18)) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 11)))
private noncomputable def fr1485:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 12) (.mul 2 (.v 0))) (.v 2)) (.k 1))
private noncomputable def fr1486:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 4 (.v 17))) (.mul 1 (.v 14))) (.k 4))
private noncomputable def fr1487:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 8)) (.v 6)) (.v 16))
private noncomputable def fr1488:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 6)) (.v 7)) (.v 5))
private noncomputable def fr1489:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 0))) (.mul 4 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr1490:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 1))) (.mul 9 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 2))) (.mul 3 (.v 13))) (.mul 1 (.v 14))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr1491:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 11)) (.v 9))
private noncomputable def fr1492:FQ.R:=.le (.k 0) (.add (.add (.add (.v 16) (.v 1)) (.mul 2 (.v 13))) (.mul 2 (.v 4)))
private noncomputable def fr1493:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 16)) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fr1494:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 3)) (.v 13)) (.k 0))
private noncomputable def fr1495:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 4 (.v 9))) (.mul 1 (.v 13))) (.k 4))
private noncomputable def fr1496:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 6) (.mul 2 (.v 1))) (.mul 2 (.v 8))) (.mul 2 (.v 11)))
private noncomputable def fr1497:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 6)) (.mul 1 (.v 1))) (.mul 9 (.v 7))) (.mul 4 (.v 12))) (.mul 2 (.v 2))) (.mul 3 (.v 8))) (.mul 1 (.v 13))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr1498:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 16)) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 10)))
private noncomputable def fr1499:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1500:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 7)) (.v 8)) (.v 6))
private noncomputable def fr1501:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 9) (.mul 2 (.v 1))) (.mul 4 (.v 4))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr1502:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 8))
private noncomputable def fr1503:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 9)) (.mul 1 (.v 2))) (.mul 9 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 7))) (.k 0)
private noncomputable def fr1504:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 10))
private noncomputable def fr1505:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 14))) (.mul 2 (.v 5)))
private noncomputable def fr1506:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1507:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 2))) (.v 12))
private noncomputable def fr1508:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 17))
private noncomputable def fr1509:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 4)) (.v 14)) (.k 0))
private noncomputable def fr1510:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 5)) (.v 3)) (.v 16))
private noncomputable def fr1511:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 4))) (.mul 4 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr1512:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 14)))
private noncomputable def fr1513:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 11))
private noncomputable def fr1514:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 7)) (.mul 1 (.v 2))) (.mul 9 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 3))) (.mul 3 (.v 9))) (.mul 1 (.v 16))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr1515:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 12))
private noncomputable def fr1516:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 9))) (.mul 2 (.v 5)))
private noncomputable def fr1517:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 4) (.mul 4 (.v 12))) (.mul 1 (.v 9))) (.k 4))
private noncomputable def fr1518:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 5)) (.v 3)) (.v 17))
private noncomputable def fr1519:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 7))
private noncomputable def fr1520:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fr1521:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.add (.mul 3 (.v 8)) (.mul 1 (.v 1))) (.mul 9 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 2))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 6))) (.k 0)
private noncomputable def fr1522:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 12)) (.v 9))
private noncomputable def fr1523:FQ.R:=.le (.k 0) (.add (.add (.sub (.mul (-2) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 14))) (.mul 2 (.v 4)))
private noncomputable def fr1524:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.mul 4 (.v 8)) (.mul 3 (.v 11))) (.v 0)) (.mul 13 (.v 12))) (.mul 2 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 6)))
private noncomputable def fr1525:FQ.R:=.le (.k 0) (.sub (.add (.mul 3 (.v 3)) (.v 14)) (.k 0))
private noncomputable def fr1526:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 4 (.v 9))) (.mul 1 (.v 14))) (.k 4))
private noncomputable def fr1527:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 4)) (.v 2)) (.v 16))
private noncomputable def frc0:List FQ.C:=[⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr213,fr173],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr213,fr173],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr213,fr173],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr213,fr173],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr213,fr173],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr173,fr213],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩,⟨[fr49,fr41],[1,1]⟩]
private theorem frk1:FQ.allOk 1 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr510,fr511],[1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr510,fr511],[1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr510,fr511],[1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr510,fr511],[1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩,⟨[fr44,fr59,fr173],[1,1,1]⟩]
private theorem frk2:FQ.allOk 2 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr224,fr225,fr21],[4,1,1,4]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr224,fr225,fr21],[4,1,1,4]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr16,fr222,fr223],[1,2,1,1]⟩,⟨[fr20,fr224,fr225,fr21],[4,1,1,4]⟩]
private theorem frk3:FQ.allOk 3 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr21,fr61,fr62,fr12],[4,1,1,3,1]⟩]
private theorem frk4:FQ.allOk 4 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr49,fr52,fr53,fr54,fr55,fr56],[2,1,1,2,2,1]⟩,⟨[fr44,fr355,fr1014,fr1015],[1,1,1,1]⟩,⟨[fr44,fr355,fr1014,fr1015],[1,1,1,1]⟩,⟨[fr44,fr355,fr1014,fr1015],[1,1,1,1]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr44,fr8,fr53,fr57,fr58,fr59,fr60],[2,2,2,1,1,2,1]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr33,fr572,fr16,fr248,fr507,fr573,fr213],[1,3,9,1,5,4,7]⟩,⟨[fr43,fr44,fr45,fr49,fr248,fr507,fr573],[4,7,3,9,1,16,4]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr49,fr301,fr302,fr303,fr247,fr304],[2,8,1,2,8,2]⟩,⟨[fr49,fr301,fr302,fr303,fr247,fr304],[2,8,1,2,8,2]⟩,⟨[fr49,fr301,fr302,fr303,fr247,fr304],[2,8,1,2,8,2]⟩,⟨[fr80,fr8,fr1393,fr1394,fr54,fr1395],[2,2,8,1,8,2]⟩,⟨[fr80,fr8,fr1393,fr1394,fr54,fr1395],[2,2,8,1,8,2]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19],[4,14,3,14,7,24,4,6,3]⟩,⟨[fr0,fr144,fr480,fr640,fr484,fr8,fr641,fr538,fr642],[28,1,21,3,7,16,1,5,4]⟩,⟨[fr0,fr144,fr480,fr640,fr484,fr8,fr641,fr538,fr642],[28,1,21,3,7,16,1,5,4]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10],[24,4,18,14,3,14,7,6,30,4,3]⟩,⟨[fr11,fr933,fr934,fr935,fr18,fr936,fr58,fr273],[3,1,1,1,4,1,2,1]⟩,⟨[fr11,fr933,fr934,fr935,fr18,fr936,fr58,fr273],[3,1,1,1,4,1,2,1]⟩,⟨[fr11,fr933,fr934,fr935,fr18,fr936,fr58,fr273],[3,1,1,1,4,1,2,1]⟩,⟨[fr11,fr933,fr934,fr935,fr18,fr936,fr58,fr273],[3,1,1,1,4,1,2,1]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr33,fr34,fr35,fr36,fr37,fr5,fr38,fr39,fr40,fr16,fr41,fr42],[1,1,1,6,1,2,4,6,3,2,1,2]⟩,⟨[fr43,fr44,fr45,fr3,fr46,fr5,fr47,fr39,fr48,fr49,fr50,fr51],[1,2,1,10,1,2,4,10,5,6,2,4]⟩,⟨[fr207,fr208,fr209,fr39,fr210,fr5,fr102,fr36,fr211,fr212,fr213],[4,2,4,28,2,4,4,4,3,7,8]⟩,⟨[fr207,fr208,fr209,fr39,fr210,fr5,fr102,fr36,fr211,fr212,fr213],[4,2,4,28,2,4,4,4,3,7,8]⟩,⟨[fr20,fr1,fr274,fr30,fr674,fr675,fr277,fr676,fr70,fr280],[2,3,1,1,1,1,4,1,1,1]⟩,⟨[fr20,fr144,fr158,fr146,fr684,fr362,fr685,fr152,fr169,fr538,fr686,fr687],[4,3,4,1,4,8,24,3,3,6,2,6]⟩,⟨[fr11,fr53,fr461,fr618,fr797,fr3,fr798,fr799,fr800,fr130],[3,2,1,2,1,2,1,4,1,1]⟩,⟨[fr11,fr53,fr461,fr618,fr797,fr3,fr798,fr799,fr800,fr130],[3,2,1,2,1,2,1,4,1,1]⟩,⟨[fr11,fr53,fr461,fr618,fr797,fr3,fr798,fr799,fr800,fr130],[3,2,1,2,1,2,1,4,1,1]⟩,⟨[fr20,fr1,fr109,fr458,fr814,fr36,fr815,fr799,fr816,fr130],[2,3,2,1,1,2,1,4,1,1]⟩,⟨[fr20,fr144,fr158,fr146,fr684,fr362,fr685,fr152,fr169,fr538,fr686,fr687],[4,3,4,1,4,8,24,3,3,6,2,6]⟩,⟨[fr11,fr111,fr618,fr876,fr3,fr877,fr878,fr362,fr879,fr130],[3,1,2,1,2,1,2,4,1,1]⟩,⟨[fr11,fr111,fr880,fr3,fr881,fr675,fr851,fr882,fr883],[6,2,2,4,1,1,8,2,2]⟩,⟨[fr11,fr111,fr880,fr3,fr881,fr851,fr675,fr882,fr883],[6,2,2,4,1,8,1,2,2]⟩,⟨[fr20,fr1,fr94,fr910,fr815,fr799,fr914,fr109,fr130],[2,3,1,1,1,4,1,2,1]⟩]
private theorem frk10:FQ.allOk 11 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr20,fr214,fr215,fr216,fr5,fr102,fr217,fr218,fr219,fr220,fr221],[4,1,2,2,16,2,2,2,2,4,1]⟩,⟨[fr11,fr226,fr227,fr228,fr229,fr203,fr39,fr230,fr231,fr16,fr232,fr233],[4,8,4,8,8,52,8,8,16,20,1,13]⟩,⟨[fr20,fr1,fr274,fr275,fr276,fr8,fr277,fr278,fr279,fr70,fr280],[2,9,3,3,1,1,12,1,3,6,3]⟩,⟨[fr11,fr226,fr227,fr228,fr229,fr203,fr39,fr230,fr231,fr16,fr232,fr233],[4,8,4,8,8,52,8,8,16,20,1,13]⟩,⟨[fr11,fr226,fr227,fr228,fr229,fr203,fr39,fr230,fr231,fr16,fr232,fr233],[4,8,4,8,8,52,8,8,16,20,1,13]⟩,⟨[fr20,fr305,fr306,fr307,fr308,fr309,fr310,fr203,fr39,fr95,fr311,fr59,fr5],[28,20,3,14,14,20,3,20,20,6,8,26,28]⟩,⟨[fr318,fr319,fr320,fr321,fr5,fr322,fr323,fr219,fr324,fr102],[1,2,2,2,2,2,2,2,1,4]⟩,⟨[fr133,fr325,fr326,fr327,fr39,fr5,fr328,fr329,fr219,fr330,fr331],[2,1,2,2,16,2,2,4,2,4,1]⟩,⟨[fr20,fr214,fr215,fr216,fr5,fr102,fr217,fr218,fr219,fr220,fr221],[4,1,2,2,16,2,2,2,2,4,1]⟩,⟨[fr11,fr226,fr227,fr228,fr229,fr203,fr39,fr230,fr231,fr16,fr232,fr233],[4,8,4,8,8,52,8,8,16,20,1,13]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr247,fr439,fr438,fr53,fr440],[4,2,2,1,2,1,4,8,2,4,1]⟩,⟨[fr11,fr53,fr461,fr235,fr434,fr462,fr3,fr203,fr247,fr439,fr463,fr440],[4,4,2,2,1,2,4,1,4,8,2,1]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr247,fr439,fr438,fr53,fr440],[4,2,2,1,2,1,4,8,2,4,1]⟩,⟨[fr33,fr34,fr35,fr618,fr619,fr195,fr620,fr203,fr621,fr16,fr622,fr623],[1,1,1,4,2,4,1,16,1,7,2,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr247,fr439,fr438,fr53,fr440],[4,2,2,1,2,1,4,8,2,4,1]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr247,fr439,fr438,fr53,fr440],[4,2,2,1,2,1,4,8,2,4,1]⟩,⟨[fr33,fr34,fr35,fr618,fr619,fr195,fr620,fr203,fr621,fr16,fr622,fr623],[1,1,1,4,2,4,1,16,1,7,2,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr439,fr131,fr438,fr53,fr440,fr21],[4,2,2,1,2,8,1,2,4,1,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr247,fr131,fr439,fr438,fr53,fr440],[4,2,2,1,2,4,1,8,2,4,1]⟩,⟨[fr33,fr34,fr35,fr618,fr619,fr195,fr620,fr203,fr621,fr16,fr622,fr623],[1,1,1,4,2,4,1,16,1,7,2,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr439,fr438,fr53,fr440,fr21],[4,2,2,1,2,1,8,2,4,1,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr439,fr438,fr53,fr440,fr21],[4,2,2,1,2,1,8,2,4,1,4]⟩,⟨[fr11,fr53,fr461,fr235,fr434,fr462,fr3,fr203,fr439,fr463,fr440,fr21],[4,4,2,2,1,2,4,1,8,2,1,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr439,fr438,fr53,fr440,fr21],[4,2,2,1,2,1,8,2,4,1,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr439,fr438,fr53,fr440,fr21],[4,2,2,1,2,1,8,2,4,1,4]⟩,⟨[fr11,fr53,fr461,fr235,fr434,fr462,fr3,fr203,fr439,fr463,fr440,fr21],[4,4,2,2,1,2,4,1,8,2,1,4]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr203,fr439,fr438,fr53,fr440,fr21],[4,2,2,1,2,1,8,2,4,1,4]⟩]
private theorem frk11:FQ.allOk 12 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr49,fr123,fr124,fr125,fr126,fr127,fr128,fr129,fr130,fr131,fr95,fr132],[10,2,1,4,2,8,10,5,2,4,2,3]⟩,⟨[fr11,fr53,fr199,fr200,fr201,fr14,fr202,fr70,fr203,fr204,fr205,fr16,fr206,fr31],[4,20,1,5,10,2,10,60,10,10,10,22,16,2]⟩,⟨[fr20,fr1,fr312,fr313,fr314,fr36,fr315,fr316,fr128,fr317,fr18,fr203],[2,1,4,1,1,1,1,1,1,1,4,2]⟩,⟨[fr11,fr53,fr199,fr200,fr201,fr14,fr202,fr70,fr203,fr204,fr205,fr16,fr206,fr31],[4,20,1,5,10,2,10,60,10,10,10,22,16,2]⟩,⟨[fr388,fr290,fr277,fr291,fr389,fr390,fr128,fr109,fr195,fr391,fr392,fr20,fr393],[2,2,8,4,3,2,3,4,8,12,2,4,3]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr400,fr30,fr247,fr436,fr437,fr438,fr53],[20,8,8,4,8,12,32,24,1,3,8,16]⟩,⟨[fr20,fr370,fr290,fr277,fr291,fr389,fr456,fr8,fr128,fr109,fr195,fr391,fr457,fr393],[4,2,2,8,4,3,2,4,3,4,8,12,2,3]⟩,⟨[fr11,fr53,fr461,fr235,fr434,fr462,fr3,fr400,fr30,fr247,fr436,fr437,fr463],[20,16,8,8,4,8,16,12,32,24,1,3,8]⟩,⟨[fr33,fr234,fr346,fr542,fr543,fr544,fr545,fr39,fr376,fr546,fr16,fr248,fr507,fr547],[8,8,5,5,48,4,12,8,24,24,43,3,16,4]⟩,⟨[fr20,fr144,fr560,fr677,fr678,fr679,fr5,fr376,fr102,fr680,fr8,fr538,fr681,fr569],[8,3,3,3,2,2,4,4,8,4,6,6,4,1]⟩,⟨[fr20,fr144,fr560,fr677,fr678,fr679,fr5,fr376,fr102,fr680,fr8,fr538,fr681,fr682],[8,2,2,2,1,2,2,4,12,4,4,4,4,1]⟩,⟨[fr388,fr290,fr277,fr291,fr389,fr390,fr128,fr109,fr195,fr391,fr392,fr20,fr393],[2,2,8,4,3,2,3,4,8,12,2,4,3]⟩,⟨[fr20,fr144,fr560,fr677,fr678,fr679,fr5,fr376,fr102,fr680,fr8,fr538,fr681,fr569],[8,3,3,3,2,2,4,4,8,4,6,6,4,1]⟩,⟨[fr20,fr144,fr560,fr677,fr678,fr679,fr5,fr376,fr102,fr680,fr8,fr538,fr681,fr682],[8,2,2,2,1,2,2,4,12,4,4,4,4,1]⟩,⟨[fr11,fr433,fr235,fr434,fr435,fr400,fr30,fr247,fr436,fr437,fr438,fr53],[20,8,8,4,8,12,32,24,1,3,8,16]⟩,⟨[fr11,fr53,fr461,fr235,fr434,fr462,fr3,fr400,fr30,fr247,fr436,fr437,fr463],[20,16,8,8,4,8,16,12,32,24,1,3,8]⟩,⟨[fr11,fr53,fr378,fr1194,fr1195,fr195,fr400,fr247,fr851,fr436,fr437,fr1196,fr102],[20,8,8,4,8,8,12,24,32,1,3,8,8]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr20,fr21,fr8,fr22,fr23,fr24,fr25,fr26,fr27,fr28,fr29,fr30,fr31,fr32],[4,12,30,6,3,12,6,24,30,15,2,8,2,9]⟩,⟨[fr11,fr53,fr199,fr200,fr201,fr14,fr285,fr286,fr287,fr128,fr288,fr289,fr16,fr31,fr203],[4,4,1,5,10,2,4,8,10,10,10,10,18,2,16]⟩,⟨[fr11,fr53,fr199,fr200,fr201,fr14,fr285,fr286,fr287,fr128,fr288,fr289,fr16,fr31,fr203],[4,4,1,5,10,2,4,8,10,10,10,10,18,2,16]⟩,⟨[fr20,fr370,fr226,fr371,fr372,fr8,fr373,fr374,fr203,fr375,fr27,fr376,fr377],[4,4,2,1,2,4,2,2,2,2,1,4,1]⟩,⟨[fr20,fr144,fr158,fr159,fr606,fr341,fr169,fr607,fr385,fr608,fr14,fr172,fr143],[2,1,5,3,3,1,1,2,12,3,6,4,3]⟩,⟨[fr33,fr234,fr346,fr542,fr543,fr30,fr661,fr219,fr662,fr663,fr664,fr185,fr16,fr248,fr507],[2,6,1,1,20,2,6,14,10,2,2,4,23,1,4]⟩,⟨[fr33,fr234,fr346,fr542,fr543,fr30,fr661,fr219,fr662,fr663,fr664,fr185,fr16,fr248,fr507],[2,6,1,1,20,2,6,14,10,2,2,4,23,1,4]⟩,⟨[fr0,fr133,fr325,fr326,fr948,fr949,fr950,fr951,fr27,fr952,fr109,fr953,fr954,fr128,fr955],[40,40,2,16,2,28,16,16,16,20,12,5,7,32,2]⟩,⟨[fr20,fr1,fr980,fr3,fr1283,fr195,fr1284,fr1285,fr1367,fr505,fr1368,fr1369,fr1370,fr14,fr883],[28,22,4,8,6,6,12,14,3,24,1,3,6,12,6]⟩,⟨[fr20,fr1,fr980,fr3,fr1283,fr195,fr1284,fr1285,fr1367,fr505,fr1368,fr1369,fr1370,fr14,fr883],[28,22,4,8,6,6,12,14,3,24,1,3,6,12,6]⟩,⟨[fr11,fr290,fr1387,fr1388,fr30,fr713,fr1389,fr27,fr36,fr247,fr1390,fr1391,fr14,fr1392],[4,2,1,2,2,8,1,1,8,12,2,2,4,1]⟩,⟨[fr20,fr1,fr980,fr3,fr1283,fr195,fr1284,fr1285,fr1367,fr505,fr1368,fr1369,fr1370,fr14,fr883],[28,22,4,8,6,6,12,14,3,24,1,3,6,12,6]⟩,⟨[fr11,fr290,fr1387,fr1388,fr30,fr713,fr1389,fr27,fr36,fr247,fr1390,fr1391,fr14,fr1392],[4,2,1,2,2,8,1,1,8,12,2,2,4,1]⟩]
private theorem frk13:FQ.allOk 14 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr388,fr609,fr610,fr611,fr156,fr612,fr613,fr95,fr614,fr615,fr616,fr617,fr20,fr130],[4,16,4,3,48,6,14,16,9,12,12,4,8,4]⟩,⟨[fr388,fr609,fr610,fr611,fr156,fr612,fr613,fr95,fr614,fr615,fr616,fr617,fr20,fr130],[4,16,4,3,48,6,14,16,9,12,12,4,8,4]⟩,⟨[fr80,fr609,fr610,fr611,fr8,fr156,fr890,fr612,fr613,fr95,fr614,fr615,fr616,fr617,fr130],[4,24,4,3,8,48,2,6,18,16,11,12,12,4,4]⟩,⟨[fr20,fr1,fr94,fr910,fr911,fr156,fr912,fr799,fr614,fr913,fr914,fr109,fr915,fr130],[4,14,6,6,1,16,2,24,3,4,6,12,4,6]⟩,⟨[fr43,fr44,fr884,fr926,fr927,fr36,fr156,fr928,fr173,fr55,fr749,fr929,fr930,fr931,fr143],[3,6,4,3,4,8,48,2,6,2,16,12,4,12,4]⟩,⟨[fr43,fr44,fr884,fr926,fr927,fr36,fr156,fr928,fr195,fr173,fr55,fr932,fr929,fr930,fr143],[3,6,4,3,4,8,48,2,16,6,2,12,12,4,4]⟩,⟨[fr388,fr290,fr64,fr1350,fr5,fr1351,fr1352,fr70,fr89,fr1217,fr1241,fr1353,fr1354,fr20],[2,2,5,1,10,2,28,10,8,46,6,2,2,4]⟩,⟨[fr0,fr133,fr1333,fr70,fr1380,fr89,fr1381,fr53,fr1382,fr1383,fr799,fr1384,fr1385,fr1386,fr5,fr369],[440,332,12,24,4,4,76,136,2,112,16,15,7,4,8,4]⟩,⟨[fr133,fr1333,fr70,fr1380,fr89,fr1381,fr53,fr1382,fr1383,fr362,fr329,fr1384,fr1385,fr1386,fr5,fr369],[2,12,24,4,4,76,26,2,2,16,110,15,7,4,8,4]⟩,⟨[fr0,fr133,fr1333,fr70,fr1380,fr89,fr1381,fr53,fr1382,fr1383,fr799,fr1384,fr1385,fr1386,fr5,fr369],[440,332,12,24,4,4,76,136,2,112,16,15,7,4,8,4]⟩,⟨[fr133,fr1333,fr70,fr1380,fr89,fr1381,fr53,fr1382,fr1383,fr362,fr329,fr1384,fr1385,fr1386,fr5,fr369],[2,12,24,4,4,76,26,2,2,16,110,15,7,4,8,4]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr20,fr123,fr187,fr188,fr189,fr190,fr191,fr192,fr109,fr156,fr193,fr194,fr195,fr196,fr197,fr198],[24,2,5,1,10,4,2,10,72,10,11,11,21,20,1,3]⟩,⟨[fr20,fr1,fr109,fr267,fr174,fr268,fr269,fr270,fr271,fr136,fr180,fr8,fr183,fr185,fr272,fr58,fr273],[16,48,6,16,8,8,16,5,8,8,8,8,2,64,16,42,8]⟩,⟨[fr20,fr1,fr109,fr267,fr174,fr268,fr269,fr270,fr271,fr136,fr180,fr8,fr185,fr183,fr272,fr58,fr273],[16,48,6,16,8,8,16,5,8,8,8,8,64,2,16,42,8]⟩,⟨[fr11,fr290,fr291,fr292,fr293,fr75,fr295,fr333,fr136,fr297,fr16,fr219,fr298,fr102,fr300,fr128],[6,2,2,2,2,2,3,2,2,2,2,8,4,14,2,8]⟩,⟨[fr20,fr123,fr187,fr188,fr189,fr190,fr191,fr192,fr109,fr156,fr193,fr194,fr195,fr196,fr197,fr198],[24,2,5,1,10,4,2,10,72,10,11,11,21,20,1,3]⟩,⟨[fr33,fr234,fr360,fr361,fr362,fr363,fr364,fr365,fr195,fr247,fr248,fr366,fr367,fr368,fr252,fr369],[2,6,6,6,12,36,6,2,24,32,2,1,7,6,4,2]⟩,⟨[fr11,fr53,fr378,fr379,fr380,fr381,fr382,fr75,fr383,fr136,fr384,fr385,fr386,fr387,fr128,fr21],[34,19,13,3,5,3,13,13,3,3,3,52,2,13,13,12]⟩,⟨[fr0,fr144,fr480,fr481,fr376,fr482,fr21,fr483,fr484,fr95,fr153,fr485,fr486,fr487,fr102,fr488,fr489],[268,13,203,8,8,84,56,2,69,32,13,7,21,8,8,24,8]⟩,⟨[fr43,fr44,fr998,fr999,fr1009,fr1010,fr1011,fr1012,fr95,fr173,fr1004,fr1005,fr1013,fr102,fr489],[3,1,2,4,4,2,2,2,16,1,3,10,4,8,4]⟩,⟨[fr43,fr987,fr70,fr926,fr1096,fr1097,fr1098,fr75,fr1099,fr385,fr1100,fr1101,fr1102,fr128,fr1103,fr20],[2,52,24,2,24,12,24,24,4,96,3,1,24,24,8,36]⟩,⟨[fr20,fr916,fr917,fr1167,fr1009,fr1168,fr1011,fr1169,fr95,fr247,fr153,fr1170,fr1013,fr102,fr489],[8,9,5,12,12,4,4,4,48,5,9,32,12,24,12]⟩,⟨[fr43,fr987,fr70,fr926,fr1096,fr1097,fr1098,fr75,fr1099,fr385,fr1100,fr1101,fr1102,fr128,fr1103,fr20],[2,52,24,2,24,12,24,24,4,96,3,1,24,24,8,36]⟩,⟨[fr43,fr44,fr109,fr145,fr1197,fr1198,fr89,fr1123,fr195,fr173,fr1004,fr1199,fr485,fr1200,fr1201,fr203],[5,5,8,8,4,8,8,12,32,29,5,20,1,3,8,8]⟩,⟨[fr1332,fr1333,fr70,fr1334,fr89,fr1335,fr53,fr1336,fr1337,fr273,fr30,fr231,fr1338,fr1339,fr1340,fr39,fr1341],[4,24,48,8,8,140,52,2,2,4,32,212,31,11,8,8,4]⟩,⟨[fr1332,fr1333,fr1371,fr1372,fr1373,fr106,fr1374,fr53,fr1375,fr1376,fr280,fr219,fr675,fr1377,fr1378,fr1379,fr128],[4,32,64,30,24,24,316,14,42,10,54,96,402,25,37,24,108]⟩]
private theorem frk15:FQ.allOk 16 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr20,fr123,fr187,fr188,fr189,fr190,fr191,fr281,fr282,fr271,fr136,fr283,fr284,fr195,fr197,fr156,fr198],[4,2,5,1,10,4,2,8,10,10,10,11,11,13,1,20,3]⟩,⟨[fr11,fr290,fr291,fr292,fr293,fr75,fr294,fr295,fr296,fr179,fr297,fr219,fr247,fr298,fr299,fr300,fr128],[12,4,4,4,4,4,28,6,4,4,4,16,24,1,7,4,16]⟩,⟨[fr20,fr123,fr187,fr188,fr189,fr190,fr191,fr281,fr282,fr271,fr136,fr283,fr284,fr195,fr197,fr156,fr198],[4,2,5,1,10,4,2,8,10,10,10,11,11,13,1,20,3]⟩,⟨[fr11,fr290,fr291,fr332,fr292,fr293,fr75,fr294,fr295,fr296,fr179,fr297,fr219,fr298,fr299,fr300,fr128],[12,2,14,6,14,2,2,32,15,14,14,14,8,2,8,2,32]⟩,⟨[fr11,fr394,fr109,fr267,fr174,fr395,fr396,fr397,fr398,fr399,fr400,fr102,fr106,fr247,fr401,fr58],[1,1,2,1,1,1,1,2,1,1,4,1,4,8,1,2]⟩,⟨[fr11,fr394,fr109,fr458,fr174,fr395,fr396,fr397,fr398,fr399,fr36,fr400,fr102,fr106,fr247,fr401],[1,1,4,1,1,1,1,2,1,1,2,4,1,4,8,1]⟩,⟨[fr33,fr94,fr174,fr593,fr594,fr128,fr595,fr16,fr106,fr596,fr507,fr597,fr598,fr39,fr108,fr109],[10,2,2,5,1,10,2,12,8,10,20,41,5,148,2,4]⟩,⟨[fr11,fr433,fr235,fr688,fr689,fr690,fr691,fr692,fr693,fr168,fr694,fr695,fr696,fr53,fr697],[38,14,8,12,4,3,6,14,12,56,9,4,14,16,6]⟩,⟨[fr11,fr433,fr643,fr644,fr645,fr646,fr179,fr648,fr726,fr558,fr727,fr728,fr651,fr729,fr479],[6,6,12,6,6,1,40,12,2,24,3,12,6,4,2]⟩,⟨[fr0,fr63,fr2,fr740,fr611,fr741,fr179,fr136,fr742,fr743,fr95,fr744,fr745,fr21,fr746,fr130],[88,4,68,4,3,9,48,18,24,18,16,12,4,8,3,4]⟩,⟨[fr11,fr433,fr643,fr644,fr645,fr646,fr179,fr648,fr726,fr727,fr558,fr728,fr651,fr729,fr479],[6,6,12,6,6,1,40,12,2,3,24,12,6,4,2]⟩,⟨[fr33,fr234,fr360,fr30,fr195,fr809,fr362,fr810,fr811,fr16,fr376,fr248,fr507,fr812,fr179,fr813,fr479],[1,3,1,1,1,1,2,1,1,3,4,1,2,5,17,1,1]⟩,⟨[fr33,fr234,fr346,fr334,fr347,fr634,fr896,fr30,fr179,fr638,fr231,fr89,fr247,fr55,fr432,fr897,fr898,fr725],[1,2,1,2,1,1,2,4,16,1,4,8,1,2,4,4,2,2]⟩,⟨[fr0,fr133,fr901,fr902,fr376,fr903,fr136,fr904,fr156,fr905,fr906,fr54,fr907,fr908,fr58,fr909,fr280],[100,76,4,3,4,10,48,1,20,26,20,16,12,4,4,2,4]⟩,⟨[fr20,fr916,fr917,fr452,fr918,fr919,fr920,fr179,fr921,fr247,fr607,fr385,fr922,fr923,fr58,fr924,fr479],[8,7,14,12,7,12,2,144,4,14,6,48,36,12,24,36,12]⟩,⟨[fr20,fr916,fr917,fr452,fr918,fr919,fr920,fr179,fr921,fr219,fr247,fr607,fr925,fr922,fr923,fr58,fr479],[8,7,14,12,7,12,2,144,4,48,14,6,36,36,12,24,12]⟩,⟨[fr20,fr1,fr980,fr981,fr3,fr982,fr75,fr940,fr983,fr984,fr179,fr7,fr749,fr9,fr985,fr986,fr203,fr143],[28,34,10,14,6,8,8,44,18,14,14,14,32,1,11,8,44,8]⟩,⟨[fr43,fr44,fr998,fr999,fr1000,fr1001,fr1002,fr1003,fr95,fr173,fr1004,fr1005,fr1006,fr1007,fr1008,fr102,fr489],[7,3,4,8,12,8,4,4,32,11,7,24,1,3,8,16,8]⟩,⟨[fr1072,fr1073,fr1074,fr1075,fr1076,fr106,fr1077,fr1078,fr1079,fr1080,fr1081,fr329,fr185,fr1082,fr1083,fr1084],[8,24,8,1,8,24,44,6,3,16,4,40,32,1,11,8]⟩,⟨[fr0,fr133,fr901,fr30,fr39,fr1202,fr27,fr1203,fr128,fr1204,fr136,fr113,fr54,fr1205,fr1206,fr1207,fr58,fr280],[140,106,4,4,12,12,36,1,24,36,1,24,16,3,9,4,4,4]⟩,⟨[fr20,fr63,fr81,fr102,fr1226,fr1227,fr1125,fr179,fr1228,fr1229,fr219,fr675,fr1230,fr1231,fr477,fr21,fr479],[8,12,17,34,12,28,19,38,4,38,48,132,26,10,12,24,12]⟩,⟨[fr11,fr111,fr36,fr876,fr3,fr1249,fr1250,fr1251,fr179,fr1252,fr799,fr1253,fr879,fr1254,fr21,fr130],[8,6,6,6,12,3,6,6,7,6,24,4,6,7,16,6]⟩,⟨[fr0,fr1,fr2,fr1262,fr1263,fr195,fr203,fr1264,fr1265,fr136,fr276,fr743,fr1266,fr851,fr1267,fr1268,fr102,fr1269],[108,26,84,6,12,12,16,3,10,20,30,20,3,48,4,12,12,6]⟩,⟨[fr1321,fr1262,fr1322,fr1323,fr1324,fr149,fr100,fr102,fr1325,fr1326,fr1327,fr376,fr55,fr1328,fr1329,fr1330,fr1331,fr27],[22,16,4,8,16,16,60,16,26,4,8,64,72,44,7,11,16,16]⟩,⟨[fr11,fr111,fr1342,fr435,fr3,fr400,fr1355,fr1356,fr156,fr1357,fr1358,fr30,fr247,fr1359,fr1360,fr438],[20,8,8,8,16,28,4,4,8,8,4,32,40,3,7,8]⟩,⟨[fr1072,fr1488,fr1489,fr39,fr1490,fr106,fr1491,fr20,fr1492,fr1493,fr1327,fr376,fr131,fr1494,fr1495,fr1084,fr355],[4,4,12,24,4,4,76,24,2,2,4,16,112,15,7,4,8]⟩,⟨[fr1072,fr1488,fr1489,fr1519,fr1520,fr1521,fr149,fr1522,fr20,fr1523,fr1524,fr1327,fr89,fr1217,fr1525,fr1526,fr1527,fr355],[2,2,16,32,15,12,12,164,5,22,5,29,48,207,12,20,12,58]⟩]
private theorem frk16:FQ.allOk 17 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr133,fr8,fr22,fr14,fr134,fr75,fr135,fr136,fr109,fr137,fr138,fr139,fr85,fr30,fr140,fr141,fr39,fr142,fr143],[2,130,18,36,8,8,72,130,38,65,2,2,73,32,24,8,8,71,8]⟩,⟨[fr0,fr144,fr145,fr146,fr147,fr148,fr149,fr150,fr151,fr85,fr152,fr70,fr8,fr89,fr153,fr154,fr155,fr156,fr157],[508,47,16,385,84,16,16,84,46,84,131,68,224,64,47,56,16,16,48]⟩,⟨[fr20,fr1,fr94,fr174,fr175,fr176,fr177,fr178,fr85,fr179,fr180,fr181,fr182,fr8,fr183,fr184,fr185,fr186,fr109],[8,44,20,12,12,20,12,12,12,12,8,4,4,12,3,7,80,20,40]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr448,fr149,fr247,fr450,fr454,fr455,fr58],[2,1,2,1,2,1,1,2,2,4,8,9,1,4,2,4]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr444,fr445,fr27,fr465,fr95,fr448,fr149,fr247,fr450,fr454,fr466],[2,1,4,2,1,2,1,1,2,2,4,4,8,9,1,4,2]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr128,fr149,fr247,fr507,fr591,fr592,fr455,fr58],[2,2,2,2,2,1,1,2,2,12,8,14,4,4,4,2,4]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr128,fr149,fr247,fr454,fr591,fr455,fr58],[2,2,2,2,2,1,1,2,2,12,8,6,4,4,2,4]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr448,fr149,fr247,fr450,fr507,fr41,fr455,fr58],[6,5,2,5,2,5,1,10,2,20,8,25,1,12,4,2,4]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr448,fr149,fr247,fr450,fr507,fr592,fr455,fr58],[2,1,2,1,2,1,1,2,2,4,8,17,1,4,4,2,4]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr448,fr149,fr247,fr450,fr507,fr41,fr455,fr58],[6,5,2,5,2,5,1,10,2,20,8,25,1,12,4,2,4]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr448,fr149,fr247,fr450,fr507,fr592,fr455,fr58],[2,1,2,1,2,1,1,2,2,4,8,17,1,4,4,2,4]⟩,⟨[fr33,fr34,fr452,fr442,fr443,fr444,fr445,fr27,fr453,fr448,fr149,fr247,fr450,fr454,fr455,fr58],[2,1,2,1,2,1,1,2,2,4,8,9,1,4,2,4]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr444,fr445,fr27,fr465,fr95,fr448,fr149,fr247,fr450,fr507,fr41,fr466],[6,5,4,2,5,2,5,1,10,2,4,20,8,25,1,12,4,2]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr444,fr445,fr27,fr465,fr95,fr448,fr149,fr247,fr450,fr507,fr592,fr466],[2,1,4,2,1,2,1,1,2,2,4,4,8,17,1,4,4,2]⟩,⟨[fr20,fr144,fr560,fr70,fr817,fr362,fr818,fr819,fr665,fr820,fr75,fr821,fr822,fr39,fr823,fr824,fr8,fr538,fr825],[28,4,4,4,4,4,6,6,3,12,16,6,4,8,4,14,20,17,8]⟩,⟨[fr20,fr144,fr560,fr677,fr95,fr826,fr827,fr528,fr828,fr89,fr829,fr830,fr5,fr831,fr683,fr8,fr538,fr832,fr833],[12,2,2,2,2,2,3,1,4,8,2,2,8,2,6,8,7,4,1]⟩,⟨[fr44,fr850,fr145,fr851,fr730,fr30,fr852,fr853,fr54,fr854,fr855,fr85,fr70,fr376,fr173,fr856,fr857,fr858],[2,6,6,24,10,2,8,6,12,2,2,11,8,24,34,1,6,10]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr512,fr780,fr128,fr872,fr95,fr784,fr873,fr18,fr75,fr450,fr507,fr874,fr875,fr497],[96,144,32,16,75,32,48,96,16,32,192,16,261,64,21,192,36,16,16]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr444,fr445,fr27,fr465,fr95,fr128,fr149,fr247,fr454,fr591,fr466],[2,2,4,2,2,2,1,1,2,2,4,12,8,6,4,4,2]⟩,⟨[fr33,fr234,fr360,fr30,fr195,fr809,fr362,fr294,fr899,fr900,fr376,fr247,fr248,fr432,fr603,fr772,fr813,fr479],[4,4,4,4,4,4,8,44,4,4,16,40,4,8,1,11,4,4]⟩,⟨[fr0,fr1,fr378,fr937,fr938,fr939,fr75,fr940,fr14,fr941,fr942,fr943,fr85,fr944,fr945,fr385,fr946,fr947,fr300],[272,28,4,204,4,20,40,76,72,24,4,20,4,68,8,80,1,11,20]⟩,⟨[fr20,fr1,fr94,fr174,fr956,fr957,fr958,fr959,fr960,fr961,fr85,fr962,fr343,fr889,fr109],[8,12,4,2,2,2,4,4,1,2,2,1,16,4,8]⟩,⟨[fr11,fr290,fr1016,fr1017,fr1018,fr75,fr294,fr70,fr1019,fr1020,fr943,fr85,fr1021,fr1022,fr247,fr385,fr299,fr300],[20,2,2,2,12,24,48,4,13,2,12,2,1,4,44,48,8,12]⟩,⟨[fr43,fr1023,fr1024,fr376,fr1025,fr1026,fr1027,fr1028,fr1029,fr362,fr173,fr262,fr1005,fr1030,fr1031],[2,2,2,4,16,1,2,1,2,8,16,2,6,4,2]⟩,⟨[fr43,fr987,fr360,fr988,fr661,fr219,fr1132,fr1133,fr362,fr1134,fr1135,fr993,fr1136,fr558,fr248,fr812,fr1137,fr813,fr479],[40,1072,348,28,28,56,348,14,696,300,40,174,28,1392,40,47,85,348,348]⟩,⟨[fr20,fr63,fr81,fr82,fr1208,fr1209,fr1210,fr14,fr1211,fr1212,fr85,fr88,fr185,fr90,fr91,fr1213,fr21,fr128,fr584],[56,84,108,216,108,84,32,236,54,28,22,36,336,49,203,84,168,196,12]⟩,⟨[fr20,fr63,fr81,fr1218,fr102,fr219,fr1219,fr58,fr1220,fr85,fr1221,fr1222,fr185,fr1223,fr1224,fr1225,fr21,fr725],[144,8,87,104,174,208,8,164,41,82,72,82,32,145,87,8,16,8]⟩,⟨[fr20,fr1,fr109,fr458,fr174,fr268,fr269,fr36,fr271,fr179,fr136,fr180,fr85,fr185,fr1232,fr272,fr1233,fr273],[2,5,6,2,1,1,2,4,1,8,1,1,1,8,2,2,1,1]⟩,⟨[fr80,fr12,fr610,fr8,fr1255,fr1256,fr156,fr1257,fr85,fr1258,fr95,fr536,fr1259,fr1260,fr617,fr1261,fr130],[2,2,2,4,1,2,8,2,5,2,8,8,2,2,2,5,2]⟩,⟨[fr20,fr1,fr980,fr3,fr1283,fr195,fr1284,fr1285,fr1286,fr1287,fr1288,fr1289,fr505,fr1267,fr1290,fr1291,fr14,fr883],[64,76,10,32,24,24,12,32,6,12,12,12,96,7,3,24,24,24]⟩,⟨[fr511,fr1292,fr81,fr1293,fr1294,fr1295,fr106,fr721,fr1296,fr1220,fr85,fr1222,fr883,fr219,fr247,fr1297,fr1298,fr128],[9,2,5,10,4,2,2,36,5,1,2,2,1,8,36,4,2,2]⟩,⟨[fr11,fr433,fr1342,fr1343,fr1344,fr1345,fr1346,fr713,fr647,fr85,fr1347,fr27,fr75,fr247,fr1348,fr1349,fr121,fr53],[12,8,8,4,4,8,8,20,4,8,8,8,32,56,5,1,8,16]⟩,⟨[fr0,fr1,fr2,fr1262,fr1361,fr1299,fr1362,fr75,fr685,fr14,fr1363,fr552,fr85,fr1364,fr475,fr385,fr1365,fr1366,fr128],[60,2,46,2,1,2,2,2,4,12,1,3,6,16,6,8,2,2,4]⟩,⟨[fr0,fr963,fr964,fr1396,fr1397,fr1398,fr75,fr21,fr1399,fr1400,fr85,fr974,fr1401,fr1402,fr558,fr1403,fr1404,fr53],[84,6,10,66,6,6,6,8,3,8,16,24,16,3,24,2,6,12]⟩,⟨[fr20,fr963,fr964,fr1397,fr1405,fr376,fr1406,fr106,fr1407,fr307,fr1408,fr1409,fr185,fr1403,fr1410,fr1411,fr53],[28,6,22,6,4,8,6,6,12,14,3,3,24,1,3,6,12]⟩,⟨[fr1072,fr1073,fr1074,fr1496,fr1497,fr75,fr1460,fr1461,fr85,fr203,fr1498,fr376,fr329,fr1465,fr1466,fr355,fr1499],[2,4,2,1,2,2,8,1,1,2,1,8,12,2,2,4,1]⟩]
private theorem frk17:FQ.allOk 18 frc17=true:=by decide +kernel
private noncomputable def frc18:List FQ.C:=[⟨[fr20,fr963,fr964,fr1397,fr1511,fr1512,fr1513,fr75,fr1514,fr240,fr1515,fr307,fr1516,fr168,fr1403,fr1517,fr1518,fr53],[68,6,26,6,3,11,6,22,6,6,24,34,6,24,5,3,6,24]⟩]
private theorem frk18:FQ.allOk 18 frc18=true:=by decide +kernel
private noncomputable def frc19:List FQ.C:=[⟨[fr80,fr12,fr81,fr82,fr83,fr84,fr8,fr85,fr58,fr86,fr87,fr68,fr88,fr89,fr90,fr91,fr92,fr93],[4,14,6,12,6,4,8,14,2,7,5,10,2,16,4,8,4,5]⟩,⟨[fr11,fr111,fr36,fr112,fr113,fr114,fr115,fr3,fr116,fr85,fr14,fr117,fr118,fr68,fr119,fr75,fr120,fr121,fr122],[16,4,46,6,12,6,4,8,48,46,2,23,5,10,2,16,4,4,5]⟩,⟨[fr33,fr253,fr254,fr255,fr256,fr257,fr149,fr258,fr259,fr260,fr261,fr75,fr247,fr262,fr263,fr264,fr265,fr58,fr266],[2,4,8,2,4,4,4,28,2,2,2,16,24,2,1,7,4,8,4]⟩,⟨[fr0,fr63,fr2,fr467,fr468,fr469,fr470,fr471,fr68,fr472,fr473,fr85,fr474,fr475,fr376,fr476,fr477,fr478,fr479],[112,4,84,8,8,4,3,11,80,2,8,22,28,22,16,20,4,1,4]⟩,⟨[fr20,fr1,fr94,fr548,fr549,fr550,fr551,fr552,fr68,fr553,fr85,fr180,fr554,fr555,fr556,fr557,fr558,fr559,fr479],[20,86,30,60,60,30,1,4,256,60,8,10,8,60,1,64,120,30,30]⟩,⟨[fr33,fr234,fr36,fr548,fr30,fr599,fr106,fr600,fr601,fr602,fr219,fr247,fr248,fr507,fr603,fr604,fr605,fr479],[4,12,4,4,4,4,4,52,4,4,16,40,4,8,3,13,4,4]⟩,⟨[fr33,fr234,fr346,fr159,fr347,fr634,fr564,fr635,fr636,fr68,fr637,fr638,fr231,fr106,fr247,fr55,fr432,fr639,fr171,fr497],[1,2,1,2,1,1,4,4,2,32,4,1,4,8,1,2,4,8,2,2]⟩,⟨[fr33,fr234,fr36,fr548,fr30,fr599,fr106,fr600,fr601,fr602,fr219,fr247,fr248,fr432,fr603,fr604,fr605,fr479],[4,4,4,4,4,4,4,28,4,4,16,24,4,8,1,7,4,4]⟩,⟨[fr11,fr433,fr643,fr644,fr645,fr646,fr647,fr68,fr648,fr85,fr554,fr649,fr558,fr556,fr650,fr651,fr479],[46,30,60,30,30,1,4,136,60,8,8,10,120,1,44,30,10]⟩,⟨[fr33,fr94,fr95,fr711,fr203,fr376,fr712,fr713,fr714,fr715,fr277,fr75,fr450,fr507,fr716,fr5,fr108,fr109,fr497],[7,1,1,3,6,1,1,12,1,1,2,4,7,14,26,92,1,2,1]⟩,⟨[fr33,fr54,fr718,fr719,fr102,fr720,fr149,fr721,fr722,fr723,fr376,fr247,fr262,fr507,fr263,fr70,fr724,fr27,fr725],[24,2,11,1,22,4,4,44,2,2,16,8,24,48,88,312,4,4,4]⟩,⟨[fr33,fr94,fr730,fr30,fr731,fr376,fr732,fr36,fr600,fr733,fr734,fr735,fr185,fr736,fr737,fr738,fr186,fr109,fr739,fr725],[24,6,22,2,18,38,10,4,100,2,2,22,40,24,7,25,10,16,48,10]⟩,⟨[fr33,fr234,fr379,fr362,fr30,fr768,fr75,fr294,fr769,fr770,fr771,fr195,fr247,fr248,fr603,fr772,fr773,fr203,fr252,fr143],[3,6,1,2,2,4,4,28,2,2,1,16,24,3,1,7,4,4,6,4]⟩,⟨[fr33,fr234,fr346,fr14,fr460,fr347,fr634,fr89,fr75,fr793,fr30,fr794,fr795,fr638,fr505,fr168,fr507,fr358,fr796,fr497],[5,18,16,4,6,5,1,4,4,6,12,4,4,1,11,24,10,4,6,6]⟩,⟨[fr33,fr234,fr346,fr14,fr460,fr347,fr348,fr834,fr106,fr835,fr836,fr30,fr837,fr838,fr839,fr840,fr507,fr358,fr841,fr489],[12,118,12,80,43,12,19,9,3,11,43,86,3,3,9,172,24,14,43,24]⟩,⟨[fr33,fr234,fr346,fr334,fr347,fr348,fr844,fr845,fr156,fr846,fr30,fr363,fr128,fr847,fr149,fr247,fr248,fr507,fr848,fr849],[8,2,7,6,7,6,10,6,20,6,12,40,6,6,24,71,1,16,12,6]⟩,⟨[fr33,fr234,fr346,fr14,fr460,fr347,fr348,fr834,fr106,fr835,fr836,fr30,fr837,fr838,fr839,fr840,fr507,fr358,fr841,fr489],[12,118,12,80,43,12,19,9,3,11,43,86,3,3,9,172,24,14,43,24]⟩,⟨[fr33,fr884,fr859,fr30,fr195,fr885,fr36,fr886,fr887,fr85,fr888,fr185,fr596,fr55,fr454,fr889,fr584],[2,2,1,2,2,2,4,1,2,1,2,8,1,2,6,2,2]⟩,⟨[fr43,fr1085,fr44,fr1086,fr1087,fr1088,fr240,fr991,fr1089,fr1090,fr1091,fr75,fr173,fr450,fr1092,fr1093,fr1094,fr1095],[3,8,3,8,4,8,24,44,12,16,4,32,43,3,24,1,11,8]⟩,⟨[fr20,fr1,fr312,fr3,fr36,fr1112,fr1113,fr106,fr1114,fr128,fr1115,fr1116,fr1117,fr1118,fr18,fr799,fr1119,fr1120,fr5,fr489],[4,36,4,4,4,12,1,12,16,4,4,1,4,2,20,48,4,12,12,12]⟩,⟨[fr43,fr987,fr44,fr36,fr95,fr1188,fr89,fr1123,fr136,fr1147,fr1189,fr1190,fr1191,fr173,fr248,fr439,fr1192,fr1193,fr369],[1,36,1,4,4,12,24,32,4,4,4,12,4,29,1,48,8,12,12]⟩,⟨[fr80,fr290,fr64,fr1234,fr5,fr1244,fr8,fr1245,fr1246,fr1247,fr85,fr68,fr1248,fr75,fr614,fr1241,fr1242,fr92],[4,4,7,4,14,4,8,5,4,4,14,4,10,16,36,9,7,4]⟩,⟨[fr11,fr226,fr1262,fr112,fr1299,fr1300,fr75,fr116,fr1301,fr1302,fr68,fr1303,fr1304,fr1305,fr247,fr385,fr1306,fr120,fr1307,fr128],[68,8,32,8,16,32,32,60,8,20,40,8,40,8,136,128,19,7,32,32]⟩,⟨[fr1072,fr1073,fr1448,fr1449,fr1450,fr1451,fr30,fr1077,fr1452,fr1453,fr1454,fr68,fr657,fr1455,fr1456,fr75,fr329,fr1083,fr1457],[16,60,48,16,1,32,80,160,34,4,3,8,8,8,8,128,160,32,32]⟩,⟨[fr1072,fr1073,fr1458,fr1449,fr1459,fr75,fr1460,fr1461,fr1453,fr68,fr1462,fr657,fr1463,fr329,fr558,fr1464,fr1465,fr1466,fr355],[16,44,8,16,16,16,52,8,4,8,8,8,8,56,64,1,13,16,32]⟩,⟨[fr1072,fr1073,fr1448,fr1449,fr1450,fr1451,fr30,fr1077,fr1452,fr1453,fr1454,fr68,fr657,fr1455,fr1456,fr75,fr329,fr1083,fr1457],[16,60,48,16,1,32,80,160,34,4,3,8,8,8,8,128,160,32,32]⟩,⟨[fr43,fr1085,fr44,fr1086,fr1482,fr149,fr1134,fr1483,fr1484,fr1269,fr89,fr173,fr596,fr1485,fr1486,fr1487,fr70],[3,4,3,4,4,4,16,2,2,4,16,19,3,12,4,4,8]⟩,⟨[fr0,fr963,fr1396,fr1500,fr1501,fr1502,fr1503,fr149,fr1504,fr21,fr1505,fr1506,fr68,fr1507,fr1508,fr185,fr1509,fr1510,fr53],[80,2,62,2,1,2,2,2,4,12,2,5,10,22,10,8,2,2,8]⟩]
private theorem frk19:FQ.allOk 19 frc19=true:=by decide +kernel
private noncomputable def frc20:List FQ.C:=[⟨[fr20,fr63,fr54,fr64,fr65,fr66,fr67,fr68,fr69,fr70,fr71,fr72,fr73,fr74,fr75,fr76,fr77,fr78,fr21,fr79],[8,4,14,6,12,6,4,14,4,2,7,3,8,2,16,4,8,4,8,5]⟩,⟨[fr20,fr1,fr94,fr95,fr96,fr97,fr98,fr99,fr100,fr68,fr101,fr102,fr103,fr104,fr73,fr105,fr106,fr107,fr108,fr109,fr110],[8,16,4,46,6,12,6,4,48,46,4,2,23,3,8,2,16,4,4,8,5]⟩,⟨[fr20,fr144,fr158,fr159,fr160,fr161,fr162,fr163,fr164,fr165,fr73,fr166,fr167,fr8,fr168,fr169,fr170,fr171,fr14,fr172,fr130],[38,7,133,57,18,18,57,24,18,18,18,19,6,8,228,7,8,57,114,14,27]⟩,⟨[fr20,fr144,fr158,fr334,fr335,fr336,fr219,fr337,fr30,fr163,fr338,fr339,fr340,fr73,fr341,fr342,fr343,fr169,fr344,fr345],[60,6,167,122,45,85,5,122,244,244,183,85,12,85,30,61,488,6,16,122]⟩,⟨[fr33,fr34,fr58,fr441,fr442,fr443,fr444,fr445,fr446,fr27,fr447,fr448,fr449,fr73,fr39,fr240,fr247,fr450,fr428,fr451,fr70],[2,1,8,2,1,2,3,3,4,6,2,12,4,4,8,8,25,1,4,2,4]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr444,fr445,fr446,fr27,fr447,fr95,fr448,fr449,fr73,fr39,fr240,fr247,fr450,fr428,fr451],[2,1,12,2,1,2,3,3,4,6,2,4,12,4,4,8,8,25,1,4,2]⟩,⟨[fr20,fr144,fr158,fr159,fr490,fr491,fr75,fr492,fr493,fr494,fr495,fr166,fr496,fr168,fr169,fr171,fr14,fr172,fr497],[6,3,31,13,8,4,4,13,2,4,8,3,4,52,3,13,18,6,13]⟩,⟨[fr20,fr144,fr560,fr561,fr562,fr563,fr564,fr565,fr128,fr566,fr203,fr567,fr535,fr329,fr240,fr55,fr538,fr568,fr569,fr570,fr571],[8,45,45,12,45,36,24,24,72,12,96,24,4,24,48,14,90,60,31,12,12]⟩,⟨[fr20,fr144,fr560,fr561,fr562,fr563,fr564,fr565,fr128,fr566,fr203,fr567,fr535,fr329,fr240,fr55,fr538,fr568,fr574,fr570,fr571],[8,14,14,12,14,5,24,24,10,12,220,24,4,24,48,76,28,60,31,12,12]⟩,⟨[fr20,fr144,fr3,fr575,fr5,fr195,fr576,fr240,fr577,fr578,fr579,fr8,fr376,fr580,fr538,fr581,fr582,fr14,fr583,fr27,fr584],[2,40,3,18,36,3,6,6,3,3,1,67,24,40,80,163,18,585,6,6,6]⟩,⟨[fr33,fr34,fr58,fr441,fr442,fr443,fr444,fr513,fr585,fr586,fr27,fr587,fr588,fr516,fr247,fr507,fr589,fr41,fr590,fr70],[6,6,1,2,6,2,5,1,1,1,10,2,1,8,6,12,5,4,2,3]⟩,⟨[fr33,fr34,fr452,fr442,fr439,fr195,fr652,fr653,fr654,fr655,fr656,fr657,fr505,fr658,fr16,fr89,fr507,fr659,fr660,fr58,fr584],[21,21,4,21,124,24,4,12,24,24,21,24,48,83,27,16,42,12,4,8,4]⟩,⟨[fr20,fr144,fr3,fr575,fr5,fr195,fr576,fr240,fr577,fr578,fr683,fr8,fr376,fr580,fr538,fr581,fr582,fr14,fr583,fr27,fr584],[2,13,1,6,12,1,2,2,1,1,1,21,8,13,26,53,6,191,2,2,2]⟩,⟨[fr33,fr34,fr747,fr561,fr748,fr749,fr750,fr527,fr751,fr752,fr73,fr753,fr754,fr106,fr247,fr55,fr755,fr756,fr757,fr509],[1,1,4,4,1,4,3,8,4,4,48,8,1,16,1,10,12,12,4,4]⟩,⟨[fr20,fr144,fr560,fr758,fr759,fr760,fr527,fr761,fr762,fr763,fr73,fr764,fr152,fr231,fr106,fr55,fr607,fr765,fr766,fr767,fr509],[8,2,2,12,12,2,24,12,12,1,144,24,4,24,48,2,7,36,36,12,12]⟩,⟨[fr33,fr34,fr779,fr442,fr30,fr780,fr128,fr89,fr789,fr95,fr784,fr790,fr791,fr18,fr106,fr792,fr507,fr508,fr455,fr509],[28,48,4,23,4,12,24,4,4,8,48,4,4,73,16,5,56,12,4,4]⟩,⟨[fr33,fr34,fr779,fr442,fr439,fr195,fr652,fr95,fr653,fr654,fr655,fr656,fr657,fr505,fr658,fr16,fr89,fr507,fr659,fr660,fr584],[21,21,4,21,124,24,4,8,12,24,24,21,24,40,83,27,16,42,12,4,4]⟩,⟨[fr43,fr987,fr360,fr988,fr661,fr989,fr219,fr990,fr362,fr991,fr992,fr165,fr993,fr73,fr994,fr168,fr248,fr995,fr996,fr997,fr497],[12,274,89,7,7,7,7,89,178,76,12,7,48,7,7,356,12,12,22,89,89]⟩,⟨[fr0,fr916,fr1104,fr917,fr146,fr362,fr30,fr1105,fr75,fr294,fr179,fr1106,fr1107,fr1108,fr1109,fr1110,fr749,fr169,fr1111,fr773,fr143],[116,1,36,1,87,4,4,12,24,32,33,4,4,12,4,29,48,1,8,12,12]⟩,⟨[fr43,fr987,fr561,fr1121,fr195,fr1122,fr1123,fr1124,fr1125,fr1126,fr1127,fr1128,fr1129,fr851,fr385,fr248,fr1130,fr1131,fr70,fr143],[28,452,136,61,156,136,244,28,17,34,112,34,34,516,544,28,68,136,272,136]⟩,⟨[fr43,fr987,fr379,fr362,fr30,fr1138,fr75,fr1139,fr769,fr1140,fr16,fr1141,fr1142,fr173,fr248,fr749,fr1143,fr1144,fr1145,fr203,fr143],[3,48,4,8,8,16,16,76,8,8,9,4,12,72,3,64,1,19,16,16,16]⟩,⟨[fr43,fr44,fr998,fr36,fr95,fr1146,fr75,fr1139,fr1147,fr1148,fr1149,fr1142,fr30,fr173,fr736,fr932,fr737,fr1150,fr1151,fr39,fr143],[15,3,4,8,8,16,16,76,8,8,4,12,64,75,15,48,1,19,16,16,16]⟩,⟨[fr43,fr44,fr54,fr3,fr1171,fr89,fr1123,fr1172,fr1173,fr1174,fr1175,fr1176,fr840,fr362,fr173,fr262,fr1005,fr1177,fr1178,fr5,fr369],[5,3,2,2,6,6,16,2,2,2,2,2,6,24,19,5,16,4,6,6,6]⟩,⟨[fr20,fr916,fr917,fr3,fr36,fr1179,fr75,fr294,fr1180,fr1181,fr1182,fr1183,fr30,fr247,fr1045,fr1184,fr1158,fr1185,fr1159,fr143],[16,9,9,8,8,12,24,32,8,12,8,12,48,41,9,36,8,8,12,12]⟩,⟨[fr20,fr63,fr81,fr82,fr1208,fr1209,fr959,fr1214,fr14,fr1215,fr68,fr73,fr1216,fr88,fr89,fr1217,fr90,fr91,fr1213,fr21,fr584],[40,20,24,48,24,20,20,4,36,12,8,12,8,8,80,76,19,41,20,40,4]⟩,⟨[fr20,fr1,fr1023,fr1270,fr1271,fr95,fr1272,fr106,fr1273,fr1274,fr1275,fr1276,fr1277,fr73,fr1278,fr1279,fr558,fr1280,fr1281,fr1282,fr27],[64,76,24,10,12,8,24,24,12,32,12,6,12,24,12,12,96,7,3,24,24]⟩,⟨[fr11,fr1308,fr1309,fr1310,fr1311,fr1312,fr1313,fr240,fr448,fr1314,fr1315,fr73,fr1316,fr1317,fr1318,fr75,fr247,fr505,fr1319,fr1320,fr136],[34,19,4,16,4,8,16,16,144,23,10,20,4,20,4,64,144,38,32,16,16]⟩,⟨[fr33,fr253,fr1438,fr1439,fr1440,fr1441,fr514,fr1289,fr1442,fr705,fr1443,fr1444,fr355,fr240,fr247,fr787,fr1445,fr1446,fr1447,fr58],[3,4,4,3,4,2,1,4,4,24,2,3,1,16,24,3,10,4,4,12]⟩]
private theorem frk20:FQ.allOk 20 frc20=true:=by decide +kernel
private noncomputable def frc21:List FQ.C:=[⟨[fr33,fr234,fr235,fr236,fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr244,fr245,fr246,fr75,fr247,fr248,fr249,fr250,fr251,fr136,fr252],[6,12,2,2,6,2,8,8,56,3,2,2,2,3,32,48,6,2,14,8,8,12]⟩,⟨[fr33,fr234,fr346,fr334,fr347,fr348,fr349,fr350,fr351,fr30,fr352,fr353,fr68,fr354,fr355,fr356,fr357,fr358,fr359,fr168,fr171,fr252],[20,42,20,97,20,17,3,23,97,194,120,23,23,3,52,40,3,2,40,388,97,92]⟩,⟨[fr33,fr234,fr346,fr402,fr5,fr403,fr404,fr405,fr406,fr407,fr408,fr409,fr410,fr411,fr412,fr156,fr247,fr413,fr414,fr415,fr39,fr252],[1,21,1,4,16,15,1,15,2,4,10,8,4,15,1,5,41,60,4,15,30,10]⟩,⟨[fr33,fr34,fr416,fr14,fr417,fr418,fr348,fr419,fr420,fr421,fr422,fr423,fr424,fr294,fr425,fr426,fr427,fr247,fr428,fr429,fr430,fr102],[1,1,5,20,2,1,2,16,5,1,10,5,2,4,7,1,8,9,12,4,2,4]⟩,⟨[fr33,fr234,fr346,fr402,fr5,fr403,fr404,fr405,fr431,fr407,fr408,fr409,fr410,fr411,fr412,fr156,fr427,fr247,fr432,fr414,fr415,fr39],[1,18,1,4,16,14,1,14,1,4,10,8,4,14,1,6,56,41,10,4,14,28]⟩,⟨[fr33,fr234,fr346,fr402,fr5,fr459,fr404,fr405,fr406,fr407,fr408,fr409,fr410,fr411,fr219,fr412,fr156,fr247,fr413,fr414,fr415,fr252],[1,21,1,4,46,15,1,15,2,4,10,8,4,15,30,1,5,41,60,4,15,10]⟩,⟨[fr33,fr34,fr416,fr14,fr460,fr418,fr348,fr419,fr420,fr421,fr422,fr423,fr424,fr30,fr294,fr425,fr426,fr427,fr247,fr428,fr429,fr430],[1,1,5,24,2,1,2,16,5,1,10,5,2,4,4,7,1,8,9,12,4,2]⟩,⟨[fr33,fr234,fr346,fr402,fr5,fr459,fr404,fr405,fr431,fr407,fr408,fr409,fr410,fr411,fr219,fr412,fr156,fr427,fr247,fr432,fr414,fr415],[1,18,1,4,44,14,1,14,1,4,10,8,4,14,28,1,6,56,41,10,4,14]⟩,⟨[fr33,fr34,fr452,fr442,fr439,fr490,fr376,fr498,fr499,fr500,fr501,fr502,fr503,fr504,fr505,fr506,fr16,fr106,fr507,fr508,fr455,fr509],[13,13,4,13,92,8,24,4,12,24,8,16,13,24,40,59,3,16,26,4,4,4]⟩,⟨[fr20,fr144,fr452,fr526,fr527,fr528,fr529,fr530,fr531,fr532,fr533,fr39,fr534,fr535,fr536,fr516,fr537,fr538,fr539,fr540,fr541],[32,2,12,36,24,18,24,72,36,12,7,64,24,16,96,48,2,65,52,12,12]⟩,⟨[fr33,fr34,fr452,fr442,fr439,fr490,fr376,fr498,fr499,fr500,fr501,fr502,fr503,fr504,fr505,fr506,fr16,fr106,fr507,fr508,fr455,fr509],[13,13,4,13,92,8,24,4,12,24,8,16,13,24,40,59,3,16,26,4,4,4]⟩,⟨[fr20,fr144,fr560,fr561,fr562,fr563,fr564,fr665,fr666,fr667,fr668,fr669,fr670,fr671,fr329,fr240,fr55,fr538,fr672,fr673,fr541],[20,1,1,4,1,12,8,8,24,16,4,8,1,9,24,16,1,26,12,4,4]⟩,⟨[fr20,fr963,fr964,fr965,fr348,fr966,fr967,fr968,fr969,fr970,fr307,fr971,fr972,fr973,fr244,fr974,fr975,fr976,fr977,fr978,fr979,fr53],[64,40,204,68,28,40,1,28,68,32,4,22,28,3,28,28,20,272,8,8,68,176]⟩,⟨[fr0,fr916,fr480,fr36,fr95,fr1152,fr75,fr294,fr1147,fr1153,fr1154,fr8,fr1155,fr1156,fr1157,fr30,fr247,fr1045,fr1158,fr1159,fr39,fr143],[248,19,192,4,4,24,24,32,4,4,4,53,68,72,72,96,32,19,8,24,24,24]⟩,⟨[fr20,fr916,fr1104,fr95,fr362,fr1160,fr75,fr294,fr1161,fr1162,fr1163,fr8,fr1164,fr1156,fr1165,fr247,fr169,fr749,fr1111,fr1166,fr203,fr143],[8,3,64,4,4,24,24,32,4,4,4,5,4,8,8,32,3,96,8,24,24,24]⟩,⟨[fr20,fr916,fr917,fr3,fr36,fr1179,fr75,fr294,fr1180,fr1181,fr1182,fr1156,fr1186,fr1183,fr30,fr247,fr1045,fr1184,fr1158,fr1187,fr1159,fr143],[8,7,6,5,5,9,18,24,5,9,5,3,3,6,36,30,7,24,6,1,9,9]⟩,⟨[fr80,fr290,fr64,fr1234,fr906,fr1235,fr1236,fr8,fr493,fr1237,fr102,fr1238,fr73,fr244,fr1239,fr1240,fr149,fr727,fr1241,fr1242,fr1243],[34,6,42,6,84,42,34,68,4,6,84,41,14,41,8,14,136,124,31,77,34]⟩,⟨[fr33,fr94,fr1425,fr1426,fr1427,fr1428,fr1429,fr116,fr1430,fr1431,fr73,fr1432,fr1433,fr1434,fr1435,fr75,fr247,fr450,fr428,fr1436,fr108,fr109],[12,20,16,1,32,16,20,184,16,4,8,10,8,10,10,80,184,12,27,20,20,40]⟩]
private theorem frk21:FQ.allOk 21 frc21=true:=by decide +kernel
private noncomputable def frc22:List FQ.C:=[⟨[fr33,fr234,fr346,fr159,fr347,fr348,fr89,fr624,fr625,fr626,fr627,fr628,fr629,fr156,fr630,fr631,fr427,fr247,fr432,fr632,fr633,fr14,fr489],[4,5,4,8,4,5,3,3,4,6,3,8,3,16,3,1,32,20,8,8,8,16,1]⟩,⟨[fr33,fr234,fr346,fr14,fr417,fr347,fr348,fr89,fr624,fr625,fr774,fr775,fr776,fr777,fr705,fr629,fr778,fr427,fr247,fr248,fr432,fr430,fr102],[2,20,1,4,14,1,14,2,4,8,2,8,4,14,16,2,2,56,49,1,10,14,28]⟩,⟨[fr33,fr34,fr779,fr442,fr30,fr780,fr781,fr397,fr106,fr782,fr783,fr95,fr784,fr785,fr786,fr18,fr240,fr787,fr507,fr788,fr540,fr541],[64,144,16,59,64,48,24,96,64,48,16,32,192,64,64,277,64,5,200,36,16,16]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr219,fr801,fr802,fr774,fr803,fr804,fr805,fr95,fr363,fr806,fr807,fr427,fr247,fr507,fr41,fr808],[1,1,8,2,1,2,2,4,2,2,8,4,2,4,16,2,2,8,24,8,1,2]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr219,fr801,fr802,fr891,fr892,fr805,fr95,fr806,fr27,fr807,fr893,fr427,fr247,fr894,fr895,fr808,fr883],[21,21,44,27,21,5,17,12,11,24,12,27,54,17,104,17,4,108,65,42,42,27,14]⟩,⟨[fr43,fr44,fr378,fr1048,fr1049,fr1050,fr1051,fr516,fr1052,fr1053,fr1054,fr244,fr1055,fr1056,fr1057,fr558,fr106,fr173,fr736,fr1058,fr1046,fr1047,fr179],[3,1,2,4,2,2,6,6,16,6,2,2,2,2,2,6,24,17,3,16,4,6,6]⟩,⟨[fr33,fr253,fr1412,fr1413,fr1414,fr1252,fr1415,fr1416,fr427,fr363,fr1417,fr1418,fr1040,fr1419,fr1420,fr1421,fr247,fr709,fr840,fr1422,fr1423,fr58,fr1424],[41,20,23,20,26,52,16,72,72,496,62,4,8,23,8,26,496,41,288,72,72,92,82]⟩,⟨[fr33,fr253,fr1412,fr1413,fr1414,fr1437,fr1252,fr1415,fr1416,fr427,fr363,fr1418,fr1040,fr1419,fr1420,fr329,fr149,fr247,fr709,fr428,fr1422,fr1423,fr58],[2,2,4,2,5,2,10,4,2,2,28,1,2,4,2,12,8,28,2,10,2,2,4]⟩]
private theorem frk22:FQ.allOk 22 frc22=true:=by decide +kernel
private noncomputable def frc23:List FQ.C:=[⟨[fr33,fr34,fr58,fr441,fr442,fr443,fr698,fr376,fr699,fr700,fr701,fr702,fr703,fr704,fr705,fr706,fr707,fr708,fr522,fr247,fr709,fr507,fr710,fr70],[4,2,28,8,2,8,20,4,18,6,9,36,18,8,72,10,4,4,32,98,2,35,8,16]⟩,⟨[fr33,fr34,fr58,fr441,fr442,fr443,fr698,fr376,fr699,fr700,fr701,fr702,fr703,fr704,fr705,fr707,fr708,fr717,fr522,fr247,fr709,fr507,fr710,fr70],[4,2,28,8,2,8,20,4,18,6,9,36,18,8,72,4,4,10,32,98,2,35,8,16]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr698,fr376,fr699,fr700,fr701,fr702,fr703,fr704,fr95,fr705,fr706,fr707,fr708,fr522,fr247,fr709,fr507,fr710],[4,2,44,8,2,8,20,4,18,6,9,36,18,8,16,72,10,4,4,32,98,2,35,8]⟩,⟨[fr33,fr34,fr58,fr464,fr442,fr443,fr219,fr801,fr802,fr774,fr803,fr804,fr805,fr95,fr363,fr806,fr807,fr39,fr842,fr427,fr247,fr507,fr843,fr808],[2,2,40,10,2,10,6,18,12,9,36,18,10,20,72,6,6,8,2,40,122,31,4,10]⟩,⟨[fr33,fr109,fr458,fr859,fr512,fr195,fr860,fr861,fr862,fr149,fr863,fr864,fr36,fr865,fr866,fr867,fr868,fr799,fr516,fr869,fr507,fr870,fr871],[2,12,2,1,12,2,6,3,12,2,6,2,4,24,2,2,6,23,8,1,13,2,2]⟩,⟨[fr0,fr916,fr145,fr146,fr1032,fr1033,fr1034,fr516,fr1035,fr1036,fr1037,fr1038,fr1039,fr1040,fr8,fr1041,fr1042,fr1043,fr1044,fr106,fr247,fr1045,fr1046,fr1047],[64,5,2,48,4,2,6,12,16,2,2,2,6,2,13,16,18,2,18,24,16,5,4,6]⟩,⟨[fr20,fr916,fr917,fr145,fr1059,fr1060,fr1061,fr1062,fr427,fr1063,fr1064,fr1065,fr1040,fr1042,fr1066,fr1067,fr680,fr149,fr247,fr1068,fr1069,fr1070,fr1071,fr85],[24,15,11,10,14,4,10,24,24,32,15,10,10,4,7,4,12,96,43,15,68,8,24,24]⟩,⟨[fr43,fr1085,fr44,fr1467,fr1468,fr1469,fr1470,fr1471,fr1472,fr1473,fr1139,fr1474,fr1475,fr1476,fr1477,fr1478,fr1479,fr516,fr173,fr869,fr428,fr1480,fr1481,fr70],[109,16,109,168,88,16,118,236,110,168,1448,118,82,164,88,164,76,672,1557,109,436,168,168,352]⟩]
private theorem frk23:FQ.allOk 23 frc23=true:=by decide +kernel
private noncomputable def frc24:List FQ.C:=[⟨[fr33,fr34,fr58,fr441,fr442,fr512,fr195,fr444,fr513,fr514,fr515,fr516,fr517,fr518,fr519,fr520,fr521,fr522,fr247,fr507,fr523,fr524,fr70,fr525],[2,2,10,2,2,12,2,6,2,3,12,2,6,2,6,2,2,8,2,13,6,2,2,2]⟩]
private theorem frk24:FQ.allOk 24 frc24=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67QaFlat {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (vb65:0≤ i)
 (I:0≤ -i+e)
 (g9:0≤ 1-e)
 (f:0≤ H)
 (c5:0≤ 1-i-H)
 (d5:0≤ -H+e)
 (d6:0≤ a)
 (h2:0≤ a-z)
 (c6:0≤ z)
 (h0:0≤ m)
 (f0:0≤ 2*o+4*g-m)
 (r:0≤ k+2*i-m)
 (d3:0≤ -2*d+o)
 (a0:0≤ 1+2*d-o)
 (h:0≤ -a-2*d+3*o+i)
 (M:0≤ g)
 (q:0≤ yy)
 (F:0≤ k+3*i+T)
 (S:0≤ 1+4*R-e+π₀)
 (C:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (J:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (a9:0≤ -2*l+4*i+3*m)
 (c0:0≤ 2*a+2*i+4*R+m)
 (a4:0≤ k-2*a-4*R+4*H-2*xr)
 (b9:0≤ l+2*a-o+4*R-2*g+2*yr)
 (j:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b0:0≤ a-o+2*R-T-2*g+uu)
 (g7:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ a-o-yy+R-g+zz)
 (f1:0≤ -a+o+yy-R+g-zz)
 (b1:0≤ xr-yr∨0≤ xr)
 (a6:0≤ -uu+zz∨0≤ -yr+zz)
 (e1:0≤ l+o+2*T+2*g∨0≤ -2*yy-2*R+2*T+2*g)
 (x:0≤ 1+w)
 (a1:0≤ 1+w+yr∨0≤ 1+w+yr-zz)
 (c2:0≤ 1-rA)
 (h4:0≤ rB)
 (b4:0≤ 1-rB)
 (W:0≤ w+rB)
 (g8:0≤ rC)
 (a2:0≤ 1-rC)
 (P:0≤ -yy+g-rA∨0≤ -2+yy-g+rA)
 (A:0≤ -1-d∨0≤ d)
 (f5:0≤ -2-yy+g-rA∨0≤ yy-g+rA)
 (e5:0≤ -4-k-2*z+2*rC∨0≤ k+2*z-2*rC)
 (rowX63:0≤ -d∨0≤ -1+d)
 (e9:0≤ -uu-rB-rC∨0≤ -2+uu+rB+rC)
 (a8:0≤ -4-k-2*o-2*T+2*rB∨0≤ k+2*o+2*T-2*rB)
 (old62:0≤ 4*k-3*l-a+13*i-2*R+4*H+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug14:0≤ 1+o)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug30:0≤ -b∨0≤ i-1)
 (plusaug32:0≤ 1+4*T+π₀)
 (plusaug77:0≤ -(m)+(0)∨0≤ (m)-(1))
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut1:0≤ (-4)-(3*R+T)∨0≤ (3*R+T)-(0))
 (pluscut3:0≤ (0)-(R+4*H-1*T)∨0≤ (R+4*H-1*T)-(4))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusqrr:0≤ g+a+R+d-o∨0≤ 4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusv1:0≤ v-g+yy+rA):
 0≤3*k+1*o+9*i-4*b+2*yy+3*T+1*v+1*w:=by
 by_contra! bad62
 rcases e5 with e5|e5
 ·rcases pluscut1 with pluscut1|pluscut1
  ·rcases A with A|A
   ·exact FQ.f10 frk9 0 ⟨A,F,a0,a2,c0,c6,e5,h,plusaug26,pluscut1,r,trivial⟩
   ·rcases plusparA with plusparA|plusparA|plusparA
    ·exact FQ.f8 frk8 0 ⟨F,a2,c0,c6,e5,plusaug26,pluscut1,plusparA,r,trivial⟩
    ·rcases b1 with b1|b1
     ·exact FQ.f14 frk13 0 ⟨A,M,a2,a4,a9,b1,b9,c5,c6,e5,h,plusaug26,plusparA,r,trivial⟩
     ·rcases C with C|C
      ·exact FQ.f11 frk10 0 ⟨C,I,S,a2,a4,b1,c5,c6,e5,plusaug26,plusparA,r,trivial⟩
      ·exact FQ.f11 frk10 1 ⟨C,I,S,a2,a4,b1,c5,c6,e5,plusaug26,plusparA,r,trivial⟩
    ·exact FQ.f5 frk5 0 ⟨a2,e5,h0,plusaug26,plusparA,r,trivial⟩
  ·rcases b1 with b1|b1
   ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
    ·exact FQ.f6 frk6 0 ⟨I,a2,c6,e5,h0,plusaug2,r,trivial⟩
    ·rcases A with A|A
     ·exact FQ.f4 frk4 0 ⟨A,d6,h,plusaug2,plusaug26,trivial⟩
     ·rcases pluscut3 with pluscut3|pluscut3
      ·rcases P with P|P
       ·exact FQ.f20 frk20 0 ⟨A,P,a2,a4,b1,b9,bad62,c6,d3,d6,e5,f0,h0,old62,plusaug29,pluscut1,pluscut3,plusv1,q,r,trivial⟩
       ·exact FQ.f19 frk19 0 ⟨P,a2,a4,b1,b9,bad62,c2,c6,d6,e5,f0,h0,old62,plusaug29,pluscut1,pluscut3,plusv1,r,trivial⟩
      ·rcases P with P|P
       ·exact FQ.f20 frk20 1 ⟨A,F,P,a2,a4,b1,b9,bad62,c5,c6,d3,d6,e5,f0,h0,old62,plusaug29,pluscut3,plusv1,q,r,trivial⟩
       ·exact FQ.f19 frk19 1 ⟨F,P,a2,a4,b1,b9,bad62,c2,c5,c6,d6,e5,f0,h0,old62,plusaug29,pluscut3,plusv1,r,trivial⟩
    ·exact FQ.f13 frk12 0 ⟨a2,a4,a9,b1,b9,c5,c6,e5,plusaug14,plusaug2,plusaug26,r,trivial⟩
   ·exact FQ.f18 frk17 0 ⟨a0,a2,a4,b1,bad62,c2,c5,c6,d6,e5,f0,h,h0,plusaug29,pluscut1,plusv1,q,r,x,trivial⟩
 ·rcases pluscut1 with pluscut1|pluscut1
  ·rcases C with C|C
   ·rcases e9 with e9|e9
    ·rcases A with A|A
     ·exact FQ.f18 frk17 1 ⟨A,C,W,a0,b0,bad62,c2,e9,f0,g8,h,h4,plusaug26,plusaug29,plusaug32,pluscut1,plusv1,q,r,trivial⟩
     ·rcases a8 with a8|a8
      ·rcases P with P|P
       ·rcases e1 with e1|e1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·exact FQ.f20 frk20 2 ⟨A,C,F,P,W,b0,bad62,c5,e1,e9,g8,h,old62,plusaug26,plusaug30,plusaug32,pluscut1,plusv1,q,r,x,trivial⟩
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f2 frk2 0 ⟨I,plusaug2,plusaug30,trivial⟩
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·exact FQ.f1 frk0 0 ⟨plusaug29,plusone62,trivial⟩
            ·exact FQ.f18 frk17 2 ⟨A,F,P,W,b0,bad62,e1,e9,f,g8,h,old62,plusaug2,plusaug26,pluscut1,pluscut3,plusone62,plusv1,q,trivial⟩
            ·rcases b1 with b1|b1
             ·exact FQ.f16 frk15 0 ⟨M,a4,a8,a9,b0,b1,b9,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,r,trivial⟩
             ·exact FQ.f13 frk12 1 ⟨F,M,a4,a8,b0,b1,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,trivial⟩
            ·exact FQ.f11 frk10 2 ⟨b0,c0,e9,f,f0,g8,h4,plusaug26,pluscut1,pluscut3,plusone62,trivial⟩
            ·exact FQ.f12 frk11 0 ⟨M,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,trivial⟩
            ·exact FQ.f3 frk3 0 ⟨h0,plusaug26,plusone62,r,trivial⟩
            ·exact FQ.f3 frk3 1 ⟨f,pluscut1,pluscut3,plusone62,trivial⟩
           ·exact FQ.f12 frk11 1 ⟨F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3,trivial⟩
          ·rcases a1 with a1|a1
           ·exact FQ.f21 frk21 0 ⟨C,F,W,a0,a1,b0,bad62,c2,c5,e1,e9,g8,h,j,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r,trivial⟩
           ·exact FQ.f19 frk19 2 ⟨C,D,F,a0,a1,bad62,c2,c5,e1,h,j,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r,trivial⟩
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk0 1 ⟨plusaug29,plusone62,trivial⟩
         ·exact FQ.f16 frk15 1 ⟨A,F,M,P,W,b0,bad62,e1,e9,g8,h,plusaug26,pluscut1,plusone62,plusv1,q,x,trivial⟩
         ·rcases f5 with f5|f5
          ·rcases plusaug30 with plusaug30|plusaug30
           ·exact FQ.f12 frk11 2 ⟨A,F,bad62,f5,h,plusaug26,plusaug30,plusone62,plusv1,q,x,trivial⟩
           ·rcases pluscut3 with pluscut3|pluscut3
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·exact FQ.f2 frk2 1 ⟨I,plusaug2,plusaug30,trivial⟩
             ·rcases b1 with b1|b1
              ·exact FQ.f17 frk16 0 ⟨M,a4,a8,a9,b0,b1,b9,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,r,trivial⟩
              ·exact FQ.f14 frk13 1 ⟨F,M,a4,a8,b0,b1,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,trivial⟩
             ·exact FQ.f12 frk11 3 ⟨F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3,trivial⟩
            ·exact FQ.f17 frk16 1 ⟨F,W,a0,b0,bad62,c2,c5,e1,e9,g8,h,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
          ·rcases plusaug30 with plusaug30|plusaug30
           ·exact FQ.f16 frk15 2 ⟨A,F,M,P,W,b0,bad62,e1,e9,g8,h,plusaug26,plusaug30,pluscut1,plusv1,q,x,trivial⟩
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·exact FQ.f2 frk2 2 ⟨I,plusaug2,plusaug30,trivial⟩
            ·rcases b1 with b1|b1
             ·exact FQ.f17 frk16 2 ⟨M,a4,a8,a9,b0,b1,b9,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,r,trivial⟩
             ·exact FQ.f14 frk13 2 ⟨F,M,a4,a8,b0,b1,c5,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,trivial⟩
            ·rcases pluscut3 with pluscut3|pluscut3
             ·exact FQ.f12 frk11 4 ⟨F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3,trivial⟩
             ·exact FQ.f7 frk7 0 ⟨c2,c5,e1,f5,plusaug30,pluscut3,trivial⟩
         ·exact FQ.f12 frk11 5 ⟨A,b0,c0,d3,e1,e9,f0,g8,h4,plusaug26,pluscut1,plusone62,q,trivial⟩
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f13 frk12 2 ⟨A,F,I,a8,b0,b4,e1,e9,g8,h,plusaug2,q,trivial⟩
           ·exact FQ.f12 frk11 6 ⟨a8,b0,e1,e9,g8,h,plusaug2,plusaug26,plusone62,q,trivial⟩
           ·exact FQ.f12 frk11 7 ⟨a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,trivial⟩
          ·exact FQ.f17 frk16 3 ⟨F,W,a0,a8,b0,bad62,c2,c5,e1,e9,g8,h,plusaug29,pluscut1,pluscut3,plusv1,q,trivial⟩
         ·exact FQ.f3 frk3 2 ⟨h0,plusaug26,plusone62,r,trivial⟩
         ·exact FQ.f16 frk15 3 ⟨F,W,a0,b0,bad62,c2,e1,e9,g8,h,plusaug26,plusaug29,pluscut1,plusone62,plusv1,q,trivial⟩
       ·rcases e1 with e1|e1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·exact FQ.f20 frk20 3 ⟨A,C,F,P,a8,b0,b4,bad62,c2,c5,e1,e9,f0,g8,h,old62,plusaug30,plusaug32,pluscut1,plusv1,trivial⟩
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f2 frk2 3 ⟨I,plusaug2,plusaug30,trivial⟩
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·exact FQ.f1 frk0 2 ⟨plusaug29,plusone62,trivial⟩
            ·exact FQ.f21 frk21 1 ⟨C,F,I,P,S,W,a8,b0,bad62,c2,e1,e9,g8,h,h0,old62,plusaug2,pluscut1,pluscut3,plusone62,plusv1,r,trivial⟩
            ·rcases b1 with b1|b1
             ·exact FQ.f16 frk15 4 ⟨M,a4,a8,a9,b0,b1,b9,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,r,trivial⟩
             ·exact FQ.f13 frk12 3 ⟨F,M,a4,a8,b0,b1,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,trivial⟩
            ·exact FQ.f11 frk10 3 ⟨b0,c0,e9,f,f0,g8,h4,plusaug26,pluscut1,pluscut3,plusone62,trivial⟩
            ·exact FQ.f12 frk11 8 ⟨M,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut3,plusone62,trivial⟩
            ·exact FQ.f3 frk3 3 ⟨h0,plusaug26,plusone62,r,trivial⟩
            ·exact FQ.f3 frk3 4 ⟨f,pluscut1,pluscut3,plusone62,trivial⟩
           ·exact FQ.f12 frk11 9 ⟨F,a0,a8,b0,e9,f,g8,h,plusaug2,plusaug26,pluscut1,pluscut3,trivial⟩
          ·exact FQ.f16 frk15 5 ⟨C,F,P,bad62,c2,c5,e1,old62,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,r,x,trivial⟩
        ·exact FQ.f14 frk13 3 ⟨M,P,a0,a8,b0,c2,e1,e9,g8,h,h0,plusaug26,r,trivial⟩
      ·rcases plusaug30 with plusaug30|plusaug30
       ·exact FQ.f16 frk15 6 ⟨F,M,W,a0,a8,b0,bad62,c2,e9,g8,h,plusaug30,pluscut1,plusv1,q,vb65,trivial⟩
       ·rcases P with P|P
        ·rcases rowX63 with rowX63|rowX63
         ·exact FQ.f13 frk12 4 ⟨P,W,rowX63,a0,a8,bad62,h0,h4,plusaug29,plusaug30,plusv1,q,r,trivial⟩
         ·rcases b1 with b1|b1
          ·rcases pluscut3 with pluscut3|pluscut3
           ·rcases J with J|J
            ·exact FQ.f17 frk16 4 ⟨F,J,M,P,W,a4,a8,b1,b9,bad62,c5,h4,plusaug29,plusaug30,plusv1,q,trivial⟩
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·exact FQ.f1 frk0 3 ⟨plusaug29,plusboost63,trivial⟩
             ·exact FQ.f21 frk21 2 ⟨C,F,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,h,h4,plusaug30,plusboost63,pluscut3,plusv1,q,r,trivial⟩
             ·exact FQ.f21 frk21 3 ⟨C,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,c5,d3,h,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q,trivial⟩
             ·exact FQ.f21 frk21 4 ⟨C,F,I,J,M,P,S,W,a0,a4,a8,b1,b9,bad62,h,h4,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q,trivial⟩
           ·exact FQ.f13 frk12 5 ⟨F,P,W,a8,bad62,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·exact FQ.f1 frk0 4 ⟨plusaug29,plusboost63,trivial⟩
           ·exact FQ.f12 frk11 10 ⟨F,P,W,a8,bad62,h0,plusaug30,plusboost63,plusv1,q,r,trivial⟩
           ·exact FQ.f20 frk20 4 ⟨C,I,M,P,S,W,a4,a8,b0,b1,bad62,c5,e9,g8,h4,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,trivial⟩
           ·exact FQ.f18 frk17 3 ⟨C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,trivial⟩
        ·rcases rowX63 with rowX63|rowX63
         ·exact FQ.f13 frk12 6 ⟨M,P,W,rowX63,a0,a8,bad62,c2,h0,h4,plusaug29,plusaug30,plusv1,r,trivial⟩
         ·rcases b1 with b1|b1
          ·rcases pluscut3 with pluscut3|pluscut3
           ·rcases J with J|J
            ·exact FQ.f17 frk16 5 ⟨F,J,M,P,W,a4,a8,b1,b9,bad62,c2,c5,h4,plusaug29,plusaug30,plusv1,trivial⟩
            ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
             ·exact FQ.f1 frk0 5 ⟨plusaug29,plusboost63,trivial⟩
             ·exact FQ.f21 frk21 5 ⟨C,F,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,c2,h,h4,plusaug30,plusboost63,pluscut3,plusv1,r,trivial⟩
             ·exact FQ.f21 frk21 6 ⟨C,I,J,M,P,S,W,rowX63,a4,a8,b1,b9,bad62,c2,c5,d3,h,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,trivial⟩
             ·exact FQ.f21 frk21 7 ⟨C,F,I,J,M,P,S,W,a0,a4,a8,b1,b9,bad62,c2,h,h4,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,trivial⟩
           ·exact FQ.f13 frk12 7 ⟨F,M,P,W,a8,bad62,c2,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,trivial⟩
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·exact FQ.f1 frk0 6 ⟨plusaug29,plusboost63,trivial⟩
           ·exact FQ.f12 frk11 11 ⟨F,M,P,W,a8,bad62,c2,h0,plusaug30,plusboost63,plusv1,r,trivial⟩
           ·exact FQ.f20 frk20 5 ⟨C,I,M,P,S,W,a4,a8,b0,b1,bad62,c2,c5,e9,g8,h4,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,trivial⟩
           ·exact FQ.f18 frk17 4 ⟨C,I,M,P,S,W,a4,a8,b1,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,trivial⟩
    ·rcases P with P|P
     ·rcases a6 with a6|a6
      ·rcases A with A|A
       ·rcases pluscut3 with pluscut3|pluscut3
        ·exact FQ.f19 frk19 3 ⟨A,P,a0,a6,b0,bad62,c0,e5,f,f0,f1,g8,h,h2,plusaug29,pluscut3,plusv1,r,x,trivial⟩
        ·exact FQ.f16 frk15 7 ⟨A,C,a0,bad62,c2,c5,d6,f0,h,plusaug29,plusaug32,pluscut1,pluscut3,plusv1,q,r,x,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f20 frk20 6 ⟨A,C,F,P,a6,b0,b4,bad62,e5,e9,f1,h,h2,plusaug30,plusaug32,plusv1,q,r,x,trivial⟩
        ·rcases plusaug77 with plusaug77|plusaug77
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases b1 with b1|b1
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·exact FQ.f2 frk2 4 ⟨I,plusaug2,plusaug30,trivial⟩
            ·rcases rowX63 with rowX63|rowX63
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·exact FQ.f2 frk2 5 ⟨I,plusaug0,plusaug30,trivial⟩
              ·exact FQ.f21 frk21 8 ⟨C,I,P,S,rowX63,a6,b4,bad62,e5,e9,f1,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,x,trivial⟩
              ·exact FQ.f2 frk2 6 ⟨plusaug0,plusaug2,trivial⟩
             ·exact FQ.f24 frk24 0 ⟨C,I,M,P,S,rowX63,a2,a4,a6,a9,b1,b4,b9,bad62,d3,e9,f1,plusaug29,plusaug30,plusaug77,pluscut3,plusv1,q,x,trivial⟩
            ·exact FQ.f21 frk21 9 ⟨A,C,P,a4,a6,a9,b0,b1,b9,bad62,c0,f,f1,h,plusaug2,plusaug29,plusaug32,plusaug77,pluscut3,plusv1,x,trivial⟩
           ·rcases a8 with a8|a8
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·exact FQ.f2 frk2 7 ⟨I,plusaug2,plusaug30,trivial⟩
             ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
              ·exact FQ.f2 frk2 8 ⟨I,plusaug0,plusaug30,trivial⟩
              ·rcases rowX63 with rowX63|rowX63
               ·exact FQ.f21 frk21 10 ⟨C,I,P,S,rowX63,a6,b4,bad62,e5,e9,f1,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,x,trivial⟩
               ·exact FQ.f13 frk12 8 ⟨C,F,I,S,rowX63,a4,a8,b1,b4,d3,plusaug26,plusaug32,plusaug77,pluscut3,trivial⟩
              ·exact FQ.f2 frk2 9 ⟨plusaug0,plusaug2,trivial⟩
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·exact FQ.f1 frk0 7 ⟨plusaug29,plusone62,trivial⟩
              ·exact FQ.f19 frk19 4 ⟨A,F,P,a6,b0,bad62,c0,e5,f,f1,g8,h,h2,plusaug2,plusaug77,pluscut3,plusone62,plusv1,x,trivial⟩
              ·exact FQ.f20 frk20 7 ⟨A,C,I,P,S,a4,a6,b0,b1,bad62,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,x,trivial⟩
              ·exact FQ.f6 frk6 1 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
              ·exact FQ.f20 frk20 8 ⟨A,C,I,P,S,a4,a6,b0,b1,bad62,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,x,trivial⟩
              ·exact FQ.f3 frk3 5 ⟨h0,plusaug26,plusone62,r,trivial⟩
              ·exact FQ.f20 frk20 9 ⟨A,C,a2,a4,b1,b4,bad62,c2,e9,g7,h,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,pluscut3,plusone62,plusv1,q,x,trivial⟩
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·exact FQ.f1 frk0 8 ⟨plusaug29,plusone62,trivial⟩
             ·exact FQ.f12 frk11 12 ⟨F,P,W,a8,bad62,h0,plusaug30,plusone62,plusv1,q,r,trivial⟩
             ·exact FQ.f20 frk20 10 ⟨C,I,M,P,S,W,a4,a6,a8,b0,b1,bad62,f1,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,q,trivial⟩
             ·exact FQ.f6 frk6 2 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
             ·exact FQ.f18 frk17 5 ⟨C,I,P,S,W,a4,a8,b1,bad62,f,plusaug29,plusaug30,plusaug77,pluscut3,plusone62,plusv1,q,trivial⟩
             ·exact FQ.f3 frk3 6 ⟨h0,plusaug26,plusone62,r,trivial⟩
             ·exact FQ.f17 frk16 6 ⟨C,P,W,a4,a8,b1,bad62,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,pluscut3,plusone62,plusv1,q,trivial⟩
          ·exact FQ.f19 frk19 5 ⟨C,F,a2,a6,b4,bad62,c2,c5,e9,f1,plusaug29,plusaug30,plusaug32,plusaug77,pluscut1,pluscut3,plusv1,x,trivial⟩
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk0 9 ⟨plusaug29,plusboost63,trivial⟩
          ·exact FQ.f14 frk13 4 ⟨A,C,F,P,bad62,h,plusaug32,plusaug77,plusboost63,plusv1,q,r,x,trivial⟩
          ·exact FQ.f1 frk0 10 ⟨plusaug77,plusboost63,trivial⟩
          ·rcases pluscut3 with pluscut3|pluscut3
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·exact FQ.f2 frk2 10 ⟨I,plusaug2,plusaug30,trivial⟩
            ·rcases rowX63 with rowX63|rowX63
             ·exact FQ.f15 frk14 0 ⟨P,rowX63,bad62,c0,f,h,plusaug2,plusaug29,plusaug77,plusboost63,pluscut3,plusv1,q,x,trivial⟩
             ·rcases a8 with a8|a8
              ·exact FQ.f12 frk11 13 ⟨C,I,S,rowX63,a8,b4,d3,f,h,plusaug26,plusboost63,pluscut3,trivial⟩
              ·rcases b1 with b1|b1
               ·exact FQ.f22 frk22 0 ⟨C,F,I,P,S,W,a2,a4,a8,b1,b9,bad62,e9,f,g7,old62,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q,x,trivial⟩
               ·exact FQ.f18 frk17 6 ⟨C,I,P,S,W,a4,a8,b1,bad62,f,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q,trivial⟩
            ·exact FQ.f19 frk19 6 ⟨C,F,I,P,S,a0,a6,b0,bad62,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x,trivial⟩
           ·exact FQ.f19 frk19 7 ⟨C,F,a2,a6,b4,bad62,c2,c5,e9,f1,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,x,trivial⟩
      ·rcases plusaug77 with plusaug77|plusaug77
       ·rcases A with A|A
        ·exact FQ.f8 frk8 1 ⟨A,C,a0,c0,h,plusaug26,plusaug32,plusaug77,pluscut1,trivial⟩
        ·rcases a8 with a8|a8
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusaug30 with plusaug30|plusaug30
           ·exact FQ.f19 frk19 8 ⟨F,P,a6,b9,bad62,c0,e5,f,f1,g8,h2,old62,plusaug30,plusaug77,pluscut3,plusv1,x,trivial⟩
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·exact FQ.f2 frk2 11 ⟨I,plusaug0,plusaug30,trivial⟩
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·exact FQ.f2 frk2 12 ⟨I,plusaug2,plusaug30,trivial⟩
             ·rcases rowX63 with rowX63|rowX63
              ·exact FQ.f20 frk20 11 ⟨C,I,P,S,rowX63,b4,bad62,e5,e9,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,q,x,trivial⟩
              ·exact FQ.f14 frk13 5 ⟨C,F,I,S,rowX63,a2,a8,b4,d3,e9,g7,plusaug0,plusaug26,plusaug32,plusaug77,trivial⟩
             ·exact FQ.f1 frk0 11 ⟨plusaug0,plusaug2,trivial⟩
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·exact FQ.f2 frk2 13 ⟨I,plusaug2,plusaug30,trivial⟩
             ·exact FQ.f2 frk2 14 ⟨plusaug0,plusaug2,trivial⟩
             ·rcases b1 with b1|b1
              ·exact FQ.f21 frk21 11 ⟨A,C,I,P,S,a4,a6,a9,b1,b9,bad62,f1,h,plusaug0,plusaug2,plusaug29,plusaug30,plusaug77,pluscut3,plusv1,x,trivial⟩
              ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
               ·exact FQ.f1 frk0 12 ⟨plusaug29,plusone62,trivial⟩
               ·exact FQ.f11 frk10 4 ⟨A,F,bad62,c2,plusaug0,plusaug2,plusone62,plusv1,q,x,trivial⟩
               ·exact FQ.f13 frk12 9 ⟨A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62,trivial⟩
               ·exact FQ.f6 frk6 3 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
               ·exact FQ.f13 frk12 10 ⟨A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62,trivial⟩
               ·exact FQ.f3 frk3 7 ⟨h0,plusaug26,plusone62,r,trivial⟩
               ·exact FQ.f20 frk20 12 ⟨A,C,a2,a4,b1,b4,bad62,c2,e9,g7,plusaug0,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,pluscut3,plusone62,plusv1,q,x,trivial⟩
          ·exact FQ.f11 frk10 5 ⟨A,C,F,a0,a8,b4,c5,h,plusaug32,plusaug77,pluscut1,pluscut3,trivial⟩
         ·rcases plusaug30 with plusaug30|plusaug30
          ·exact FQ.f17 frk16 7 ⟨F,P,W,a6,a8,a9,b9,bad62,f1,plusaug30,plusaug77,pluscut1,plusv1,q,x,trivial⟩
          ·rcases rowX63 with rowX63|rowX63
           ·exact FQ.f13 frk12 11 ⟨P,W,rowX63,a0,a8,bad62,h0,h4,plusaug29,plusaug30,plusv1,q,r,trivial⟩
           ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
            ·exact FQ.f2 frk2 15 ⟨I,plusaug0,plusaug30,trivial⟩
            ·rcases b1 with b1|b1
             ·exact FQ.f23 frk23 0 ⟨C,I,M,P,S,W,rowX63,a2,a4,a8,a9,b1,b9,bad62,c5,d3,e9,g7,plusaug29,plusaug30,plusaug32,plusaug77,plusv1,q,trivial⟩
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·exact FQ.f1 frk0 13 ⟨plusaug29,plusone62,trivial⟩
              ·exact FQ.f12 frk11 14 ⟨F,P,W,a8,bad62,h0,plusaug30,plusone62,plusv1,q,r,trivial⟩
              ·exact FQ.f18 frk17 7 ⟨C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q,trivial⟩
              ·exact FQ.f6 frk6 4 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
              ·exact FQ.f18 frk17 8 ⟨C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q,trivial⟩
              ·exact FQ.f3 frk3 8 ⟨h0,plusaug26,plusone62,r,trivial⟩
              ·exact FQ.f19 frk19 9 ⟨C,P,a2,a4,b1,b4,bad62,c5,e9,g7,plusaug0,plusaug29,plusaug32,plusaug77,pluscut1,plusone62,plusv1,q,x,trivial⟩
            ·rcases b1 with b1|b1
             ·exact FQ.f23 frk23 1 ⟨C,I,M,P,S,W,rowX63,a2,a4,a8,a9,b1,b9,bad62,c5,e9,g7,plusaug0,plusaug29,plusaug30,plusaug32,plusaug77,plusv1,q,trivial⟩
             ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
              ·exact FQ.f1 frk0 14 ⟨plusaug29,plusone62,trivial⟩
              ·exact FQ.f12 frk11 15 ⟨F,P,W,a8,bad62,h0,plusaug30,plusone62,plusv1,q,r,trivial⟩
              ·exact FQ.f18 frk17 9 ⟨C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q,trivial⟩
              ·exact FQ.f6 frk6 5 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
              ·exact FQ.f18 frk17 10 ⟨C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,q,trivial⟩
              ·exact FQ.f3 frk3 9 ⟨h0,plusaug26,plusone62,r,trivial⟩
              ·exact FQ.f19 frk19 10 ⟨C,a2,a4,a8,b1,bad62,c2,c5,e9,g7,plusaug29,plusaug30,plusaug32,plusaug77,pluscut1,plusone62,plusv1,q,x,trivial⟩
       ·rcases a8 with a8|a8
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases pluscut3 with pluscut3|pluscut3
          ·exact FQ.f17 frk16 8 ⟨F,P,a6,b9,bad62,c0,f,f1,old62,plusaug30,plusaug77,pluscut3,plusv1,r,x,trivial⟩
          ·exact FQ.f19 frk19 11 ⟨C,P,a0,a2,a8,b4,bad62,c2,c5,e9,g7,h,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r,x,trivial⟩
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases A with A|A
           ·exact FQ.f17 frk16 9 ⟨A,P,a0,bad62,c0,e5,f,g8,h,h2,plusaug29,pluscut3,plusv1,q,r,x,trivial⟩
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·exact FQ.f1 frk0 15 ⟨plusaug29,plusboost63,trivial⟩
            ·exact FQ.f17 frk16 10 ⟨F,P,a6,b9,bad62,c0,f,f1,old62,plusaug77,plusboost63,pluscut3,plusv1,r,x,trivial⟩
            ·exact FQ.f1 frk0 16 ⟨plusaug77,plusboost63,trivial⟩
            ·rcases rowX63 with rowX63|rowX63
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·exact FQ.f2 frk2 16 ⟨I,plusaug2,plusaug30,trivial⟩
              ·exact FQ.f15 frk14 1 ⟨P,rowX63,bad62,c0,f,h,plusaug2,plusaug29,plusaug77,plusboost63,pluscut3,plusv1,q,x,trivial⟩
              ·rcases J with J|J
               ·exact FQ.f20 frk20 13 ⟨C,I,J,P,S,rowX63,a0,a6,b9,bad62,f,f1,h,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x,trivial⟩
               ·exact FQ.f20 frk20 14 ⟨A,C,I,J,P,S,a6,b9,bad62,c0,f,f1,h,plusaug2,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x,trivial⟩
             ·exact FQ.f12 frk11 16 ⟨C,I,S,rowX63,a8,b4,d3,f,h,plusaug26,plusboost63,pluscut3,trivial⟩
          ·exact FQ.f19 frk19 12 ⟨C,F,a0,a2,b4,bad62,c2,c5,e9,g7,h,plusaug29,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,q,r,x,trivial⟩
        ·rcases plusaug30 with plusaug30|plusaug30
         ·exact FQ.f12 frk11 17 ⟨F,P,W,a8,bad62,plusaug30,plusaug77,plusv1,q,r,vb65,trivial⟩
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk0 17 ⟨plusaug29,plusboost63,trivial⟩
          ·exact FQ.f12 frk11 18 ⟨F,P,W,a8,bad62,plusaug30,plusaug77,plusboost63,plusv1,q,r,trivial⟩
          ·exact FQ.f1 frk0 18 ⟨plusaug77,plusboost63,trivial⟩
          ·rcases b1 with b1|b1
           ·exact FQ.f22 frk22 1 ⟨C,F,I,M,P,S,W,a2,a4,a8,a9,b1,b9,bad62,c5,e9,g7,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,trivial⟩
           ·exact FQ.f18 frk17 11 ⟨C,I,P,S,W,a4,a8,b1,bad62,c5,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,trivial⟩
     ·rcases plusaug77 with plusaug77|plusaug77
      ·rcases A with A|A
       ·exact FQ.f8 frk8 2 ⟨A,C,a0,c0,h,plusaug26,plusaug32,plusaug77,pluscut1,trivial⟩
       ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
        ·rcases b1 with b1|b1
         ·exact FQ.f22 frk22 2 ⟨C,I,P,S,a2,a4,a9,b1,b4,b9,bad62,c2,d5,e9,g7,plusaug0,plusaug29,plusaug32,plusaug77,pluscut1,plusv1,x,trivial⟩
         ·exact FQ.f20 frk20 15 ⟨C,I,P,S,a2,a4,b1,b4,bad62,c2,d5,e9,g7,plusaug0,plusaug29,plusaug32,plusaug77,pluscut1,plusv1,x,trivial⟩
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·rcases plusaug30 with plusaug30|plusaug30
          ·exact FQ.f19 frk19 13 ⟨C,F,I,M,P,S,a0,a2,b4,bad62,c2,e9,g7,h,plusaug2,plusaug30,plusaug77,pluscut1,plusv1,x,trivial⟩
          ·exact FQ.f2 frk2 17 ⟨I,plusaug2,plusaug30,trivial⟩
         ·rcases rowX63 with rowX63|rowX63
          ·exact FQ.f20 frk20 16 ⟨C,I,P,S,rowX63,b4,bad62,c2,e5,e9,g7,h,h2,plusaug0,plusaug2,plusaug26,plusaug29,plusaug77,pluscut1,plusv1,x,trivial⟩
          ·rcases a8 with a8|a8
           ·exact FQ.f14 frk13 6 ⟨C,F,I,S,rowX63,a2,a8,b4,d3,e9,g7,plusaug0,plusaug26,plusaug32,plusaug77,trivial⟩
           ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
            ·exact FQ.f1 frk0 19 ⟨plusaug29,plusone62,trivial⟩
            ·exact FQ.f11 frk10 6 ⟨F,M,P,rowX63,bad62,c2,d3,plusone62,plusv1,x,trivial⟩
            ·rcases plusaug30 with plusaug30|plusaug30
             ·exact FQ.f11 frk10 7 ⟨F,M,P,rowX63,bad62,c2,d3,plusaug30,plusv1,x,trivial⟩
             ·rcases b1 with b1|b1
              ·exact FQ.f22 frk22 3 ⟨C,I,M,P,S,W,a2,a4,a8,a9,b1,b9,bad62,c2,c5,e9,g7,plusaug29,plusaug30,plusaug77,plusone62,plusv1,trivial⟩
              ·exact FQ.f18 frk17 12 ⟨C,I,M,P,S,W,a4,a8,b1,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,trivial⟩
            ·exact FQ.f6 frk6 6 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
            ·rcases plusaug30 with plusaug30|plusaug30
             ·exact FQ.f11 frk10 8 ⟨F,M,P,rowX63,bad62,c2,d3,plusaug30,plusv1,x,trivial⟩
             ·rcases b1 with b1|b1
              ·exact FQ.f23 frk23 2 ⟨C,I,M,P,S,W,rowX63,a2,a4,a8,a9,b1,b9,bad62,c2,c5,d3,e9,g7,plusaug29,plusaug30,plusaug32,plusaug77,plusv1,trivial⟩
              ·exact FQ.f18 frk17 13 ⟨C,I,M,P,S,W,a4,a8,b1,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusaug77,plusone62,plusv1,trivial⟩
            ·exact FQ.f3 frk3 10 ⟨h0,plusaug26,plusone62,r,trivial⟩
            ·exact FQ.f17 frk16 11 ⟨C,F,P,a2,b4,bad62,c2,e9,g7,plusaug26,plusaug29,plusaug32,plusaug77,pluscut1,plusone62,plusv1,x,trivial⟩
         ·exact FQ.f1 frk0 20 ⟨plusaug0,plusaug2,trivial⟩
        ·rcases a8 with a8|a8
         ·rcases pluscut3 with pluscut3|pluscut3
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·exact FQ.f1 frk0 21 ⟨plusaug29,plusone62,trivial⟩
           ·exact FQ.f11 frk10 9 ⟨A,F,M,P,bad62,c2,plusaug0,plusone62,plusv1,x,trivial⟩
           ·rcases b1 with b1|b1
            ·exact FQ.f18 frk17 14 ⟨A,C,I,M,S,a2,a4,a8,a9,b1,b4,b9,e9,f,g7,plusaug0,plusaug26,plusaug77,pluscut3,trivial⟩
            ·exact FQ.f13 frk12 12 ⟨A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62,trivial⟩
           ·exact FQ.f6 frk6 7 ⟨C,c0,plusaug26,plusaug32,plusaug77,pluscut1,plusone62,trivial⟩
           ·rcases b1 with b1|b1
            ·exact FQ.f18 frk17 15 ⟨A,C,I,S,a2,a4,a8,a9,b1,b4,b9,e9,f,g7,plusaug0,plusaug26,plusaug77,pluscut3,plusone62,trivial⟩
            ·exact FQ.f13 frk12 13 ⟨A,C,I,S,a4,a8,b1,b4,f,plusaug0,plusaug26,plusaug77,pluscut3,plusone62,trivial⟩
           ·exact FQ.f3 frk3 11 ⟨h0,plusaug26,plusone62,r,trivial⟩
           ·exact FQ.f3 frk3 12 ⟨f,pluscut1,pluscut3,plusone62,trivial⟩
          ·exact FQ.f11 frk10 10 ⟨A,C,F,a0,a8,b4,c5,h,plusaug32,plusaug77,pluscut1,pluscut3,trivial⟩
         ·rcases plusqrr with plusqrr|plusqrr
          ·rcases plusaug30 with plusaug30|plusaug30
           ·exact FQ.f19 frk19 14 ⟨C,F,I,M,P,S,W,a0,a2,a8,bad62,c2,e9,g7,h,plusaug30,plusaug77,pluscut1,plusv1,x,trivial⟩
           ·rcases b1 with b1|b1
            ·exact FQ.f23 frk23 3 ⟨C,I,M,P,S,W,a2,a4,a8,a9,b1,b9,bad62,c2,c5,e9,g7,h4,plusaug0,plusaug29,plusaug30,plusaug77,plusqrr,plusv1,trivial⟩
            ·exact FQ.f19 frk19 15 ⟨C,F,I,P,S,W,a4,a8,b1,bad62,c2,c5,h4,plusaug0,plusaug29,plusaug30,plusaug32,plusaug77,plusqrr,plusv1,trivial⟩
          ·rcases rowX63 with rowX63|rowX63
           ·rcases plusaug30 with plusaug30|plusaug30
            ·exact FQ.f19 frk19 16 ⟨C,F,I,M,P,S,W,a0,a2,a8,bad62,c2,e9,g7,h,plusaug30,plusaug77,pluscut1,plusv1,x,trivial⟩
            ·exact FQ.f18 frk17 16 ⟨I,P,W,rowX63,a0,a2,a8,bad62,c2,e9,g7,h0,h4,plusaug29,plusaug30,plusqrr,plusv1,r,trivial⟩
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases b1 with b1|b1
             ·exact FQ.f23 frk23 4 ⟨C,M,P,S,rowX63,a2,a4,a9,b1,b4,b9,bad62,c2,d5,e9,g7,plusaug0,plusaug2,plusaug29,plusaug32,plusaug77,plusv1,x,trivial⟩
             ·exact FQ.f18 frk17 17 ⟨C,I,M,P,S,rowX63,a4,b1,bad62,c2,d5,plusaug0,plusaug2,plusaug29,plusaug32,plusaug77,pluscut1,plusv1,x,trivial⟩
            ·exact FQ.f2 frk2 18 ⟨plusaug0,plusaug2,trivial⟩
            ·exact FQ.f11 frk10 11 ⟨F,P,rowX63,bad62,c2,plusaug0,plusaug2,plusaug29,plusv1,x,trivial⟩
      ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
       ·exact FQ.f1 frk0 22 ⟨plusaug29,plusboost63,trivial⟩
       ·exact FQ.f11 frk10 12 ⟨F,P,bad62,c2,f0,plusaug77,plusboost63,plusv1,x,trivial⟩
       ·exact FQ.f1 frk0 23 ⟨plusaug77,plusboost63,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f19 frk19 17 ⟨C,P,S,a2,b4,bad62,c2,d5,e9,f,g7,plusaug30,plusaug32,plusaug77,plusboost63,plusv1,x,trivial⟩
        ·rcases pluscut3 with pluscut3|pluscut3
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·exact FQ.f2 frk2 19 ⟨I,plusaug2,plusaug30,trivial⟩
          ·rcases rowX63 with rowX63|rowX63
           ·exact FQ.f15 frk14 2 ⟨P,rowX63,bad62,c0,c2,f,f0,h,plusaug2,plusaug29,plusaug77,plusboost63,pluscut3,plusv1,x,trivial⟩
           ·rcases a8 with a8|a8
            ·exact FQ.f12 frk11 19 ⟨C,I,S,rowX63,a8,b4,d3,f,h,plusaug26,plusboost63,pluscut3,trivial⟩
            ·rcases b1 with b1|b1
             ·exact FQ.f22 frk22 4 ⟨C,I,M,P,S,W,a2,a4,a8,b1,b9,bad62,c2,e9,f,g7,old62,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,x,trivial⟩
             ·exact FQ.f18 frk17 18 ⟨C,I,M,P,S,W,a4,a8,b1,bad62,c2,f,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,trivial⟩
          ·exact FQ.f17 frk16 12 ⟨C,F,I,P,S,a0,bad62,c2,f,h,plusaug2,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x,trivial⟩
         ·exact FQ.f18 frk17 19 ⟨C,F,P,a2,b4,bad62,c2,c5,e9,g7,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,x,trivial⟩
   ·rcases plusaug77 with plusaug77|plusaug77
    ·exact FQ.f6 frk6 8 ⟨C,I,S,plusaug26,plusaug32,plusaug77,pluscut1,trivial⟩
    ·rcases pluscut3 with pluscut3|pluscut3
     ·rcases A with A|A
      ·exact FQ.f17 frk16 13 ⟨A,a0,bad62,c0,c2,e5,f,f0,g8,h,h2,plusaug29,pluscut3,plusv1,q,r,x,trivial⟩
      ·rcases P with P|P
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f15 frk14 3 ⟨A,F,P,bad62,c0,f,h,plusaug30,plusaug77,pluscut3,plusv1,q,r,x,trivial⟩
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·exact FQ.f1 frk0 24 ⟨plusaug29,plusboost63,trivial⟩
         ·exact FQ.f17 frk16 14 ⟨A,C,I,P,S,bad62,c0,f,h,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,q,r,x,trivial⟩
         ·exact FQ.f1 frk0 25 ⟨plusaug77,plusboost63,trivial⟩
         ·exact FQ.f17 frk16 15 ⟨A,C,I,P,S,bad62,c0,f,h,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,q,x,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f11 frk10 13 ⟨F,P,bad62,c2,f0,plusaug30,plusaug77,plusv1,x,trivial⟩
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·exact FQ.f1 frk0 26 ⟨plusaug29,plusboost63,trivial⟩
         ·exact FQ.f15 frk14 4 ⟨C,I,P,S,bad62,c2,f,f0,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,r,x,trivial⟩
         ·exact FQ.f1 frk0 27 ⟨plusaug77,plusboost63,trivial⟩
         ·exact FQ.f15 frk14 5 ⟨C,I,P,S,bad62,c2,f,f0,plusaug29,plusaug30,plusaug77,plusboost63,pluscut3,plusv1,x,trivial⟩
     ·rcases e9 with e9|e9
      ·rcases a8 with a8|a8
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases P with P|P
         ·rcases A with A|A
          ·rcases f5 with f5|f5
           ·exact FQ.f10 frk9 1 ⟨F,bad62,f5,plusaug14,plusaug30,plusv1,q,x,trivial⟩
           ·rcases e1 with e1|e1
            ·exact FQ.f18 frk17 20 ⟨A,F,W,a0,b0,bad62,c2,c5,d6,e1,e9,f5,g8,h,old62,plusaug30,pluscut1,pluscut3,plusv1,trivial⟩
            ·exact FQ.f14 frk13 7 ⟨A,a0,a8,b0,c0,c5,e1,e9,g8,h,h4,pluscut1,pluscut3,q,r,trivial⟩
          ·rcases e1 with e1|e1
           ·rcases a1 with a1|a1
            ·exact FQ.f18 frk17 21 ⟨A,F,P,W,a1,b0,bad62,d3,e1,e9,g8,j,plusaug30,plusv1,q,trivial⟩
            ·exact FQ.f21 frk21 12 ⟨A,D,F,P,W,a1,a9,b0,bad62,c5,d3,e1,e9,f0,g8,h,j,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
           ·exact FQ.f17 frk16 16 ⟨A,F,a8,b0,b4,bad62,c2,c5,e1,e9,g8,h,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
         ·exact FQ.f20 frk20 17 ⟨C,F,P,a0,a8,b0,b4,bad62,c2,c5,d5,e9,f0,g8,h,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,x,trivial⟩
        ·rcases f5 with f5|f5
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk0 28 ⟨plusaug29,plusboost63,trivial⟩
          ·exact FQ.f10 frk9 2 ⟨F,bad62,f5,plusaug14,plusboost63,plusv1,q,x,trivial⟩
          ·exact FQ.f1 frk0 29 ⟨plusaug77,plusboost63,trivial⟩
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·exact FQ.f17 frk16 17 ⟨C,I,a0,bad62,c5,f5,h,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,x,trivial⟩
           ·exact FQ.f1 frk0 30 ⟨plusadv12,plusaug77,trivial⟩
           ·exact FQ.f16 frk15 8 ⟨C,I,a0,bad62,f5,h,h2,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,x,trivial⟩
           ·exact FQ.f5 frk5 1 ⟨I,c6,plusadv12,plusboost63,trivial⟩
         ·rcases a1 with a1|a1
          ·rcases e1 with e1|e1
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·exact FQ.f1 frk0 31 ⟨plusaug29,plusboost63,trivial⟩
            ·exact FQ.f18 frk17 22 ⟨F,W,a1,b0,bad62,c2,c5,d6,e1,e9,f5,g8,j,old62,plusaug30,plusboost63,pluscut3,plusv1,trivial⟩
            ·exact FQ.f1 frk0 32 ⟨plusaug77,plusboost63,trivial⟩
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·exact FQ.f18 frk17 23 ⟨C,a1,bad62,c2,c5,e1,f5,j,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,trivial⟩
             ·exact FQ.f1 frk0 33 ⟨plusadv12,plusaug77,trivial⟩
             ·rcases A with A|A
              ·exact FQ.f23 frk23 5 ⟨A,C,W,a0,a1,b0,bad62,c2,c5,e1,e9,f0,f5,g8,g9,h,h2,j,plusadv12,plusaug29,plusaug30,plusaug32,pluscut3,plusv1,trivial⟩
              ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
               ·exact FQ.f2 frk2 20 ⟨I,plusaug0,plusaug30,trivial⟩
               ·exact FQ.f22 frk22 5 ⟨C,I,W,a1,a9,b0,bad62,c2,c5,e1,e9,g8,h2,j,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
               ·exact FQ.f23 frk23 6 ⟨A,C,I,W,a1,a9,b0,bad62,c2,c5,e1,e9,g8,h2,j,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
             ·exact FQ.f5 frk5 2 ⟨I,c6,plusadv12,plusboost63,trivial⟩
           ·exact FQ.f7 frk7 1 ⟨c2,c5,e1,f5,plusaug30,pluscut3,trivial⟩
          ·rcases e1 with e1|e1
           ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
            ·exact FQ.f1 frk0 34 ⟨plusaug29,plusboost63,trivial⟩
            ·exact FQ.f17 frk16 18 ⟨D,F,a1,a9,bad62,c2,c5,e1,f0,f5,j,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,trivial⟩
            ·exact FQ.f1 frk0 35 ⟨plusaug77,plusboost63,trivial⟩
            ·exact FQ.f19 frk19 18 ⟨C,D,I,a1,a9,bad62,c2,c5,e1,f5,j,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,trivial⟩
           ·exact FQ.f7 frk7 2 ⟨c2,c5,e1,f5,plusaug30,pluscut3,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f16 frk15 9 ⟨C,F,M,S,W,a8,bad62,c2,d5,plusaug30,pluscut1,pluscut3,plusv1,q,r,vb65,trivial⟩
        ·rcases P with P|P
         ·exact FQ.f13 frk12 14 ⟨F,P,W,a8,bad62,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
         ·exact FQ.f13 frk12 15 ⟨F,M,P,W,a8,bad62,c2,c5,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,trivial⟩
      ·rcases a8 with a8|a8
       ·rcases plusaug30 with plusaug30|plusaug30
        ·rcases P with P|P
         ·rcases A with A|A
          ·rcases f5 with f5|f5
           ·exact FQ.f10 frk9 3 ⟨F,bad62,f5,plusaug14,plusaug30,plusv1,q,x,trivial⟩
           ·exact FQ.f20 frk20 18 ⟨A,C,F,I,a0,a2,b4,bad62,c2,c5,d6,e9,f0,f5,g7,h,plusaug30,plusaug32,pluscut3,plusv1,x,trivial⟩
          ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
           ·exact FQ.f19 frk19 19 ⟨A,F,I,a2,b4,bad62,c0,c2,d5,d6,e9,f0,g7,h,plusaug0,plusaug30,pluscut3,plusv1,q,x,trivial⟩
           ·exact FQ.f20 frk20 19 ⟨C,F,P,a8,b4,bad62,c5,d5,e5,e9,f0,g7,h2,plusaug0,plusaug30,plusaug32,pluscut3,plusv1,q,x,trivial⟩
           ·exact FQ.f11 frk10 14 ⟨A,F,P,bad62,plusaug0,plusaug30,plusv1,q,x,trivial⟩
         ·exact FQ.f18 frk17 24 ⟨C,F,P,a0,a8,b4,bad62,c0,c2,c5,d5,f0,h,plusaug30,plusaug32,pluscut1,pluscut3,plusv1,x,trivial⟩
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk1 0 ⟨plusaug29,plusboost63,trivial⟩
          ·exact FQ.f20 frk20 20 ⟨C,F,a0,a2,b4,bad62,c2,c5,e9,g7,g9,h,plusadv12,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,x,trivial⟩
          ·exact FQ.f1 frk1 1 ⟨plusaug77,plusboost63,trivial⟩
          ·exact FQ.f20 frk20 21 ⟨C,I,a0,a2,b4,bad62,c2,c5,e9,g7,h,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,x,trivial⟩
         ·exact FQ.f1 frk1 2 ⟨plusadv12,plusaug77,trivial⟩
         ·rcases A with A|A
          ·exact FQ.f21 frk21 13 ⟨A,C,a0,a2,b4,bad62,c2,c5,e9,f0,g7,g9,h,h2,plusadv12,plusaug29,plusaug30,plusaug32,pluscut3,plusv1,q,x,trivial⟩
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·exact FQ.f1 frk1 3 ⟨plusaug29,plusboost63,trivial⟩
           ·exact FQ.f21 frk21 14 ⟨A,C,F,a2,b4,bad62,c2,c5,e9,f0,g7,g9,h,h2,plusadv12,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,x,trivial⟩
           ·exact FQ.f1 frk1 4 ⟨plusaug77,plusboost63,trivial⟩
           ·rcases f5 with f5|f5
            ·exact FQ.f16 frk15 10 ⟨A,C,I,bad62,f5,h,h2,plusadv12,plusaug29,plusaug30,plusaug32,plusboost63,plusv1,q,x,trivial⟩
            ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
             ·exact FQ.f2 frk2 21 ⟨I,plusaug0,plusaug30,trivial⟩
             ·exact FQ.f20 frk20 22 ⟨C,I,a2,b4,bad62,c2,c5,e9,f0,g7,h2,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,x,trivial⟩
             ·rcases plusqrr with plusqrr|plusqrr
              ·exact FQ.f20 frk20 23 ⟨A,C,I,a2,b4,bad62,c2,c5,e9,f5,g7,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusqrr,plusv1,x,trivial⟩
              ·exact FQ.f21 frk21 15 ⟨A,C,I,a2,b4,bad62,c2,c5,e9,f5,g7,h2,plusadv12,plusaug0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusqrr,plusv1,x,trivial⟩
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk1 5 ⟨plusaug29,plusboost63,trivial⟩
          ·rcases f5 with f5|f5
           ·exact FQ.f10 frk9 4 ⟨F,bad62,f5,plusaug14,plusboost63,plusv1,q,x,trivial⟩
           ·exact FQ.f19 frk19 20 ⟨C,F,I,a2,b4,bad62,c2,c5,d6,e9,f0,f5,g7,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,x,trivial⟩
          ·exact FQ.f1 frk1 6 ⟨plusaug77,plusboost63,trivial⟩
          ·exact FQ.f5 frk5 3 ⟨I,c6,plusadv12,plusboost63,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f16 frk15 11 ⟨C,F,M,S,W,a8,bad62,c2,d5,plusaug30,pluscut1,pluscut3,plusv1,q,r,vb65,trivial⟩
        ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
         ·exact FQ.f1 frk1 7 ⟨plusaug29,plusboost63,trivial⟩
         ·exact FQ.f13 frk12 16 ⟨F,M,W,a8,bad62,c2,c5,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q,trivial⟩
         ·exact FQ.f1 frk1 8 ⟨plusaug77,plusboost63,trivial⟩
         ·exact FQ.f16 frk15 12 ⟨C,I,M,W,a8,bad62,c2,c5,plusaug29,plusaug30,plusaug32,plusboost63,pluscut1,pluscut3,plusv1,q,trivial⟩
  ·rcases pluscut3 with pluscut3|pluscut3
   ·rcases A with A|A
    ·exact FQ.f17 frk16 19 ⟨A,a0,bad62,c2,d6,e5,f,f0,g8,h,h0,h2,plusaug29,pluscut1,pluscut3,plusv1,q,x,trivial⟩
    ·rcases P with P|P
     ·rcases b1 with b1|b1
      ·rcases plusaug30 with plusaug30|plusaug30
       ·exact FQ.f18 frk17 25 ⟨A,P,a4,b1,b9,bad62,c0,f,f0,h,h0,old62,plusaug30,pluscut1,pluscut3,plusv1,q,vb65,x,trivial⟩
       ·exact FQ.f20 frk20 24 ⟨A,P,a4,b1,b9,bad62,d3,e5,f,f0,g8,h0,h2,old62,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases a8 with a8|a8
        ·exact FQ.f18 frk17 26 ⟨A,P,a4,a8,b1,b4,bad62,d6,e5,g8,h,h2,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
        ·exact FQ.f12 frk11 20 ⟨F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65,trivial⟩
       ·exact FQ.f17 frk16 20 ⟨A,P,a4,b1,bad62,c5,e5,g8,h,h2,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
     ·rcases e9 with e9|e9
      ·rcases plusaug30 with plusaug30|plusaug30
       ·exact FQ.f18 frk17 27 ⟨A,F,M,P,W,b0,bad62,c2,e9,f,g8,h,h0,plusaug30,pluscut3,plusv1,r,x,trivial⟩
       ·rcases b1 with b1|b1
        ·exact FQ.f21 frk21 16 ⟨P,W,a4,b0,b1,b9,bad62,c2,e5,e9,f,f0,g8,h0,h2,old62,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,trivial⟩
        ·exact FQ.f19 frk19 21 ⟨P,W,a4,b0,b1,bad62,c2,e5,e9,f0,g8,h0,h2,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,trivial⟩
      ·rcases plusaug30 with plusaug30|plusaug30
       ·exact FQ.f17 frk16 21 ⟨F,P,b4,bad62,c2,e5,e9,g7,h0,h2,plusaug30,pluscut1,plusv1,r,vb65,x,trivial⟩
       ·exact FQ.f18 frk17 28 ⟨P,b4,bad62,c2,e5,e9,f,g7,h0,h2,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,r,x,trivial⟩
   ·rcases a1 with a1|a1
    ·rcases e1 with e1|e1
     ·rcases a8 with a8|a8
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases A with A|A
        ·exact FQ.f17 frk16 22 ⟨A,F,a0,a1,bad62,c2,d6,e1,e5,g8,h,h2,j,plusaug30,pluscut1,plusv1,q,x,trivial⟩
        ·rcases e9 with e9|e9
         ·exact FQ.f20 frk20 25 ⟨A,F,a1,a8,b0,b4,bad62,c2,c5,d3,e1,e5,e9,g8,h2,j,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
         ·exact FQ.f18 frk17 29 ⟨A,F,a8,b4,bad62,c2,c5,d3,e5,e9,g7,h2,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
       ·rcases b1 with b1|b1
        ·rcases J with J|J
         ·exact FQ.f18 frk17 30 ⟨J,a1,a4,b1,b9,bad62,c2,c5,e1,e5,g8,h2,plusaug14,plusaug29,plusaug30,pluscut3,plusv1,q,trivial⟩
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk1 9 ⟨plusaug29,plusboost63,trivial⟩
          ·exact FQ.f19 frk19 22 ⟨F,a0,a1,a4,b1,bad62,c2,c5,e1,e5,g8,h,h2,j,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q,trivial⟩
          ·exact FQ.f20 frk20 26 ⟨F,J,a0,a1,a4,b1,bad62,c2,c5,e1,e5,g8,h,h2,j,plusaug29,plusaug30,plusboost63,pluscut3,plusv1,q,trivial⟩
          ·exact FQ.f17 frk16 23 ⟨J,a1,a4,b1,bad62,c2,c5,d6,e1,j,plusaug14,plusaug29,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q,trivial⟩
        ·exact FQ.f16 frk15 13 ⟨a1,a4,b1,bad62,c2,c5,d6,e1,j,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
      ·rcases P with P|P
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f12 frk11 21 ⟨F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65,trivial⟩
        ·rcases b1 with b1|b1
         ·exact FQ.f18 frk17 31 ⟨F,P,a1,a4,a8,b1,bad62,c5,e5,g8,h2,h4,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
         ·exact FQ.f15 frk14 6 ⟨P,W,a4,a8,b1,bad62,c5,d6,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f12 frk11 22 ⟨F,M,P,W,a8,bad62,c2,h0,plusaug30,plusv1,r,vb65,trivial⟩
        ·exact FQ.f17 frk16 24 ⟨F,P,a1,bad62,c2,c5,e1,e5,g8,h2,j,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,trivial⟩
     ·rcases P with P|P
      ·rcases a8 with a8|a8
       ·rcases b1 with b1|b1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·exact FQ.f18 frk17 32 ⟨A,F,a0,a1,a4,b1,bad62,c2,c5,d6,e1,e5,g8,h,h2,plusaug30,pluscut1,plusv1,q,trivial⟩
          ·exact FQ.f14 frk13 8 ⟨A,F,a8,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
         ·exact FQ.f16 frk15 14 ⟨a1,a4,b1,b9,bad62,c2,c5,d6,e1,old62,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·exact FQ.f15 frk14 7 ⟨A,a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
          ·exact FQ.f14 frk13 9 ⟨A,F,a8,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
         ·exact FQ.f15 frk14 8 ⟨a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f12 frk11 23 ⟨F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65,trivial⟩
        ·exact FQ.f14 frk13 10 ⟨F,W,a8,bad62,c2,c5,e1,h0,plusaug29,plusaug30,pluscut3,plusv1,q,r,trivial⟩
      ·exact FQ.f7 frk7 3 ⟨P,c2,d5,e1,g9,pluscut3,trivial⟩
    ·rcases e1 with e1|e1
     ·rcases a8 with a8|a8
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases A with A|A
        ·exact FQ.f18 frk17 33 ⟨A,D,F,a0,a1,bad62,c2,d6,e1,e5,g8,h,h2,j,plusaug30,pluscut1,plusv1,q,trivial⟩
        ·exact FQ.f18 frk17 34 ⟨A,D,F,a1,a8,b4,bad62,c2,c5,d3,e1,j,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
       ·rcases b1 with b1|b1
        ·rcases C with C|C
         ·rcases P with P|P
          ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
           ·exact FQ.f1 frk1 10 ⟨plusaug29,plusboost63,trivial⟩
           ·exact FQ.f22 frk22 6 ⟨C,D,a0,a1,a4,b1,b9,bad62,c2,c5,e1,e5,g8,h,h2,old62,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,r,trivial⟩
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·exact FQ.f2 frk2 22 ⟨I,plusaug2,plusaug30,trivial⟩
            ·exact FQ.f21 frk21 17 ⟨C,P,a4,a9,b1,b9,bad62,c5,e1,e5,g8,h,h2,old62,plusaug2,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
            ·exact FQ.f22 frk22 7 ⟨C,D,a0,a1,a4,a9,b1,b9,bad62,c2,c5,e5,g8,h,h2,plusaug2,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
           ·exact FQ.f20 frk20 27 ⟨C,D,P,a0,a1,a4,a9,b1,bad62,c5,e1,h,h0,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
          ·exact FQ.f19 frk19 23 ⟨D,F,P,a1,a9,bad62,c2,c5,e1,e5,f0,g8,h2,j,old62,plusaug29,plusaug30,pluscut3,plusv1,trivial⟩
         ·rcases plusboost63 with plusboost63|plusboost63|plusboost63|plusboost63
          ·exact FQ.f1 frk1 11 ⟨plusaug29,plusboost63,trivial⟩
          ·exact FQ.f19 frk19 24 ⟨D,F,a0,a1,bad62,c2,c5,e1,e5,g8,h,h2,j,plusaug30,plusboost63,pluscut1,pluscut3,plusv1,q,trivial⟩
          ·rcases P with P|P
           ·exact FQ.f23 frk23 7 ⟨C,D,I,P,a0,a1,a4,b1,b9,bad62,c5,e1,e5,g8,h,h2,old62,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
           ·exact FQ.f19 frk19 25 ⟨D,F,P,a1,a9,bad62,c2,c5,e1,e5,f0,g8,h2,j,old62,plusaug29,plusaug30,pluscut3,plusv1,trivial⟩
          ·exact FQ.f19 frk19 26 ⟨C,D,I,a1,bad62,c2,c5,e1,j,plusaug14,plusaug29,plusaug30,plusaug32,plusboost63,pluscut3,plusv1,q,trivial⟩
        ·exact FQ.f17 frk16 25 ⟨D,a1,a4,b1,bad62,c2,c5,d6,e1,j,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
      ·rcases plusaug30 with plusaug30|plusaug30
       ·rcases P with P|P
        ·exact FQ.f12 frk11 24 ⟨F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65,trivial⟩
        ·exact FQ.f12 frk11 25 ⟨F,M,P,W,a8,bad62,c2,h0,plusaug30,plusv1,r,vb65,trivial⟩
       ·exact FQ.f18 frk17 35 ⟨D,F,a1,a8,bad62,c2,c5,e1,h0,h4,j,plusaug29,plusaug30,pluscut3,plusv1,q,r,trivial⟩
     ·rcases P with P|P
      ·rcases a8 with a8|a8
       ·rcases b1 with b1|b1
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·exact FQ.f19 frk19 27 ⟨A,D,a0,a1,a4,b1,bad62,c2,c5,d6,e1,e5,g8,h,h2,plusaug30,pluscut1,plusv1,q,trivial⟩
          ·exact FQ.f18 frk18 0 ⟨A,D,F,a1,a4,a8,b1,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
         ·exact FQ.f17 frk16 26 ⟨D,a1,a4,b1,b9,bad62,c2,c5,d6,e1,old62,plusaug14,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,trivial⟩
        ·rcases plusaug30 with plusaug30|plusaug30
         ·rcases A with A|A
          ·exact FQ.f15 frk14 9 ⟨A,a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
          ·exact FQ.f14 frk13 11 ⟨A,F,a8,b4,bad62,c2,c5,d3,e1,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
         ·exact FQ.f15 frk14 10 ⟨a0,a4,b1,bad62,c2,c5,d6,e1,h,plusaug29,plusaug30,pluscut1,pluscut3,plusv1,q,x,trivial⟩
       ·rcases plusaug30 with plusaug30|plusaug30
        ·exact FQ.f12 frk11 26 ⟨F,P,W,a8,bad62,h0,plusaug30,plusv1,q,r,vb65,trivial⟩
        ·exact FQ.f14 frk13 12 ⟨F,W,a8,bad62,c2,c5,e1,h0,plusaug29,plusaug30,pluscut3,plusv1,q,r,trivial⟩
      ·exact FQ.f7 frk7 4 ⟨P,c2,d5,e1,g9,pluscut3,trivial⟩

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67QaFlat (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .qa k l s a d o i b yy P R H T v)
 (rootLoc:(R-T)%4=0):
 0≤3*k+1*o+9*i-4*b+2*yy+3*T+1*v+1*w:=by
 have old62:=row_c r pr
 simp only[grade] at old62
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
 obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine tree67QaFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r18 r23 r44 r6 r7 r9;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tv;omega
 ·clear * - la;omega
 ·clear * - nb;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r24;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - rootLoc r32 r30 na;omega
 ·clear * - r40;omega
 ·clear * - ;omega
 ·clear * - r41 r19 r43 r8;omega
 ·clear * - op;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
