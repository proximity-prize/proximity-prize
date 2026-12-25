import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.mul 2 (.v 4)))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 5))
private noncomputable def fr3:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 6))) (.mul 12 (.v 7))) (.mul 10 (.v 2))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 11))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 9))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 14)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 14)) (.mul 2 (.v 13)))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.k 1))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 3) (.v 14)) (.v 5)))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.v 4))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 15)) (.mul 1 (.v 16))))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 17))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 18)) (.v 3))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr22:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 2))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 12))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 10))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 10)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 6))) (.v 16))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 6))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 15)) (.mul 2 (.v 14)))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 3) (.v 15)) (.v 5)))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 6)) (.mul 1 (.v 16))))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 1))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 2)) (.mul 20 (.v 3))) (.mul 3 (.v 4))) (.mul 6 (.v 5))) (.mul 2 (.v 6))) (.v 7)) (.mul 50 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr36:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 2)) (.mul 9 (.v 10))) (.mul 12 (.v 3))) (.mul 10 (.v 4))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 7))) (.mul 24 (.v 8))) (.mul 12 (.v 9))) (.mul 12 (.v 0))) (.mul 12 (.v 11))) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 3))) (.v 6))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 4)) (.v 6)) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.v 15))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 12)) (.v 13)) (.mul 2 (.v 11)))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 2))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 12) (.v 13)) (.v 1)))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 14)) (.mul 1 (.v 15))))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 8))) (.v 16))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 6)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 13)) (.v 14)) (.mul 2 (.v 11)))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.k 1) (.v 6))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 13) (.v 14)) (.v 1)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 15)) (.mul 1 (.v 16))) (.k 2))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 8))) (.v 12))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 5))) (.mul 3 (.v 6))) (.v 8))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr59:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.sub (.neg (.v 3)) (.k 2))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 0))) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 0)) (.mul 2 (.v 1))) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.neg (.k 1)))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.neg (.v 4)) (.k 2))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 1))) (.mul 4 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 3))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 6))) (.mul 2 (.v 9)))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 5))) (.mul 3 (.v 10)))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 11)))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 0))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 9))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.k 2))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 10))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 11))) (.mul 3 (.v 8))) (.v 5))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 6)) (.mul 20 (.v 7))) (.mul 3 (.v 0))) (.mul 6 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.mul 50 (.v 1))) (.mul 2 (.v 11)))
private noncomputable def fr86:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 6)) (.mul 9 (.v 12))) (.mul 12 (.v 7))) (.mul 10 (.v 0))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 1))) (.mul 12 (.v 11))) (.mul 12 (.v 4))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 7))) (.v 9))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 6)) (.v 12)) (.mul 6 (.v 7))) (.mul 9 (.v 0))) (.mul 6 (.v 8))) (.mul 3 (.v 9))) (.mul 5 (.v 10))) (.mul 86 (.v 1))) (.mul 28 (.v 13)))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 14)) (.mul 2 (.v 13)))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 8)))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 14)) (.v 5)))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 1))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 0))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 9)))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 5))) (.mul 3 (.v 10)))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.k 1) (.v 7))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 0) (.v 8)) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 9)) (.mul 20 (.v 10))) (.mul 3 (.v 0))) (.mul 6 (.v 8))) (.mul 2 (.v 6))) (.v 11)) (.mul 50 (.v 1))) (.mul 2 (.v 12)))
private noncomputable def fr105:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 13))) (.mul 12 (.v 10))) (.mul 10 (.v 0))) (.mul 8 (.v 8))) (.mul 11 (.v 6))) (.mul 24 (.v 11))) (.mul 24 (.v 1))) (.mul 12 (.v 12))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 13) (.mul 2 (.v 0))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 10))) (.v 6))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 16)) (.mul 2 (.v 14)))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 8))) (.v 6))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 16)) (.v 5)))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 15))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 9)) (.mul 4 (.v 10))) (.mul 2 (.v 0))) (.mul 2 (.v 8))) (.mul 4 (.v 11))) (.mul 12 (.v 1)))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 0))) (.v 1))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 2))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 0))) (.mul 3 (.v 1))) (.v 2))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 3)) (.mul 20 (.v 4))) (.mul 3 (.v 5))) (.mul 6 (.v 6))) (.mul 2 (.v 7))) (.v 8)) (.mul 50 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr120:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 11))) (.mul 12 (.v 4))) (.mul 10 (.v 5))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 8))) (.mul 24 (.v 9))) (.mul 12 (.v 10))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr121:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 13))) (.mul 2 (.v 2))) (.mul 2 (.v 14)))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 4))) (.v 7))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 3)) (.v 11)) (.mul 6 (.v 4))) (.mul 9 (.v 5))) (.mul 6 (.v 6))) (.mul 3 (.v 7))) (.mul 5 (.v 8))) (.mul 86 (.v 9))) (.mul 28 (.v 12)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 13)) (.v 15)) (.mul 2 (.v 12)))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.neg (.k 1)))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 13) (.v 15)) (.v 1)))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 14))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 2))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 0))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 2))
private noncomputable def fr134:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 2))) (.mul 12 (.v 3))) (.mul 10 (.v 4))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 7))) (.mul 24 (.v 8))) (.mul 12 (.v 9))) (.mul 12 (.v 0))) (.mul 12 (.v 10))) (.k 0)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 2)) (.mul 2 (.v 3))) (.v 6))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 2)) (.mul 6 (.v 3))) (.mul 9 (.v 4))) (.mul 6 (.v 5))) (.mul 3 (.v 6))) (.mul 5 (.v 7))) (.mul 86 (.v 8))) (.mul 28 (.v 10)))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 4 (.v 7))) (.mul 12 (.v 8)))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 2) (.v 3)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fr143:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 7)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 2))) (.mul 8 (.v 3))) (.mul 11 (.v 4))) (.mul 24 (.v 10))) (.mul 24 (.v 11))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 14)))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 4))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 11))) (.mul 3 (.v 15)))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr149:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 16)) (.mul 2 (.v 13)))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 15)) (.k 1))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 5) (.v 16)) (.v 1)))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 12)) (.v 15)) (.mul 2 (.v 11)))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 12) (.v 15)) (.v 1)))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 16) (.mul 1 (.v 13))) (.v 14)))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr159:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 6))) (.mul 12 (.v 7))) (.mul 10 (.v 8))) (.mul 8 (.v 9))) (.mul 11 (.v 2))) (.mul 24 (.v 10))) (.mul 24 (.v 11))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr160:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 8))) (.v 2)) (.mul 4 (.v 14))) (.mul 2 (.v 3))) (.mul 2 (.v 15)))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 14)) (.v 16)) (.mul 2 (.v 13)))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 2))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.add (.k 1) (.v 2))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 14) (.v 16)) (.v 1)))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr167:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 0))) (.mul 8 (.v 11))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 1))) (.mul 12 (.v 13))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 0))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 6))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 2))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 17)) (.mul 2 (.v 14)))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 11)))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 17)) (.v 5)))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 11))) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr176:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 2)) (.mul 9 (.v 3))) (.mul 12 (.v 4))) (.mul 10 (.v 5))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 8))) (.mul 24 (.v 9))) (.mul 12 (.v 10))) (.mul 12 (.v 0))) (.mul 12 (.v 11))) (.k 0)
private noncomputable def fr177:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 7))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 15)) (.v 12))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 12)) (.v 16)) (.mul 2 (.v 11)))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 12) (.v 16)) (.v 1)))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 15) (.mul 1 (.v 13))) (.v 14)) (.k 0))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 6))) (.mul 3 (.v 7))) (.v 9))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 16)) (.v 3))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 9))) (.mul 3 (.v 2))) (.v 11))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 2))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 2))) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 6))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 15)) (.v 13))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 4 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 8))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 10)) (.mul 20 (.v 11))) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 12)) (.mul 50 (.v 5))) (.mul 2 (.v 13)))
private noncomputable def fr199:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 14))) (.mul 12 (.v 11))) (.mul 10 (.v 2))) (.mul 8 (.v 3))) (.mul 11 (.v 4))) (.mul 24 (.v 12))) (.mul 24 (.v 5))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr200:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 2))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 11))) (.v 4))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 10)) (.v 14)) (.mul 6 (.v 11))) (.mul 9 (.v 2))) (.mul 6 (.v 3))) (.mul 3 (.v 4))) (.mul 5 (.v 12))) (.mul 86 (.v 5))) (.mul 28 (.v 15)))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 5))) (.mul 3 (.v 9)))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 6)) (.v 17)) (.mul 2 (.v 15)))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.neg (.k 1)))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 6) (.v 17)) (.v 1)))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 16))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 2))
private noncomputable def fr210:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 4))) (.mul 12 (.v 5))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr211:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 8)) (.mul 4 (.v 13))) (.mul 2 (.v 2))) (.mul 2 (.v 14)))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 8))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 4)) (.mul 4 (.v 10))) (.mul 3 (.v 15)))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 13)) (.v 16)) (.mul 2 (.v 12)))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 15)) (.k 1))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 13) (.v 16)) (.v 1)))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 2))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 0))) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 1))) (.mul 4 (.v 2))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.v 3))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 9))
private noncomputable def fr221:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 0))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 13))) (.mul 24 (.v 1))) (.mul 12 (.v 14))) (.mul 12 (.v 4))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 0))) (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 7))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 2))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 18)) (.mul 2 (.v 15)))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 18)) (.v 5)))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr230:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 6))) (.mul 3 (.v 7))) (.v 1))
private noncomputable def fr231:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 2))) (.mul 8 (.v 3))) (.mul 11 (.v 4))) (.mul 24 (.v 13))) (.mul 24 (.v 5))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr232:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 2))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 4))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 7))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 5))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 1)) (.mul 20 (.v 6))) (.mul 3 (.v 2))) (.mul 6 (.v 7))) (.mul 2 (.v 8))) (.v 9)) (.mul 50 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr238:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 12))) (.mul 12 (.v 6))) (.mul 10 (.v 2))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr239:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 6))) (.v 8))
private noncomputable def fr240:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr241:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 10))) (.mul 3 (.v 14)))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 15)) (.mul 2 (.v 13)))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 14))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 14)) (.k 1))
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.k 1) (.v 9))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 1)) (.mul 4 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 10))) (.mul 12 (.v 11)))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 14))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.v 6))
private noncomputable def fr249:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 7))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 8)) (.v 9)) (.v 2)) (.v 10))
private noncomputable def fr251:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 13))) (.mul 24 (.v 5))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr252:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 9))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 16)) (.mul 2 (.v 15)))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 17))) (.v 11)) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 16)) (.v 7)))
private noncomputable def fr256:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 4))
private noncomputable def fr257:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 14))) (.mul 24 (.v 5))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr258:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 17)) (.mul 2 (.v 16)))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 10) (.v 11))) (.k 0))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 12)) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 17)) (.v 7)))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 4))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 6))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 2))) (.v 6)) (.v 8))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 8)) (.mul 3 (.v 5))) (.v 1))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 7))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 4))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.neg (.v 6)) (.k 2))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 0)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 1))
private noncomputable def fr273:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 6))) (.mul 12 (.v 7))) (.mul 10 (.v 0))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 1))) (.mul 12 (.v 11))) (.mul 12 (.v 4))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr274:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 5)) (.v 6)) (.mul 6 (.v 7))) (.mul 9 (.v 0))) (.mul 6 (.v 8))) (.mul 3 (.v 9))) (.mul 5 (.v 10))) (.mul 86 (.v 1))) (.mul 28 (.v 12)))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 12))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.sub (.neg (.v 5)) (.k 2))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr278:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 5))) (.mul 12 (.v 12))) (.mul 12 (.v 3))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr279:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 4 (.v 8))) (.mul 2 (.v 1))) (.mul 2 (.v 9))) (.mul 4 (.v 11))) (.mul 12 (.v 5)))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 2))) (.v 1)) (.v 3))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 3)) (.mul 4 (.v 4))) (.mul 4 (.v 0))) (.v 1))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 0))) (.v 4))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 2))) (.v 6)) (.v 7))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 1)) (.mul 2 (.v 5))) (.v 5))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 8))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 6)) (.mul 6 (.v 7))) (.mul 9 (.v 2))) (.mul 6 (.v 8))) (.mul 3 (.v 9))) (.mul 5 (.v 10))) (.mul 86 (.v 11))) (.mul 28 (.v 13)))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 13))
private noncomputable def fr288:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 9))) (.v 6)) (.k 1))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 3) (.v 7)) (.v 5)))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 8))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 4))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 11)))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 10))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 3)) (.v 11))
private noncomputable def fr297:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 7))) (.mul 3 (.v 1))) (.mul 6 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.mul 50 (.v 5))) (.mul 2 (.v 11)))
private noncomputable def fr298:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 7))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 5))) (.mul 12 (.v 11))) (.mul 12 (.v 3))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr299:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 6)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 0))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 1))) (.mul 12 (.v 12))) (.mul 12 (.v 4))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 6)) (.v 7)) (.mul 6 (.v 8))) (.mul 9 (.v 0))) (.mul 6 (.v 9))) (.mul 3 (.v 10))) (.mul 5 (.v 11))) (.mul 86 (.v 1))) (.mul 28 (.v 13)))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 6)) (.mul 4 (.v 8))) (.mul 2 (.v 0))) (.mul 2 (.v 9))) (.mul 4 (.v 11))) (.mul 12 (.v 1)))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 1)) (.mul 20 (.v 2))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 6)) (.mul 50 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr303:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 9))) (.mul 12 (.v 2))) (.mul 10 (.v 3))) (.mul 8 (.v 4))) (.mul 11 (.v 5))) (.mul 24 (.v 6))) (.mul 24 (.v 7))) (.mul 12 (.v 8))) (.mul 12 (.v 0))) (.mul 12 (.v 10))) (.k 0)
private noncomputable def fr304:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 2))) (.v 5))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 7))) (.mul 3 (.v 11)))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 7))) (.v 11)) (.k 1))
private noncomputable def fr307:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 8))) (.mul 3 (.v 9))) (.v 11))
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 3))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 15))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 16)) (.k 2))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 2))) (.mul 4 (.v 4))) (.mul 2 (.v 6)))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 8))) (.mul 3 (.v 0))) (.mul 6 (.v 9))) (.mul 2 (.v 10))) (.v 11)) (.mul 50 (.v 1))) (.mul 2 (.v 12)))
private noncomputable def fr314:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 13))) (.mul 12 (.v 8))) (.mul 10 (.v 0))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 1))) (.mul 12 (.v 12))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr315:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 15))) (.v 2)) (.v 16)) (.mul 3 (.v 17))) (.v 7))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 8))) (.v 10))
private noncomputable def fr317:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 17) (.v 15))) (.k 0))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 6))) (.mul 3 (.v 1))) (.mul 6 (.v 7))) (.mul 2 (.v 8))) (.v 9)) (.mul 50 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr319:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 6))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 3))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr320:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 16)) (.mul 2 (.v 13)))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.add (.k 1) (.v 8))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 17) (.mul 1 (.v 14))) (.v 15)))
private noncomputable def fr324:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 5))) (.mul 12 (.v 6))) (.mul 10 (.v 2))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr325:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 8))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 5)) (.mul 6 (.v 6))) (.mul 9 (.v 2))) (.mul 6 (.v 7))) (.mul 3 (.v 8))) (.mul 5 (.v 9))) (.mul 86 (.v 10))) (.mul 28 (.v 12)))
private noncomputable def fr327:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.k 0))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 12))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 1)) (.mul 4 (.v 6))) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.mul 4 (.v 9))) (.mul 12 (.v 10)))
private noncomputable def fr330:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 5)) (.k 1))
private noncomputable def fr331:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 15)) (.mul 2 (.v 13)))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 15)) (.v 5)))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 14))
private noncomputable def fr335:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 12)) (.mul 6 (.v 6))) (.mul 9 (.v 2))) (.mul 6 (.v 7))) (.mul 3 (.v 8))) (.mul 5 (.v 9))) (.mul 86 (.v 10))) (.mul 28 (.v 13)))
private noncomputable def fr336:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 13))
private noncomputable def fr337:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 7))) (.mul 3 (.v 8))) (.v 10))
private noncomputable def fr338:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 8))) (.mul 3 (.v 9))) (.v 5))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 6)) (.v 9)) (.mul 2 (.v 17)))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 14) (.mul 1 (.v 17))) (.v 16)) (.k 0))
private noncomputable def fr341:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 0)) (.mul 4 (.v 2))) (.mul 2 (.v 17))) (.v 11)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr342:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 1))
private noncomputable def fr343:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr344:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 0))) (.mul 8 (.v 11))) (.mul 11 (.v 12))) (.mul 24 (.v 13))) (.mul 24 (.v 1))) (.mul 12 (.v 14))) (.mul 12 (.v 4))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr345:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 8))) (.v 2)) (.v 16)) (.mul 3 (.v 17))) (.v 7))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 0)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 9)) (.v 12)) (.mul 2 (.v 17)))
private noncomputable def fr348:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.k 1))
private noncomputable def fr349:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 7)) (.mul 6 (.v 8))) (.mul 9 (.v 1))) (.mul 6 (.v 9))) (.mul 3 (.v 10))) (.mul 5 (.v 11))) (.mul 86 (.v 5))) (.mul 28 (.v 13)))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 2))
private noncomputable def fr351:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 7)) (.mul 3 (.v 5))) (.v 1))
private noncomputable def fr352:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 2))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 0))) (.mul 2 (.v 8))) (.mul 4 (.v 10))) (.mul 12 (.v 1)))
private noncomputable def fr354:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 2))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 16)) (.v 8))
private noncomputable def fr356:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 2))
private noncomputable def fr357:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr358:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 6))
private noncomputable def fr359:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.sub (.sub (.v 2) (.v 14)) (.v 6)))
private noncomputable def fr360:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 12)) (.mul 6 (.v 7))) (.mul 9 (.v 1))) (.mul 6 (.v 8))) (.mul 3 (.v 9))) (.mul 5 (.v 10))) (.mul 86 (.v 5))) (.mul 28 (.v 13)))
private noncomputable def fr361:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 7)) (.mul 4 (.v 8))) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr362:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 2) (.mul 2 (.v 1))) (.v 0)) (.k 1))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.k 2))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 10) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 1)) (.mul 20 (.v 5))) (.mul 3 (.v 2))) (.mul 6 (.v 6))) (.mul 2 (.v 7))) (.v 8)) (.mul 50 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr367:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 11))) (.mul 12 (.v 5))) (.mul 10 (.v 2))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 8))) (.mul 24 (.v 9))) (.mul 12 (.v 10))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr368:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 5))) (.v 7))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 9))) (.mul 3 (.v 13)))
private noncomputable def fr370:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 3) (.v 14))) (.k 0))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 15)) (.k 0))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 14)) (.mul 2 (.v 12))) (.v 15))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 9))) (.v 13))
private noncomputable def fr374:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 6))) (.mul 3 (.v 7))) (.v 9))
private noncomputable def fr375:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 0)) (.mul 4 (.v 5))) (.mul 2 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def fr377:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 7))) (.mul 3 (.v 2)))
private noncomputable def fr378:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.neg (.k 1)))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 6))
private noncomputable def fr381:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 8))) (.v 6))
private noncomputable def fr382:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 8))) (.mul 3 (.v 6)))
private noncomputable def fr383:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 7))) (.mul 24 (.v 12))) (.mul 24 (.v 5))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr384:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 15)))
private noncomputable def fr385:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 7))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 9)) (.mul 6 (.v 10))) (.mul 9 (.v 1))) (.mul 6 (.v 11))) (.mul 3 (.v 7))) (.mul 5 (.v 12))) (.mul 86 (.v 5))) (.mul 28 (.v 14)))
private noncomputable def fr387:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 16))) (.k 0))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 11)))
private noncomputable def fr389:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 16)) (.v 17)) (.k 0))
private noncomputable def fr390:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr391:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 16)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 4 (.v 10))) (.mul 2 (.v 1))) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 12 (.v 5)))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 11))) (.mul 3 (.v 7))) (.v 5))
private noncomputable def fr394:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr395:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 3)) (.v 5)) (.mul 2 (.v 11))) (.v 14)) (.mul 2 (.v 12))) (.v 15))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 11) (.v 14))) (.k 0))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 14)) (.v 17)) (.k 0))
private noncomputable def fr398:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 12)) (.mul 1 (.v 15))))
private noncomputable def fr399:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 16) (.mul 1 (.v 12))) (.v 13)))
private noncomputable def fr400:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.v 14)) (.mul 2 (.v 10))) (.v 17))
private noncomputable def fr401:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 4 (.v 1))) (.v 2))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 3))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 0))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 13)))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 2)) (.v 10)) (.mul 6 (.v 3))) (.mul 9 (.v 4))) (.mul 6 (.v 5))) (.mul 3 (.v 6))) (.mul 5 (.v 7))) (.mul 86 (.v 8))) (.mul 28 (.v 11)))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 12) (.v 14))) (.k 0))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 12) (.v 14)) (.v 15)) (.k 0))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 12)) (.v 14)) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr410:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 4)) (.mul 20 (.v 5))) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.mul 2 (.v 1))) (.v 8)) (.mul 50 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr411:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 4)) (.mul 9 (.v 11))) (.mul 12 (.v 5))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 1))) (.mul 24 (.v 8))) (.mul 24 (.v 9))) (.mul 12 (.v 10))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr412:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 6))) (.v 1)) (.mul 4 (.v 13))) (.mul 2 (.v 2))) (.mul 2 (.v 14)))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def fr414:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 9))) (.mul 3 (.v 3)))
private noncomputable def fr415:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 1))
private noncomputable def fr416:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 13) (.v 15))) (.k 0))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 15)) (.v 16)) (.k 0))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 9))) (.v 15))
private noncomputable def fr419:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 13)) (.v 15)) (.mul 2 (.v 12))) (.v 16))
private noncomputable def fr420:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 13)))
private noncomputable def fr421:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 14)))
private noncomputable def fr422:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 12) (.v 15))) (.k 0))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 14)) (.k 1))
private noncomputable def fr424:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 12) (.v 15)) (.v 16)) (.k 0))
private noncomputable def fr425:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 12)) (.v 15)) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr427:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 4)) (.mul 9 (.v 5))) (.mul 12 (.v 6))) (.mul 10 (.v 7))) (.mul 8 (.v 8))) (.mul 11 (.v 1))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr428:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 7))) (.v 1)) (.mul 4 (.v 13))) (.mul 2 (.v 2))) (.mul 2 (.v 14)))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 1))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 10))) (.mul 3 (.v 3)))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 15)) (.v 13))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 13) (.v 16))) (.k 0))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 16)) (.v 17)) (.k 0))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 13)) (.v 16)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr435:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 15)) (.v 2))
private noncomputable def fr436:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 6)) (.v 7)) (.v 9)) (.mul 7 (.v 10))) (.v 1)) (.mul 2 (.v 12)))
private noncomputable def fr437:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 3)) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.mul 4 (.v 9))) (.mul 12 (.v 10)))
private noncomputable def fr438:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 6))) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.mul 2 (.v 1))) (.v 9)) (.mul 50 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr439:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 12))) (.mul 12 (.v 6))) (.mul 10 (.v 7))) (.mul 8 (.v 8))) (.mul 11 (.v 1))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr440:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 7))) (.v 1)) (.mul 4 (.v 14))) (.mul 2 (.v 2))) (.mul 2 (.v 15)))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 6))) (.v 1))
private noncomputable def fr442:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 10))) (.mul 3 (.v 3)))
private noncomputable def fr443:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 8))) (.v 1))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 14) (.v 16))) (.k 0))
private noncomputable def fr445:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 14) (.v 16)) (.v 17)) (.k 0))
private noncomputable def fr446:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 4) (.mul 1 (.v 2))) (.v 15)) (.k 0))
private noncomputable def fr447:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 2))
private noncomputable def fr448:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 10))) (.v 16))
private noncomputable def fr449:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 14)) (.v 16)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 2)) (.v 3)) (.mul 6 (.v 4))) (.mul 9 (.v 5))) (.mul 6 (.v 6))) (.mul 3 (.v 7))) (.mul 5 (.v 8))) (.mul 86 (.v 9))) (.mul 28 (.v 11)))
private noncomputable def fr451:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 5)) (.v 6)) (.v 8)) (.mul 7 (.v 9))) (.v 1)) (.mul 2 (.v 11)))
private noncomputable def fr452:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 4 (.v 8))) (.mul 12 (.v 9)))
private noncomputable def fr453:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 5))) (.mul 3 (.v 3)))
private noncomputable def fr454:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 7))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 4)) (.mul 2 (.v 2))) (.v 8)) (.mul 2 (.v 5))) (.v 9))
private noncomputable def fr456:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 4))
private noncomputable def fr457:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 8)) (.v 10)) (.k 0))
private noncomputable def fr458:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 5)) (.mul 1 (.v 9))))
private noncomputable def fr459:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 11))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 1 (.v 5))) (.v 12)) (.k 0))
private noncomputable def fr461:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 8)) (.mul 2 (.v 11))) (.v 10))
private noncomputable def fr462:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr463:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 7))) (.v 11))
private noncomputable def fr464:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 7)) (.v 1)) (.mul 2 (.v 13))) (.v 15)) (.mul 2 (.v 2))) (.v 16))
private noncomputable def fr465:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 15)) (.v 17)) (.k 0))
private noncomputable def fr466:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 2)) (.mul 1 (.v 16))))
private noncomputable def fr467:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 13)) (.v 15)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr468:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 6))) (.v 3))
private noncomputable def fr469:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 3)))
private noncomputable def fr470:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 7)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 0))) (.mul 8 (.v 10))) (.mul 11 (.v 5))) (.mul 24 (.v 11))) (.mul 24 (.v 1))) (.mul 12 (.v 12))) (.mul 12 (.v 4))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr471:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 0))) (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 6))) (.mul 2 (.v 14)))
private noncomputable def fr472:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr473:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 2))
private noncomputable def fr474:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 5))
private noncomputable def fr475:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 15) (.mul 1 (.v 6))) (.v 14)) (.k 0))
private noncomputable def fr476:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 16)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr477:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 6))
private noncomputable def fr478:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 15))) (.k 0))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 15)) (.v 16)) (.k 0))
private noncomputable def fr480:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 15)) (.mul 2 (.v 13))) (.v 16))
private noncomputable def fr481:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 5)) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.v 14))
private noncomputable def fr482:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 11) (.v 12))) (.k 0))
private noncomputable def fr483:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 12)) (.v 15)) (.k 0))
private noncomputable def fr484:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 13)) (.mul 1 (.v 14))) (.k 2))
private noncomputable def fr485:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.v 12)) (.mul 2 (.v 10))) (.v 15))
private noncomputable def fr486:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 7))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 1) (.v 0))) (.k 0))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 5))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 7))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 6))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 5))) (.mul 3 (.v 7))) (.v 8))
private noncomputable def fr492:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 15)) (.v 5)))
private noncomputable def fr493:FQ.R:=.le (.k 0) (.sub (.neg (.k 8)) (.v 4))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr495:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 14)) (.k 1))
private noncomputable def fr496:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 12) (.v 13)) (.v 14)) (.k 4))
private noncomputable def fr498:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 13))
private noncomputable def fr499:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 12)) (.v 13)) (.mul 2 (.v 10))) (.v 14))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 11))
private noncomputable def fr501:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 0))) (.v 1))
private noncomputable def fr502:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 4))) (.mul 12 (.v 5))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 2))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr503:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 10))) (.v 6))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 13)) (.k 1))
private noncomputable def fr505:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 14) (.v 0)) (.v 15)) (.k 4))
private noncomputable def fr506:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 14)) (.v 0)) (.mul 2 (.v 12))) (.v 15))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 4))
private noncomputable def fr508:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 6))) (.mul 12 (.v 7))) (.mul 10 (.v 8))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 3))) (.mul 12 (.v 12))) (.mul 12 (.v 2))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr509:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr510:FQ.R:=.le (.k 0) (.add (.k 1) (.v 10))
private noncomputable def fr511:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 14))) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr512:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 14)) (.k 1))
private noncomputable def fr513:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 15) (.v 0)) (.v 16)) (.k 4))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.v 0)) (.mul 2 (.v 13))) (.v 16))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.v 10))) (.v 10))
private noncomputable def fr516:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 0)) (.v 1)) (.v 2))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 14))) (.v 3)) (.v 15)) (.mul 3 (.v 16))) (.v 5))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 15)) (.v 16))
private noncomputable def fr519:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 11))) (.v 15))
private noncomputable def fr520:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 9))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 2) (.v 14)) (.v 6)))
private noncomputable def fr522:FQ.R:=.le (.k 0) (.sub (.v 4) (.neg (.k 4)))
private noncomputable def fr523:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 5))
private noncomputable def fr524:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 0))
private noncomputable def fr525:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 1))) (.v 2)) (.v 3)) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 3)) (.v 4))
private noncomputable def fr527:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 2) (.v 3)) (.v 0)))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr529:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 3))
private noncomputable def fr530:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 8))) (.mul 3 (.v 1))) (.mul 6 (.v 9))) (.mul 2 (.v 10))) (.v 11)) (.mul 50 (.v 7))) (.mul 2 (.v 12)))
private noncomputable def fr531:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 8))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 7))) (.mul 12 (.v 12))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr532:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 6)) (.mul 3 (.v 7))) (.v 1))
private noncomputable def fr533:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 15)) (.k 4))
private noncomputable def fr534:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 14))) (.v 15))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr536:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 8))
private noncomputable def fr537:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 12))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr538:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 11))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 12))
private noncomputable def fr540:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 7))) (.mul 3 (.v 16)))
private noncomputable def fr541:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 16))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr542:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr543:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 17)) (.k 4))
private noncomputable def fr544:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 15))) (.v 17))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 11))) (.mul 3 (.v 12))) (.v 7))
private noncomputable def fr546:FQ.R:=.le (.k 0) (.add (.k 1) (.v 12))
private noncomputable def fr547:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 16)) (.v 14))
private noncomputable def fr548:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr549:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 4))) (.mul 8 (.v 11))) (.mul 11 (.v 12))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 2))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr550:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 16))) (.v 5)) (.v 0)) (.mul 3 (.v 17))) (.v 18))
private noncomputable def fr551:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 0)) (.v 17))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 0)) (.mul 2 (.v 15)))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 19))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 19)) (.v 14))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.v 6))
private noncomputable def fr556:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 18)) (.k 4))
private noncomputable def fr557:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 7))) (.v 0))
private noncomputable def fr558:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr559:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 7))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr560:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr561:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 15))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 16)) (.k 4))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 15))
private noncomputable def fr566:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.v 7))
private noncomputable def fr567:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 13))) (.v 14)) (.v 0)) (.mul 3 (.v 15))) (.v 16))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 0)) (.v 15))
private noncomputable def fr569:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 17))) (.v 6)) (.mul 2 (.v 10))) (.v 10))
private noncomputable def fr570:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 14) (.v 0)) (.v 16)) (.k 4))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 14)) (.v 0)) (.mul 2 (.v 12))) (.v 16))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 17))
private noncomputable def fr573:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 6))) (.mul 12 (.v 7))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 5))) (.mul 12 (.v 11))) (.mul 12 (.v 3))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr574:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 9)) (.mul 4 (.v 2))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 8))
private noncomputable def fr576:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 15)) (.mul 2 (.v 12)))
private noncomputable def fr577:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 15))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 10)) (.mul 4 (.v 2))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr579:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 16))) (.v 2)) (.v 17)) (.mul 3 (.v 14))) (.v 6))
private noncomputable def fr580:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 16)) (.v 2))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 17)) (.mul 2 (.v 13)))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 16) (.mul 1 (.v 14))) (.v 15)))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 17))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 15))) (.v 12)) (.v 16)) (.mul 3 (.v 13))) (.v 1))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 16)) (.v 13))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.k 0))
private noncomputable def fr587:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 16))
private noncomputable def fr588:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 14))) (.v 2)) (.v 15)) (.mul 3 (.v 16))) (.v 6))
private noncomputable def fr589:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 16))
private noncomputable def fr590:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 0))) (.v 1)) (.v 2)) (.mul 3 (.v 3))) (.v 4))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 0)) (.k 2))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr593:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 0)) (.v 13))
private noncomputable def fr594:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 14)) (.k 2))
private noncomputable def fr595:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 10))) (.v 0))
private noncomputable def fr596:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.v 0)) (.mul 2 (.v 12))) (.v 16))
private noncomputable def fr597:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 7))) (.mul 3 (.v 8))) (.v 10))
private noncomputable def fr598:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 11))) (.mul 12 (.v 4))) (.mul 10 (.v 5))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 8))) (.mul 24 (.v 9))) (.mul 12 (.v 10))) (.mul 12 (.v 2))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr599:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 9))) (.v 5))
private noncomputable def fr600:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 0)) (.v 14)) (.k 4))
private noncomputable def fr601:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 13)) (.v 0)) (.mul 2 (.v 12))) (.v 14))
private noncomputable def fr602:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 3))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 0)) (.v 5))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.v 6)) (.k 2))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 7))) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr606:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 14)) (.v 12))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 3))) (.v 0))
private noncomputable def fr608:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 8))) (.v 10)) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr609:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 18)) (.v 14))
private noncomputable def fr610:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 17))) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr611:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 17)) (.v 12))
private noncomputable def fr612:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 14) (.v 0)) (.v 19)) (.k 4))
private noncomputable def fr613:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 15))) (.v 16)))
private noncomputable def fr614:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 14)) (.v 0)) (.mul 2 (.v 13))) (.v 19))
private noncomputable def fr615:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 8)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 3))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 4))) (.mul 3 (.v 5)))
private noncomputable def fr617:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 7))
private noncomputable def fr618:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 11))) (.mul 8 (.v 12))) (.mul 11 (.v 3))) (.mul 24 (.v 13))) (.mul 24 (.v 6))) (.mul 12 (.v 14))) (.mul 12 (.v 2))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr619:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 3))
private noncomputable def fr620:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 0)) (.v 4))
private noncomputable def fr621:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 3))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 16)) (.k 2))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr624:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 5))) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr625:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 6))) (.v 5)) (.v 14))
private noncomputable def fr626:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 17) (.v 0)) (.v 18)) (.k 4))
private noncomputable def fr627:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 6))) (.v 0))
private noncomputable def fr628:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 17)) (.v 0)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr629:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 15))) (.v 6)) (.mul 2 (.v 10))) (.v 10))
private noncomputable def fr630:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 16) (.v 0)) (.v 17)) (.k 4))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 16)) (.v 0)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 15))
private noncomputable def fr633:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 4)) (.mul 4 (.v 10))) (.mul 3 (.v 13)))
private noncomputable def fr634:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 5))) (.mul 3 (.v 15)))
private noncomputable def fr635:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 16)) (.mul 2 (.v 12)))
private noncomputable def fr636:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr637:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 17) (.mul 1 (.v 13))) (.v 14)))
private noncomputable def fr638:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 16))
private noncomputable def fr639:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 15)) (.v 17)) (.k 4))
private noncomputable def fr640:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 15)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 15)) (.v 2))
private noncomputable def fr642:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 15) (.mul 1 (.v 13))) (.v 14)))
private noncomputable def fr643:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 5)) (.v 15))
private noncomputable def fr644:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 5)) (.k 2))
private noncomputable def fr645:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 14))
private noncomputable def fr646:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr647:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr648:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 11))
private noncomputable def fr649:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 1))) (.mul 8 (.v 14))) (.mul 11 (.v 8))) (.mul 24 (.v 15))) (.mul 24 (.v 7))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr650:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def fr651:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 19))) (.v 2)) (.v 5)) (.mul 3 (.v 9))) (.v 20))
private noncomputable def fr652:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 8))
private noncomputable def fr653:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 5)) (.v 9))
private noncomputable def fr654:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 14))) (.v 8))
private noncomputable def fr655:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr656:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr657:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 7))) (.v 11))
private noncomputable def fr658:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 16))
private noncomputable def fr659:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 20)) (.k 4))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 19) (.mul 1 (.v 9))) (.v 18)))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 17))) (.v 20))
private noncomputable def fr662:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 13))) (.mul 11 (.v 8))) (.mul 24 (.v 14))) (.mul 24 (.v 7))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr663:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 17)))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 5)) (.v 9))
private noncomputable def fr666:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 8))
private noncomputable def fr667:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 10))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr668:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 15))
private noncomputable def fr669:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 19)) (.k 4))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 16))
private noncomputable def fr671:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 9))) (.v 17)))
private noncomputable def fr672:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 16))) (.v 19))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 13))) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr674:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 6))) (.mul 3 (.v 1))) (.mul 6 (.v 7))) (.mul 2 (.v 8))) (.v 9)) (.mul 50 (.v 5))) (.mul 2 (.v 10)))
private noncomputable def fr675:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 6))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 5))) (.mul 12 (.v 10))) (.mul 12 (.v 3))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr676:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 6))) (.v 8))
private noncomputable def fr678:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 0))
private noncomputable def fr679:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.k 2))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 2))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.mul 1 (.v 0))) (.v 2)) (.k 0))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 3))
private noncomputable def fr683:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 14)) (.k 2))
private noncomputable def fr684:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 10))) (.v 14))
private noncomputable def fr685:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 16)) (.v 6))
private noncomputable def fr686:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 16)) (.mul 2 (.v 14)))
private noncomputable def fr687:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 16)) (.v 5)))
private noncomputable def fr688:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 12))) (.v 15))
private noncomputable def fr689:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 2))) (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 7))) (.mul 2 (.v 8)))
private noncomputable def fr690:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr691:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 6))
private noncomputable def fr692:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 12) (.mul 1 (.v 7))) (.v 8)))
private noncomputable def fr693:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr694:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 6)) (.k 2))
private noncomputable def fr695:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr696:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 2))) (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr697:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.v 8))
private noncomputable def fr698:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 1)) (.v 6)) (.v 2)) (.v 7)) (.v 9)) (.mul 7 (.v 10))) (.v 15)) (.mul 2 (.v 12)))
private noncomputable def fr699:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 12)) (.v 13)) (.k 4))
private noncomputable def fr700:FQ.R:=.le (.k 0) (.sub (.neg (.v 1)) (.k 2))
private noncomputable def fr701:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 7))) (.v 12))
private noncomputable def fr702:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.v 12)) (.mul 2 (.v 10))) (.v 13))
private noncomputable def fr703:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private noncomputable def fr704:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 13)) (.mul 2 (.v 12)))
private noncomputable def fr705:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 9))) (.v 13))
private noncomputable def fr706:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 12) (.v 15)) (.v 1)))
private noncomputable def fr707:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 15)))
private noncomputable def fr708:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 15)) (.k 1))
private noncomputable def fr709:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 12) (.v 16)) (.v 1)))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 12)) (.v 13)) (.k 0))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 0))
private noncomputable def fr712:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 0))
private noncomputable def fr713:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 11)) (.v 14)) (.mul 2 (.v 10)))
private noncomputable def fr714:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 2))) (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr715:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 11))) (.mul 3 (.v 16)))
private noncomputable def fr716:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 17)) (.mul 2 (.v 13)))
private noncomputable def fr717:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 17)) (.v 5)))
private noncomputable def fr718:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 14))) (.v 15)))
private noncomputable def fr719:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 6)))
private noncomputable def fr720:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr721:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 6))) (.mul 3 (.v 7))) (.mul 6 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.mul 50 (.v 3))) (.mul 2 (.v 11)))
private noncomputable def fr722:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 12))) (.mul 12 (.v 6))) (.mul 10 (.v 7))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 3))) (.mul 12 (.v 11))) (.mul 12 (.v 2))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr723:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 6))) (.v 9))
private noncomputable def fr724:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 3))) (.mul 3 (.v 14)))
private noncomputable def fr725:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 13))) (.v 5)) (.mul 2 (.v 9))) (.v 9))
private noncomputable def fr726:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 11))) (.mul 3 (.v 14)))
private noncomputable def fr727:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 9)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr728:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 14)) (.v 12))
private noncomputable def fr729:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 16)) (.mul 1 (.v 17))) (.k 2))
private noncomputable def fr730:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 5)))
private noncomputable def fr731:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 12))
private noncomputable def fr732:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr733:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 14)) (.v 11))
private noncomputable def fr734:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 11) (.v 15)) (.v 16)) (.k 4))
private noncomputable def fr735:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 14) (.mul 1 (.v 12))) (.v 13)))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 15))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 11)) (.v 15)) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr738:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 6)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 9))) (.mul 8 (.v 10))) (.mul 11 (.v 3))) (.mul 24 (.v 11))) (.mul 24 (.v 12))) (.mul 12 (.v 13))) (.mul 12 (.v 2))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr739:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 3))
private noncomputable def fr740:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 12))) (.mul 3 (.v 5)))
private noncomputable def fr741:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 0)) (.v 4))
private noncomputable def fr742:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 10)))
private noncomputable def fr743:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 12))) (.v 9))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.v 0)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr745:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 8))) (.mul 3 (.v 9)))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 11))
private noncomputable def fr747:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 4))) (.mul 8 (.v 14))) (.mul 11 (.v 7))) (.mul 24 (.v 15))) (.mul 24 (.v 10))) (.mul 12 (.v 16))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr748:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 7))
private noncomputable def fr749:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 0)) (.v 8))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 0)) (.mul 2 (.v 17)))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 14)))
private noncomputable def fr752:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr753:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 9)) (.v 16))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 17))) (.v 18))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 9)) (.mul 2 (.v 12))) (.v 12))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 2 (.v 12))) (.v 5)) (.v 13))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 16)) (.mul 2 (.v 13)))
private noncomputable def fr758:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 10))) (.v 13))
private noncomputable def fr759:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 5))) (.mul 12 (.v 6))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 10))) (.mul 12 (.v 11))) (.mul 12 (.v 3))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr760:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 16)) (.v 17)) (.k 4))
private noncomputable def fr762:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 10))) (.v 16))
private noncomputable def fr763:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 16)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 16))) (.v 3)) (.v 17)) (.mul 3 (.v 14))) (.v 5))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 17)) (.v 14))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 11))) (.v 17))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 18))) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr768:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 18)) (.v 12))
private noncomputable def fr769:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 17) (.mul 1 (.v 15))) (.v 16)))
private noncomputable def fr770:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 0)) (.v 16))
private noncomputable def fr771:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 17)) (.k 2))
private noncomputable def fr772:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 18))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr773:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 18)) (.v 14))
private noncomputable def fr774:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 19)) (.k 4))
private noncomputable def fr775:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr776:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 13))
private noncomputable def fr777:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 8)) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr778:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 16)) (.v 13))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 0)) (.v 18)) (.k 4))
private noncomputable def fr780:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 13)) (.v 0)) (.mul 2 (.v 12))) (.v 18))
private noncomputable def fr781:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 3)) (.k 2))
private noncomputable def fr782:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 1))
private noncomputable def fr783:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 0))) (.v 3))
private noncomputable def fr784:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 5))
private noncomputable def fr785:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 14)) (.mul 2 (.v 12)))
private noncomputable def fr786:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 9))) (.v 14))
private noncomputable def fr787:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 7)))
private noncomputable def fr788:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 13))
private noncomputable def fr789:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 7)))
private noncomputable def fr790:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 13) (.v 14)) (.v 15)) (.k 4))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 9))) (.v 14))
private noncomputable def fr792:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 13)) (.v 14)) (.mul 2 (.v 12))) (.v 15))
private noncomputable def fr793:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 4)))
private noncomputable def fr794:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 7))) (.v 13))
private noncomputable def fr795:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 13)) (.k 2))
private noncomputable def fr796:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 13)) (.v 14)) (.k 0))
private noncomputable def fr797:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 13)) (.mul 2 (.v 12))) (.v 14))
private noncomputable def fr798:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 14)) (.v 5)))
private noncomputable def fr799:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 9)) (.v 6))
private noncomputable def fr800:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 7)) (.k 1))
private noncomputable def fr801:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 9)) (.v 5)))
private noncomputable def fr802:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 6))) (.mul 3 (.v 7)))
private noncomputable def fr803:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 1)) (.mul 20 (.v 8))) (.mul 3 (.v 2))) (.mul 6 (.v 9))) (.mul 2 (.v 5))) (.v 10)) (.mul 50 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr804:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 13))) (.mul 12 (.v 8))) (.mul 10 (.v 2))) (.mul 8 (.v 9))) (.mul 11 (.v 5))) (.mul 24 (.v 10))) (.mul 24 (.v 11))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr805:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 8))) (.v 5))
private noncomputable def fr806:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 11))) (.mul 3 (.v 7)))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr808:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 15)) (.v 16)) (.k 4))
private noncomputable def fr809:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 15)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr810:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 11)) (.v 12)) (.mul 2 (.v 10)))
private noncomputable def fr811:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 2))
private noncomputable def fr812:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr813:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 2))) (.mul 8 (.v 11))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 13))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr814:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 7))
private noncomputable def fr815:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 16)) (.mul 2 (.v 15)))
private noncomputable def fr816:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 9))) (.v 13)) (.v 10))
private noncomputable def fr817:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 12)))
private noncomputable def fr818:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 16)) (.v 0)) (.mul 2 (.v 15))) (.v 17))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 5))
private noncomputable def fr820:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.v 9)) (.v 12)) (.mul 2 (.v 18)))
private noncomputable def fr821:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.mul 2 (.v 11)))
private noncomputable def fr822:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 20)) (.k 4))
private noncomputable def fr823:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 16) (.mul 1 (.v 18))) (.v 17)) (.k 0))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 15))) (.v 20))
private noncomputable def fr825:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 1)) (.mul 20 (.v 7))) (.mul 3 (.v 2))) (.mul 6 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.mul 50 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr826:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 13))) (.mul 12 (.v 7))) (.mul 10 (.v 2))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 11))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr827:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 7))) (.v 9))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 17))) (.v 13)) (.v 9)) (.mul 2 (.v 18)))
private noncomputable def fr829:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 1 (.v 18))) (.v 17)) (.k 0))
private noncomputable def fr830:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 2))) (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 2 (.v 14)))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 5)) (.mul 1 (.v 16))))
private noncomputable def fr834:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 15)) (.v 18)) (.k 4))
private noncomputable def fr835:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 15)) (.mul 2 (.v 13))) (.v 18))
private noncomputable def fr836:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 8)) (.mul 2 (.v 3))) (.v 13)) (.mul 2 (.v 14))) (.v 15))
private noncomputable def fr837:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 17)) (.v 3))
private noncomputable def fr838:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 13)) (.v 18)) (.k 4))
private noncomputable def fr839:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 13)) (.mul 2 (.v 12))) (.v 18))
private noncomputable def fr840:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr841:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 7)) (.v 10)) (.mul 2 (.v 6)))
private noncomputable def fr842:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 2 (.v 9)))
private noncomputable def fr843:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 15)) (.v 17)) (.k 4))
private noncomputable def fr844:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.mul 1 (.v 6))) (.v 16)) (.k 0))
private noncomputable def fr845:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 12))) (.v 15))
private noncomputable def fr846:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 15)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr847:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 15))) (.v 6)) (.v 9)) (.mul 2 (.v 16)))
private noncomputable def fr848:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.mul 1 (.v 16))) (.v 15)) (.k 0))
private noncomputable def fr849:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 9)) (.mul 2 (.v 3))) (.v 14)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr850:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 17))) (.v 6)) (.v 9)) (.mul 2 (.v 15)))
private noncomputable def fr851:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.mul 1 (.v 15))) (.v 17)) (.k 0))
private noncomputable def fr852:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 11))) (.v 14))
private noncomputable def fr853:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.mul 1 (.v 1))) (.v 2)) (.k 0))
private noncomputable def fr854:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.k 1))
private noncomputable def fr855:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 7)) (.mul 6 (.v 8))) (.mul 9 (.v 2))) (.mul 6 (.v 9))) (.mul 3 (.v 10))) (.mul 5 (.v 11))) (.mul 86 (.v 12))) (.mul 28 (.v 14)))
private noncomputable def fr856:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 7)) (.v 10)) (.mul 2 (.v 17)))
private noncomputable def fr857:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 1 (.v 17))) (.v 16)) (.k 0))
private noncomputable def fr858:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 1)) (.mul 4 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 4 (.v 11))) (.mul 12 (.v 12)))
private noncomputable def fr859:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 3))) (.mul 2 (.v 6))) (.mul 2 (.v 15)))
private noncomputable def fr860:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 17)) (.mul 2 (.v 14)))
private noncomputable def fr861:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 12))) (.v 16)) (.k 1))
private noncomputable def fr862:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 6)) (.v 3))
private noncomputable def fr863:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 17)) (.v 6))
private noncomputable def fr864:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 12)) (.v 14)) (.mul 2 (.v 11)))
private noncomputable def fr865:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 14))
private noncomputable def fr866:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 15)) (.v 3))
private noncomputable def fr867:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 16)) (.v 17)) (.k 0))
private noncomputable def fr868:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 11))) (.v 16))
private noncomputable def fr869:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 16)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr870:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 2))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 13))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr871:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 16)) (.v 7))
private noncomputable def fr872:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 17))) (.v 8)) (.v 11)) (.mul 2 (.v 7)))
private noncomputable def fr873:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 1 (.v 7))) (.v 17)) (.k 0))
private noncomputable def fr874:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 13))) (.v 16))
private noncomputable def fr875:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 15))) (.v 12)) (.v 8)) (.mul 2 (.v 16)))
private noncomputable def fr876:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 17)) (.k 4))
private noncomputable def fr877:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 14)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr878:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 5)))
private noncomputable def fr879:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 6))) (.v 3))
private noncomputable def fr880:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 3)) (.mul 2 (.v 4))) (.v 7)) (.mul 2 (.v 0))) (.v 8))
private noncomputable def fr881:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 0)) (.mul 1 (.v 8))))
private noncomputable def fr882:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 7)) (.v 10)) (.k 4))
private noncomputable def fr883:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 5))
private noncomputable def fr884:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 7)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr885:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 17)) (.v 3))
private noncomputable def fr886:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 4))) (.mul 8 (.v 11))) (.mul 11 (.v 12))) (.mul 24 (.v 13))) (.mul 24 (.v 14))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr887:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 0)) (.v 8))
private noncomputable def fr888:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.v 9)) (.v 12)) (.mul 2 (.v 8)))
private noncomputable def fr889:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 14))) (.v 4))
private noncomputable def fr890:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 1 (.v 8))) (.v 17)) (.k 0))
private noncomputable def fr891:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 16))) (.v 18))
private noncomputable def fr892:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 4))) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr893:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 6) (.v 0)) (.v 7)) (.k 4))
private noncomputable def fr894:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.v 0)) (.mul 2 (.v 5))) (.v 7))
private noncomputable def fr895:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 9))
private noncomputable def fr896:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 4))) (.mul 8 (.v 13))) (.mul 11 (.v 14))) (.mul 24 (.v 15))) (.mul 24 (.v 8))) (.mul 12 (.v 16))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr897:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 14))
private noncomputable def fr898:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 0)) (.v 10))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.v 11)) (.v 14)) (.mul 2 (.v 10)))
private noncomputable def fr900:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.mul 2 (.v 13)))
private noncomputable def fr901:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 19))) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr902:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 19)) (.v 16))
private noncomputable def fr903:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 1 (.v 10))) (.v 18)) (.k 0))
private noncomputable def fr904:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 8))) (.v 0))
private noncomputable def fr905:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 17))) (.v 20))
private noncomputable def fr906:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 18))) (.v 4)) (.mul 2 (.v 14))) (.v 14))
private noncomputable def fr907:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 16))) (.v 19))
private noncomputable def fr908:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr909:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 18)) (.k 4))
private noncomputable def fr910:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 14)) (.mul 2 (.v 13))) (.v 18))
private noncomputable def fr911:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 15)) (.k 0))
private noncomputable def fr912:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 12))) (.mul 3 (.v 1))) (.mul 6 (.v 8))) (.mul 2 (.v 9))) (.v 13)) (.mul 50 (.v 7))) (.mul 2 (.v 14)))
private noncomputable def fr913:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 15))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr914:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 12))) (.v 9))
private noncomputable def fr915:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 10))) (.v 17))
private noncomputable def fr916:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 15)) (.mul 4 (.v 7))) (.mul 3 (.v 18)))
private noncomputable def fr917:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 18))) (.mul 4 (.v 7))) (.v 11))
private noncomputable def fr918:FQ.R:=.le (.k 0) (.neg (.v 18))
private noncomputable def fr919:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 19)) (.k 0))
private noncomputable def fr920:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 10)) (.mul 1 (.v 17))))
private noncomputable def fr921:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 7)) (.v 8)) (.v 2)) (.v 9))
private noncomputable def fr922:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 14))) (.mul 24 (.v 10))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr923:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 8)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 9))) (.v 17))
private noncomputable def fr924:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 10))) (.mul 3 (.v 18)))
private noncomputable def fr925:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 18))) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr926:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 18)) (.v 15))
private noncomputable def fr927:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 9)) (.mul 1 (.v 17))))
private noncomputable def fr928:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 9))) (.mul 3 (.v 1))) (.mul 6 (.v 10))) (.mul 2 (.v 11))) (.v 12)) (.mul 50 (.v 7))) (.mul 2 (.v 13)))
private noncomputable def fr929:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 7))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr930:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr931:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 14)) (.mul 6 (.v 9))) (.mul 9 (.v 1))) (.mul 6 (.v 10))) (.mul 3 (.v 11))) (.mul 5 (.v 12))) (.mul 86 (.v 7))) (.mul 28 (.v 15)))
private noncomputable def fr932:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 7))) (.mul 3 (.v 16)))
private noncomputable def fr933:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 17)) (.k 0))
private noncomputable def fr934:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 1))) (.mul 8 (.v 14))) (.mul 11 (.v 7))) (.mul 24 (.v 15))) (.mul 24 (.v 10))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr935:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 10))) (.mul 3 (.v 9)))
private noncomputable def fr936:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 7)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 8))) (.v 18))
private noncomputable def fr937:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 5)) (.mul 2 (.v 17)))
private noncomputable def fr938:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 14))) (.v 7))
private noncomputable def fr939:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr940:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 9)) (.v 16))
private noncomputable def fr941:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 8)) (.mul 1 (.v 18))) (.k 2))
private noncomputable def fr942:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 17))) (.v 19))
private noncomputable def fr943:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr944:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 8)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 9))) (.v 17))
private noncomputable def fr945:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 18)) (.v 7)) (.v 10))
private noncomputable def fr946:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 13)))
private noncomputable def fr947:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 7))) (.v 18))
private noncomputable def fr948:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 9)) (.mul 1 (.v 17))) (.k 2))
private noncomputable def fr949:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 12)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 17))) (.v 18))
private noncomputable def fr950:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 17)) (.mul 1 (.v 18))) (.k 2))
private noncomputable def fr951:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr952:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr953:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 8)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 9))) (.v 18))
private noncomputable def fr954:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 5)) (.mul 2 (.v 16)))
private noncomputable def fr955:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 14)) (.v 17)) (.v 7)) (.k 2))
private noncomputable def fr956:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 7))) (.v 17))
private noncomputable def fr957:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 9)) (.mul 1 (.v 18))) (.k 2))
private noncomputable def fr958:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.mul 3 (.v 8)))
private noncomputable def fr959:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 9))
private noncomputable def fr960:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 10))) (.mul 3 (.v 1))) (.mul 6 (.v 11))) (.mul 2 (.v 6))) (.v 12)) (.mul 50 (.v 5))) (.mul 2 (.v 13)))
private noncomputable def fr961:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 5))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr962:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 10))) (.v 6))
private noncomputable def fr963:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 14)) (.mul 6 (.v 10))) (.mul 9 (.v 1))) (.mul 6 (.v 11))) (.mul 3 (.v 6))) (.mul 5 (.v 12))) (.mul 86 (.v 5))) (.mul 28 (.v 15)))
private noncomputable def fr964:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 6)) (.mul 2 (.v 2))) (.v 16)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr965:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 8)) (.v 12)) (.v 9)) (.v 5)))
private noncomputable def fr966:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 16)) (.k 2))
private noncomputable def fr967:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 8)) (.v 13))
private noncomputable def fr968:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 7)) (.mul 1 (.v 17))) (.k 2))
private noncomputable def fr969:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 11)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr970:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 7))) (.mul 3 (.v 18)))
private noncomputable def fr971:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 18))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr972:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 16)) (.mul 1 (.v 17))))
private noncomputable def fr973:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 8)) (.v 7)) (.v 18))
private noncomputable def fr974:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 18)) (.v 13))
private noncomputable def fr975:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 6)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 9))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 3))) (.mul 12 (.v 13))) (.mul 12 (.v 2))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr976:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 9))) (.v 11)) (.mul 4 (.v 15))) (.mul 2 (.v 5))) (.mul 2 (.v 16)))
private noncomputable def fr977:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 11))
private noncomputable def fr978:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 3))) (.mul 3 (.v 17)))
private noncomputable def fr979:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 15)) (.v 0)) (.mul 2 (.v 14)))
private noncomputable def fr980:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 6) (.mul 2 (.v 3))) (.v 17)) (.v 12)) (.v 4)) (.v 3)) (.k 2))
private noncomputable def fr981:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 15) (.v 0)) (.v 18)) (.k 0))
private noncomputable def fr982:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 15)) (.v 0)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr983:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.mul 4 (.v 2))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr984:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 9))
private noncomputable def fr985:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr986:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr987:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 6))
private noncomputable def fr988:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 1))) (.mul 6 (.v 5))) (.mul 3 (.v 6))) (.mul 5 (.v 13))) (.mul 86 (.v 7))) (.mul 28 (.v 15)))
private noncomputable def fr989:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 6)) (.mul 2 (.v 2))) (.v 17)) (.mul 2 (.v 8))) (.v 18))
private noncomputable def fr990:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 13)) (.v 9)) (.v 7)))
private noncomputable def fr991:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 17)) (.k 2))
private noncomputable def fr992:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 14))
private noncomputable def fr993:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 8)) (.mul 1 (.v 18))))
private noncomputable def fr994:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 5))) (.mul 4 (.v 13))) (.mul 12 (.v 7)))
private noncomputable def fr995:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 3)) (.mul 2 (.v 4))) (.v 0)) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr996:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 2) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr997:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 0)) (.k 2))
private noncomputable def fr998:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 9))) (.mul 4 (.v 8))) (.v 7))
private noncomputable def fr999:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.k 1))
private noncomputable def fr1000:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 5)) (.mul 1 (.v 6))))
private noncomputable def fr1001:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 10)) (.mul 4 (.v 2))) (.mul 2 (.v 6))) (.mul 2 (.v 14)))
private noncomputable def fr1002:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 10))
private noncomputable def fr1003:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 9)) (.v 4))
private noncomputable def fr1004:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 7)) (.k 2))
private noncomputable def fr1005:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 12)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr1006:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 9)) (.mul 6 (.v 10))) (.mul 9 (.v 1))) (.mul 6 (.v 11))) (.mul 3 (.v 12))) (.mul 5 (.v 13))) (.mul 86 (.v 7))) (.mul 28 (.v 15)))
private noncomputable def fr1007:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 5)) (.v 8))
private noncomputable def fr1008:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 17)) (.v 7)) (.v 18))
private noncomputable def fr1009:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 18))) (.mul 4 (.v 7))) (.v 17))
private noncomputable def fr1010:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 13))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1011:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 11)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr1012:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 11))
private noncomputable def fr1013:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 5)) (.v 7))
private noncomputable def fr1014:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 5)) (.mul 2 (.v 15)))
private noncomputable def fr1015:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 17)) (.v 13)) (.v 18))
private noncomputable def fr1016:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 18))) (.mul 4 (.v 13))) (.v 17))
private noncomputable def fr1017:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 13))) (.v 18)) (.v 14))
private noncomputable def fr1018:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 2))
private noncomputable def fr1019:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.mul 2 (.v 10)))
private noncomputable def fr1020:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.k 0))
private noncomputable def fr1021:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 11)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr1022:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 13))) (.v 18)) (.v 12)) (.v 17)) (.v 13)) (.k 2))
private noncomputable def fr1023:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 7)) (.mul 1 (.v 16))))
private noncomputable def fr1024:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.v 0)) (.k 2))
private noncomputable def fr1025:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.k 0))
private noncomputable def fr1026:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 5))
private noncomputable def fr1027:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 7))) (.v 1)) (.mul 4 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def fr1028:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 10))) (.v 1))
private noncomputable def fr1029:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 11)) (.v 2))
private noncomputable def fr1030:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 3) (.v 7)) (.v 5)) (.v 4)) (.k 0)) (.k 2))
private noncomputable def fr1031:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.k 0))
private noncomputable def fr1032:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 8) (.v 11)) (.v 0)))
private noncomputable def fr1033:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.mul 2 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 8 (.v 4))) (.mul 2 (.v 10))) (.v 5))
private noncomputable def fr1034:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 11)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 3))) (.mul 24 (.v 14))) (.mul 24 (.v 8))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1035:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 3))
private noncomputable def fr1036:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 0)) (.v 4))
private noncomputable def fr1037:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 11) (.mul 2 (.v 8))) (.v 5)) (.v 14)) (.v 10)) (.v 8)) (.k 2))
private noncomputable def fr1038:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr1039:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 5))) (.mul 4 (.v 8))) (.v 10))
private noncomputable def fr1040:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.k 0))
private noncomputable def fr1041:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 9) (.v 0)) (.v 17)) (.k 4))
private noncomputable def fr1042:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 9)) (.v 0)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr1043:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.sub (.sub (.v 18) (.v 1)) (.v 17)) (.v 13)) (.k 0)))
private noncomputable def fr1044:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 7))) (.mul 3 (.v 15)))
private noncomputable def fr1045:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 5)) (.mul 2 (.v 14)))
private noncomputable def fr1046:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 15)) (.v 11)) (.v 16)) (.v 7)) (.k 2))
private noncomputable def fr1047:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 15))) (.mul 4 (.v 7))) (.v 16))
private noncomputable def fr1048:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 18)) (.v 12)) (.v 8)) (.v 7)))
private noncomputable def fr1049:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 6)) (.mul 20 (.v 7))) (.mul 3 (.v 8))) (.mul 6 (.v 9))) (.mul 2 (.v 1))) (.v 10)) (.mul 50 (.v 4))) (.mul 2 (.v 11)))
private noncomputable def fr1050:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 6)) (.mul 9 (.v 12))) (.mul 12 (.v 7))) (.mul 10 (.v 8))) (.mul 8 (.v 9))) (.mul 11 (.v 1))) (.mul 24 (.v 10))) (.mul 24 (.v 4))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1051:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 7))) (.v 1))
private noncomputable def fr1052:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 6)) (.v 12)) (.mul 6 (.v 7))) (.mul 9 (.v 8))) (.mul 6 (.v 9))) (.mul 3 (.v 1))) (.mul 5 (.v 10))) (.mul 86 (.v 4))) (.mul 28 (.v 13)))
private noncomputable def fr1053:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 8)) (.v 1)) (.mul 2 (.v 14))) (.v 15)) (.mul 2 (.v 2))) (.v 16))
private noncomputable def fr1054:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 6) (.mul 2 (.v 4))) (.v 3)) (.v 10)) (.v 5)) (.v 4)))
private noncomputable def fr1055:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.v 15)) (.k 2))
private noncomputable def fr1056:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 9)))
private noncomputable def fr1057:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.mul 2 (.v 4))) (.v 3)) (.v 11))
private noncomputable def fr1058:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 4))) (.v 15))
private noncomputable def fr1059:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 2)) (.v 6)) (.v 4)) (.v 3)))
private noncomputable def fr1060:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.mul 2 (.v 7)))
private noncomputable def fr1061:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.k 1))
private noncomputable def fr1062:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 12))) (.mul 11 (.v 13))) (.mul 24 (.v 14))) (.mul 24 (.v 7))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1063:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 1))) (.v 13)) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 17)))
private noncomputable def fr1064:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 13))
private noncomputable def fr1065:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 13))
private noncomputable def fr1066:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 18)) (.v 14)) (.v 8)) (.v 7)))
private noncomputable def fr1067:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 18)) (.v 15))
private noncomputable def fr1068:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 0))
private noncomputable def fr1069:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 17))
private noncomputable def fr1070:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 18)))
private noncomputable def fr1071:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 7))
private noncomputable def fr1072:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 19)) (.v 2))
private noncomputable def fr1073:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 9)) (.v 15)) (.v 11)) (.v 10)))
private noncomputable def fr1074:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 2))
private noncomputable def fr1075:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 20)) (.k 0))
private noncomputable def fr1076:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 18))
private noncomputable def fr1077:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 8 (.v 11))) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr1078:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 12))
private noncomputable def fr1079:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 15))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 16))) (.mul 24 (.v 10))) (.mul 12 (.v 17))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1080:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 9)) (.mul 4 (.v 2))) (.mul 2 (.v 11))) (.mul 2 (.v 19)))
private noncomputable def fr1081:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 15))) (.v 9))
private noncomputable def fr1082:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 9))
private noncomputable def fr1083:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 5)) (.v 11))
private noncomputable def fr1084:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 5)) (.mul 2 (.v 18)))
private noncomputable def fr1085:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 13)) (.v 16)) (.v 12)) (.v 10)))
private noncomputable def fr1086:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 13))) (.mul 4 (.v 10))) (.v 12))
private noncomputable def fr1087:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 10))) (.v 13)) (.v 17))
private noncomputable def fr1088:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 2) (.v 5)) (.v 7)))
private noncomputable def fr1089:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 19))
private noncomputable def fr1090:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 4 (.v 7))) (.mul 8 (.v 8))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1091:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 9))
private noncomputable def fr1092:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 11)) (.mul 20 (.v 12))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 13)) (.mul 50 (.v 6))) (.mul 2 (.v 14)))
private noncomputable def fr1093:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 11)) (.mul 9 (.v 15))) (.mul 12 (.v 12))) (.mul 10 (.v 3))) (.mul 8 (.v 4))) (.mul 11 (.v 5))) (.mul 24 (.v 13))) (.mul 24 (.v 6))) (.mul 12 (.v 14))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1094:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 15) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 17)))
private noncomputable def fr1095:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr1096:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def fr1097:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 11) (.mul 2 (.v 6))) (.v 10)) (.v 13)) (.v 9)) (.v 6)))
private noncomputable def fr1098:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 10))) (.mul 4 (.v 6))) (.v 9))
private noncomputable def fr1099:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 2 (.v 6))) (.v 10)) (.v 14))
private noncomputable def fr1100:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.k 0))
private noncomputable def fr1101:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 7) (.v 0)) (.v 18)) (.k 4))
private noncomputable def fr1102:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.v 0)) (.mul 2 (.v 16))) (.v 18))
private noncomputable def fr1103:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 12)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr1104:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 11)) (.v 8)) (.v 2)) (.v 9))
private noncomputable def fr1105:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 13))
private noncomputable def fr1106:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 14))) (.mul 3 (.v 1))) (.mul 6 (.v 11))) (.mul 2 (.v 8))) (.v 15)) (.mul 50 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr1107:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 17))) (.mul 12 (.v 14))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 8))) (.mul 24 (.v 15))) (.mul 24 (.v 7))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1108:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 17) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 19)))
private noncomputable def fr1109:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 17)) (.mul 2 (.v 14))) (.v 8))
private noncomputable def fr1110:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 17)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr1111:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 8))
private noncomputable def fr1112:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 9) (.v 12))) (.k 0))
private noncomputable def fr1113:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 7))) (.v 13))
private noncomputable def fr1114:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 12) (.mul 1 (.v 9))) (.v 19)))
private noncomputable def fr1115:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 5)) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fr1116:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 11))) (.mul 24 (.v 12))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1117:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 6)) (.mul 2 (.v 2))) (.v 15)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr1118:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 5)) (.v 6))
private noncomputable def fr1119:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 15)) (.k 2))
private noncomputable def fr1120:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 7) (.v 8))) (.k 0))
private noncomputable def fr1121:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 17))) (.v 9)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr1122:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 15)) (.v 18)) (.k 0))
private noncomputable def fr1123:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 7))) (.v 17)) (.k 0))
private noncomputable def fr1124:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 12))) (.v 15))
private noncomputable def fr1125:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 15)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr1126:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 15))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 8))) (.mul 24 (.v 16))) (.mul 24 (.v 7))) (.mul 12 (.v 17))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1127:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 15))) (.v 8))
private noncomputable def fr1128:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 8)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 9))) (.v 19))
private noncomputable def fr1129:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 20))) (.v 14)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1130:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 9)) (.mul 1 (.v 19))) (.k 2))
private noncomputable def fr1131:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 12) (.mul 1 (.v 9))) (.v 20)) (.k 0))
private noncomputable def fr1132:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 5))
private noncomputable def fr1133:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 9))) (.mul 3 (.v 1))) (.mul 6 (.v 10))) (.mul 2 (.v 6))) (.v 11)) (.mul 50 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr1134:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 10))) (.mul 11 (.v 6))) (.mul 24 (.v 11))) (.mul 24 (.v 5))) (.mul 12 (.v 12))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1135:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 13) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr1136:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 9))) (.v 6))
private noncomputable def fr1137:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 6)) (.mul 2 (.v 2))) (.v 16)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1138:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 5))) (.mul 3 (.v 8)))
private noncomputable def fr1139:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 7) (.v 18))) (.k 0))
private noncomputable def fr1140:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 10)))
private noncomputable def fr1141:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 7)) (.mul 1 (.v 17))))
private noncomputable def fr1142:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 7))) (.v 15)))
private noncomputable def fr1143:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 12))) (.mul 24 (.v 13))) (.mul 24 (.v 14))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1144:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 14))) (.v 18)) (.v 13)) (.v 17)) (.v 14)) (.k 2))
private noncomputable def fr1145:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 17)) (.v 14)) (.v 18))
private noncomputable def fr1146:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 9)) (.v 12)) (.mul 2 (.v 8)))
private noncomputable def fr1147:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 18))) (.mul 4 (.v 14))) (.v 17))
private noncomputable def fr1148:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 1 (.v 8))) (.v 19)) (.k 0))
private noncomputable def fr1149:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 16))) (.v 20))
private noncomputable def fr1150:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 6))) (.v 0)) (.mul 4 (.v 7))) (.mul 2 (.v 1))) (.mul 2 (.v 8)))
private noncomputable def fr1151:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 9))) (.v 0))
private noncomputable def fr1152:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 6)) (.v 0)) (.mul 2 (.v 7))) (.v 10)) (.mul 2 (.v 1))) (.v 11))
private noncomputable def fr1153:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 2) (.v 6)) (.v 4)) (.v 3)) (.k 0)) (.k 2))
private noncomputable def fr1154:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.v 10)) (.k 2))
private noncomputable def fr1155:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 1)) (.mul 1 (.v 11))))
private noncomputable def fr1156:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 10)) (.v 7))
private noncomputable def fr1157:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 1) (.v 10))) (.k 0))
private noncomputable def fr1158:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 6))) (.v 3)) (.mul 4 (.v 9))) (.mul 2 (.v 4))) (.mul 2 (.v 17)))
private noncomputable def fr1159:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 9) (.v 0)) (.v 18)) (.k 4))
private noncomputable def fr1160:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 9)) (.v 0)) (.mul 2 (.v 16))) (.v 18))
private noncomputable def fr1161:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.sub (.sub (.v 18) (.v 1)) (.v 17)) (.v 14)) (.k 0)))
private noncomputable def fr1162:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 17)) (.v 12)) (.v 16)) (.v 7)) (.k 2))
private noncomputable def fr1163:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 14)) (.v 11)) (.mul 2 (.v 19)))
private noncomputable def fr1164:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 17))) (.mul 4 (.v 7))) (.v 16))
private noncomputable def fr1165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 19))) (.v 18)) (.k 0))
private noncomputable def fr1166:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 15))) (.v 20))
private noncomputable def fr1167:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 7)) (.mul 20 (.v 8))) (.mul 3 (.v 9))) (.mul 6 (.v 10))) (.mul 2 (.v 1))) (.v 11)) (.mul 50 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr1168:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 7)) (.mul 9 (.v 13))) (.mul 12 (.v 8))) (.mul 10 (.v 9))) (.mul 8 (.v 10))) (.mul 11 (.v 1))) (.mul 24 (.v 11))) (.mul 24 (.v 5))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1169:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 8))) (.v 1))
private noncomputable def fr1170:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 7)) (.v 13)) (.mul 6 (.v 8))) (.mul 9 (.v 9))) (.mul 6 (.v 10))) (.mul 3 (.v 1))) (.mul 5 (.v 11))) (.mul 86 (.v 5))) (.mul 28 (.v 14)))
private noncomputable def fr1171:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 9)) (.v 1)) (.mul 2 (.v 15))) (.v 16)) (.mul 2 (.v 2))) (.v 17))
private noncomputable def fr1172:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 7) (.mul 2 (.v 5))) (.v 3)) (.v 11)) (.v 6)) (.v 5)))
private noncomputable def fr1173:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 4))) (.k 0))
private noncomputable def fr1174:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 10)))
private noncomputable def fr1175:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 5))) (.v 3)) (.v 12))
private noncomputable def fr1176:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 2)) (.mul 1 (.v 17))))
private noncomputable def fr1177:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 5))) (.v 16))
private noncomputable def fr1178:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 6) (.mul 2 (.v 4))) (.v 2)) (.v 7)) (.v 5)) (.v 4)))
private noncomputable def fr1179:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 1) (.v 3))) (.k 0))
private noncomputable def fr1180:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.mul 2 (.v 8)))
private noncomputable def fr1181:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr1182:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 6)) (.mul 2 (.v 2))) (.v 17)) (.mul 2 (.v 7))) (.v 18))
private noncomputable def fr1183:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 6))
private noncomputable def fr1184:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 17)) (.mul 2 (.v 15)))
private noncomputable def fr1185:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 7) (.v 19))) (.k 0))
private noncomputable def fr1186:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 7)) (.mul 1 (.v 18))))
private noncomputable def fr1187:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 19) (.mul 1 (.v 7))) (.v 16)))
private noncomputable def fr1188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 12)) (.mul 20 (.v 13))) (.mul 3 (.v 3))) (.mul 6 (.v 4))) (.mul 2 (.v 5))) (.v 14)) (.mul 50 (.v 6))) (.mul 2 (.v 15)))
private noncomputable def fr1189:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 12)) (.mul 9 (.v 16))) (.mul 12 (.v 13))) (.mul 10 (.v 3))) (.mul 8 (.v 4))) (.mul 11 (.v 5))) (.mul 24 (.v 14))) (.mul 24 (.v 6))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1190:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 16) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 18)))
private noncomputable def fr1191:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 16)) (.mul 2 (.v 13))) (.v 5))
private noncomputable def fr1192:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 12) (.mul 2 (.v 6))) (.v 10)) (.v 14)) (.v 9)) (.v 6)))
private noncomputable def fr1193:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 8) (.v 11))) (.k 0))
private noncomputable def fr1194:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 12) (.mul 2 (.v 6))) (.v 10)) (.v 15))
private noncomputable def fr1195:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 7) (.v 0)) (.v 19)) (.k 4))
private noncomputable def fr1196:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.v 0)) (.mul 2 (.v 17))) (.v 19))
private noncomputable def fr1197:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 10))) (.mul 3 (.v 1))) (.mul 6 (.v 11))) (.mul 2 (.v 12))) (.v 13)) (.mul 50 (.v 7))) (.mul 2 (.v 14)))
private noncomputable def fr1198:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 15))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 12))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1199:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 10))) (.v 12))
private noncomputable def fr1200:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 17)) (.v 13)) (.v 9)) (.v 7)))
private noncomputable def fr1201:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 15)) (.v 12)) (.mul 2 (.v 19)))
private noncomputable def fr1202:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 17))) (.mul 4 (.v 7))) (.v 9))
private noncomputable def fr1203:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 17)) (.v 14))
private noncomputable def fr1204:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 12))
private noncomputable def fr1205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 13))) (.mul 3 (.v 1))) (.mul 6 (.v 14))) (.mul 2 (.v 8))) (.v 15)) (.mul 50 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr1206:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 17))) (.mul 12 (.v 13))) (.mul 10 (.v 1))) (.mul 8 (.v 14))) (.mul 11 (.v 8))) (.mul 24 (.v 15))) (.mul 24 (.v 7))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1207:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 17)) (.mul 2 (.v 13))) (.v 8))
private noncomputable def fr1208:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 9) (.v 11))) (.k 0))
private noncomputable def fr1209:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 7))) (.v 12))
private noncomputable def fr1210:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 11) (.mul 1 (.v 9))) (.v 19)))
private noncomputable def fr1211:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 1))) (.mul 8 (.v 15))) (.mul 11 (.v 8))) (.mul 24 (.v 16))) (.mul 24 (.v 7))) (.mul 12 (.v 17))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1212:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 14))) (.v 8))
private noncomputable def fr1213:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 8))
private noncomputable def fr1214:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 20))) (.v 13)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1215:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 11) (.mul 1 (.v 9))) (.v 20)) (.k 0))
private noncomputable def fr1216:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 7)) (.v 1)) (.v 8)) (.v 10)) (.mul 7 (.v 5))) (.v 16)) (.mul 2 (.v 12)))
private noncomputable def fr1217:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 8))
private noncomputable def fr1218:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 11)) (.mul 4 (.v 2))) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr1219:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 9)) (.v 1)) (.v 10)) (.v 12)) (.mul 7 (.v 7))) (.v 17)) (.mul 2 (.v 14)))
private noncomputable def fr1220:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr1221:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 18))
private noncomputable def fr1222:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 12)) (.v 1)) (.v 13)) (.v 14)) (.mul 7 (.v 7))) (.v 18)) (.mul 2 (.v 16)))
private noncomputable def fr1223:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 10)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr1224:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 7))) (.mul 3 (.v 17)))
private noncomputable def fr1225:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 17))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr1226:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr1227:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 18)) (.k 0))
private noncomputable def fr1228:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr1229:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1230:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr1231:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 7))) (.mul 3 (.v 17)))
private noncomputable def fr1232:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 10)) (.mul 1 (.v 16))))
private noncomputable def fr1233:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr1234:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 12)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 8))) (.v 17))
private noncomputable def fr1235:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 18)) (.v 14))
private noncomputable def fr1236:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 8)) (.mul 1 (.v 17))))
private noncomputable def fr1237:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 7))) (.mul 4 (.v 2))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr1238:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 15))) (.mul 24 (.v 7))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1239:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 14))) (.v 9))
private noncomputable def fr1240:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 10))) (.v 18))
private noncomputable def fr1241:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 5)) (.v 10))
private noncomputable def fr1242:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 11)) (.v 7)) (.v 12))
private noncomputable def fr1243:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 12))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr1244:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12)) (.v 16))
private noncomputable def fr1245:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 10)) (.mul 1 (.v 18))))
private noncomputable def fr1246:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 12)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 8))) (.v 16))
private noncomputable def fr1247:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 8)) (.mul 1 (.v 16))))
private noncomputable def fr1248:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 10) (.v 1)) (.v 11)) (.v 7)) (.k 0)) (.k 2))
private noncomputable def fr1249:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.sub (.sub (.v 12) (.v 1)) (.v 11)) (.v 7)) (.k 0)))
private noncomputable def fr1250:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 11))) (.mul 3 (.v 1))) (.mul 6 (.v 12))) (.mul 2 (.v 8))) (.v 13)) (.mul 50 (.v 7))) (.mul 2 (.v 14)))
private noncomputable def fr1251:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 15))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 12))) (.mul 11 (.v 8))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1252:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 11))) (.v 8))
private noncomputable def fr1253:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 15)) (.mul 6 (.v 11))) (.mul 9 (.v 1))) (.mul 6 (.v 12))) (.mul 3 (.v 8))) (.mul 5 (.v 13))) (.mul 86 (.v 7))) (.mul 28 (.v 16)))
private noncomputable def fr1254:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr1255:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 16))) (.v 18))
private noncomputable def fr1256:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 8))) (.mul 24 (.v 15))) (.mul 24 (.v 7))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1257:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 8))
private noncomputable def fr1258:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 13)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1259:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 12) (.mul 1 (.v 9))) (.v 18)) (.k 0))
private noncomputable def fr1260:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr1261:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 17))) (.v 14)) (.v 11)) (.mul 2 (.v 18)))
private noncomputable def fr1262:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 16))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr1263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 18))) (.v 17)) (.k 0))
private noncomputable def fr1264:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 15))) (.mul 10 (.v 1))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 16))) (.mul 24 (.v 7))) (.mul 12 (.v 17))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1265:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 5)) (.v 10))
private noncomputable def fr1266:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 14)) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def fr1267:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12)) (.v 17))
private noncomputable def fr1268:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 13) (.mul 1 (.v 10))) (.v 19)) (.k 0))
private noncomputable def fr1269:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 18))) (.v 20))
private noncomputable def fr1270:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 5)) (.v 9))
private noncomputable def fr1271:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 13))
private noncomputable def fr1272:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 10)) (.v 13)) (.mul 2 (.v 9)))
private noncomputable def fr1273:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 9))) (.v 18)) (.k 0))
private noncomputable def fr1274:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 11)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 3))) (.mul 8 (.v 4))) (.mul 11 (.v 5))) (.mul 24 (.v 14))) (.mul 24 (.v 6))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1275:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 17)))
private noncomputable def fr1276:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 5))
private noncomputable def fr1277:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 3)) (.v 5)) (.mul 2 (.v 7))) (.v 0)) (.mul 2 (.v 8))) (.v 18))
private noncomputable def fr1278:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 11) (.mul 2 (.v 6))) (.v 10)) (.v 14)) (.v 9)) (.v 6)) (.k 2))
private noncomputable def fr1279:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.v 0)) (.k 2))
private noncomputable def fr1280:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 10))) (.v 3)) (.mul 2 (.v 6))) (.v 6))
private noncomputable def fr1281:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 7) (.v 0)) (.v 19)) (.k 0))
private noncomputable def fr1282:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 7)) (.v 0)) (.mul 2 (.v 16))) (.v 19))
private noncomputable def fr1283:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 11))) (.mul 2 (.v 8))) (.mul 2 (.v 7))) (.mul 4 (.v 2))) (.mul 8 (.v 9))) (.mul 2 (.v 12))) (.v 10))
private noncomputable def fr1284:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 13) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def fr1285:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 5)) (.v 9))
private noncomputable def fr1286:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 15)) (.v 12)) (.v 7)))
private noncomputable def fr1287:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 16))) (.v 14)) (.v 11)) (.mul 2 (.v 17)))
private noncomputable def fr1288:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 17))) (.v 16)) (.k 0))
private noncomputable def fr1289:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 12)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1290:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 11) (.mul 1 (.v 9))) (.v 19)) (.k 0))
private noncomputable def fr1291:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 7)) (.mul 2 (.v 3))) (.v 13)) (.mul 2 (.v 14))) (.v 15))
private noncomputable def fr1292:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 13)) (.v 17)) (.k 0))
private noncomputable def fr1293:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 13)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr1294:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 9))) (.v 16))
private noncomputable def fr1295:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 3) (.v 13))) (.k 0))
private noncomputable def fr1296:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 13))) (.k 0))
private noncomputable def fr1297:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 13)) (.v 14)) (.k 0))
private noncomputable def fr1298:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 13)) (.mul 2 (.v 12))) (.v 14))
private noncomputable def fr1299:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 10))) (.mul 3 (.v 13)))
private noncomputable def fr1300:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 8)) (.mul 2 (.v 3))) (.v 14)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr1301:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 17)) (.k 0))
private noncomputable def fr1302:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 14)) (.mul 2 (.v 12))) (.v 17))
private noncomputable def fr1303:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 7)) (.mul 2 (.v 2))) (.v 8)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1304:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 7))
private noncomputable def fr1305:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 8))) (.k 0))
private noncomputable def fr1306:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 9)) (.mul 1 (.v 10))) (.k 2))
private noncomputable def fr1307:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 13)) (.v 16)) (.k 0))
private noncomputable def fr1308:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 13)) (.mul 2 (.v 12))) (.v 16))
private noncomputable def fr1309:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 5)) (.mul 20 (.v 7))) (.mul 3 (.v 0))) (.mul 6 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.mul 50 (.v 1))) (.mul 2 (.v 11)))
private noncomputable def fr1310:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 5)) (.mul 9 (.v 12))) (.mul 12 (.v 7))) (.mul 10 (.v 0))) (.mul 8 (.v 8))) (.mul 11 (.v 9))) (.mul 24 (.v 10))) (.mul 24 (.v 1))) (.mul 12 (.v 11))) (.mul 12 (.v 4))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1311:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 14)) (.v 15)) (.k 0))
private noncomputable def fr1312:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 1))) (.v 14))
private noncomputable def fr1313:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 14)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr1314:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 3) (.v 6))) (.k 0))
private noncomputable def fr1315:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 7))) (.v 5)) (.k 1))
private noncomputable def fr1316:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 6)) (.v 8)) (.k 0))
private noncomputable def fr1317:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 6)) (.mul 2 (.v 9))) (.v 8))
private noncomputable def fr1318:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 3)) (.v 5)) (.mul 2 (.v 11))) (.v 12)) (.mul 2 (.v 13))) (.v 14))
private noncomputable def fr1319:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 13)) (.mul 1 (.v 14))))
private noncomputable def fr1320:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 14)) (.v 5))
private noncomputable def fr1321:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 15))) (.v 6)) (.v 9)) (.mul 2 (.v 5)))
private noncomputable def fr1322:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 16)) (.k 0))
private noncomputable def fr1323:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 4))
private noncomputable def fr1324:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 14)) (.mul 2 (.v 13))) (.v 16))
private noncomputable def fr1325:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr1326:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 0)) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr1327:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr1328:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 8) (.mul 1 (.v 4))) (.v 5)))
private noncomputable def fr1329:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 3 (.v 2))) (.v 9))
private noncomputable def fr1330:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr1331:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 15)) (.mul 2 (.v 12)))
private noncomputable def fr1332:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 4))
private noncomputable def fr1333:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 10))) (.v 15))
private noncomputable def fr1334:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 3))
private noncomputable def fr1335:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 5) (.v 2)) (.v 0)))
private noncomputable def fr1336:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 4))
private noncomputable def fr1337:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 4) (.mul 1 (.v 3))) (.v 6)))
private noncomputable def fr1338:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr1339:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr1340:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 4))) (.v 5))
private noncomputable def fr1341:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.v 0)) (.mul 2 (.v 8))) (.v 7))
private noncomputable def fr1342:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 2))) (.mul 3 (.v 3))) (.v 4))
private noncomputable def fr1343:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 6)) (.k 4))
private noncomputable def fr1344:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 7))) (.v 6))
private noncomputable def fr1345:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.v 9)) (.v 12)) (.mul 2 (.v 16)))
private noncomputable def fr1346:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 17) (.mul 1 (.v 16))) (.v 18)))
private noncomputable def fr1347:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 9))) (.v 13))
private noncomputable def fr1348:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 4))
private noncomputable def fr1349:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 3) (.mul 1 (.v 2))) (.v 5)))
private noncomputable def fr1350:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1351:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 14))
private noncomputable def fr1352:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 5)) (.v 8)) (.mul 2 (.v 14)))
private noncomputable def fr1353:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 4))
private noncomputable def fr1354:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 15) (.mul 1 (.v 14))) (.v 16)))
private noncomputable def fr1355:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 13)) (.mul 2 (.v 12)))
private noncomputable def fr1356:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 13))
private noncomputable def fr1357:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 7)) (.v 8)) (.mul 6 (.v 9))) (.mul 9 (.v 0))) (.mul 6 (.v 10))) (.mul 3 (.v 5))) (.mul 5 (.v 11))) (.mul 86 (.v 1))) (.mul 28 (.v 13)))
private noncomputable def fr1358:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 14)) (.k 2))
private noncomputable def fr1359:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 0)) (.mul 4 (.v 2))) (.mul 2 (.v 15))) (.v 8)) (.v 5)) (.mul 2 (.v 6)))
private noncomputable def fr1360:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 1))) (.v 14))
private noncomputable def fr1361:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 7)) (.k 2))
private noncomputable def fr1362:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.neg (.k 1)))
private noncomputable def fr1363:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr1364:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 5))) (.mul 3 (.v 6))) (.v 8))
private noncomputable def fr1365:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 13)) (.k 2))
private noncomputable def fr1366:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 5)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.v 3)) (.v 7)) (.mul 2 (.v 15)))
private noncomputable def fr1367:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 12) (.v 13)) (.v 16)) (.k 0))
private noncomputable def fr1368:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.mul 1 (.v 15))) (.v 14)) (.k 0))
private noncomputable def fr1369:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 13))
private noncomputable def fr1370:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 12)) (.v 13)) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr1371:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 13)) (.v 14)) (.mul 2 (.v 12)))
private noncomputable def fr1372:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 6)) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.v 4)) (.v 8)) (.mul 2 (.v 16)))
private noncomputable def fr1373:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 13) (.v 14)) (.v 1)))
private noncomputable def fr1374:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.mul 1 (.v 16))) (.v 15)) (.k 0))
private noncomputable def fr1375:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 5)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.v 3)) (.v 7)) (.mul 2 (.v 14)))
private noncomputable def fr1376:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 12) (.v 15)) (.v 16)) (.k 4))
private noncomputable def fr1377:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.mul 1 (.v 14))) (.v 13)) (.k 0))
private noncomputable def fr1378:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 15))
private noncomputable def fr1379:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 11))) (.v 7))
private noncomputable def fr1380:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 13)) (.k 2))
private noncomputable def fr1381:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 12) (.mul 1 (.v 8))) (.v 9)))
private noncomputable def fr1382:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 10))) (.mul 3 (.v 7))) (.v 5))
private noncomputable def fr1383:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 12)) (.v 2))
private noncomputable def fr1384:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 5)) (.mul 2 (.v 3))) (.v 6)) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1385:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 6)) (.k 2))
private noncomputable def fr1386:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 7)) (.mul 1 (.v 8))))
private noncomputable def fr1387:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 11))) (.v 9))
private noncomputable def fr1388:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 12)) (.v 8)) (.mul 2 (.v 17)))
private noncomputable def fr1389:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.mul 1 (.v 17))) (.v 16)) (.k 0))
private noncomputable def fr1390:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 15)) (.v 5))
private noncomputable def fr1391:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 6)) (.v 9)) (.mul 2 (.v 5)))
private noncomputable def fr1392:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 7)) (.v 5)))
private noncomputable def fr1393:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 15)) (.k 4))
private noncomputable def fr1394:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 14)) (.v 16)) (.k 4))
private noncomputable def fr1395:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 13)) (.mul 6 (.v 8))) (.mul 9 (.v 1))) (.mul 6 (.v 9))) (.mul 3 (.v 10))) (.mul 5 (.v 11))) (.mul 86 (.v 7))) (.mul 28 (.v 14)))
private noncomputable def fr1396:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 16)) (.v 7)) (.v 15))
private noncomputable def fr1397:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 15)) (.v 7)) (.v 16))
private noncomputable def fr1398:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 16))) (.mul 4 (.v 7))) (.v 15))
private noncomputable def fr1399:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 16)) (.v 13))
private noncomputable def fr1400:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 12))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1401:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 15)) (.v 12)) (.v 17))
private noncomputable def fr1402:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 17))) (.mul 4 (.v 12))) (.v 15))
private noncomputable def fr1403:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 12))) (.v 17)) (.v 13))
private noncomputable def fr1404:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 16)) (.v 13)) (.v 17))
private noncomputable def fr1405:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 8)) (.v 11)) (.mul 2 (.v 7)))
private noncomputable def fr1406:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 17))) (.mul 4 (.v 13))) (.v 16))
private noncomputable def fr1407:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 13))) (.v 17)) (.v 14))
private noncomputable def fr1408:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 7))) (.mul 3 (.v 17)))
private noncomputable def fr1409:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr1410:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 17)) (.v 12)) (.v 18)) (.v 7)) (.k 2))
private noncomputable def fr1411:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 17))) (.mul 4 (.v 7))) (.v 18))
private noncomputable def fr1412:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 19) (.mul 1 (.v 15))) (.v 16)))
private noncomputable def fr1413:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 18)) (.v 2))
private noncomputable def fr1414:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 19)) (.v 12)) (.v 17)) (.v 7)) (.k 2))
private noncomputable def fr1415:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 19))) (.mul 4 (.v 7))) (.v 17))
private noncomputable def fr1416:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 14))) (.v 20))
private noncomputable def fr1417:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 9))) (.v 3)) (.mul 4 (.v 15))) (.mul 2 (.v 4))) (.mul 2 (.v 16)))
private noncomputable def fr1418:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 6) (.mul 2 (.v 12))) (.v 5)) (.v 11)) (.v 17)) (.v 12)) (.k 2))
private noncomputable def fr1419:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 5))) (.mul 4 (.v 12))) (.v 17))
private noncomputable def fr1420:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 4))) (.v 16)))
private noncomputable def fr1421:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 9)) (.mul 2 (.v 10))) (.mul 3 (.v 3))) (.v 12))
private noncomputable def fr1422:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 6) (.v 7)) (.v 3)) (.v 8)) (.v 4))
private noncomputable def fr1423:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 3))) (.mul 24 (.v 12))) (.mul 24 (.v 13))) (.mul 12 (.v 14))) (.mul 12 (.v 2))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1424:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 3))
private noncomputable def fr1425:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.v 3))
private noncomputable def fr1426:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 9) (.mul 2 (.v 13))) (.v 5)) (.v 12)) (.v 16)) (.v 13)) (.k 2))
private noncomputable def fr1427:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 0)) (.k 2))
private noncomputable def fr1428:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 6)) (.mul 4 (.v 8))) (.mul 2 (.v 17))) (.v 10)) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def fr1429:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 5))) (.mul 4 (.v 13))) (.v 16))
private noncomputable def fr1430:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 8) (.v 0)) (.v 18)) (.k 0))
private noncomputable def fr1431:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 8)) (.v 0)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr1432:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 3)) (.mul 4 (.v 7))) (.mul 2 (.v 17))) (.v 12)) (.v 5)) (.mul 2 (.v 8)))
private noncomputable def fr1433:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 7) (.v 0)) (.v 18)) (.k 0))
private noncomputable def fr1434:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 17)) (.v 7))
private noncomputable def fr1435:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 3)) (.mul 4 (.v 7))) (.mul 2 (.v 18))) (.v 12)) (.v 5)) (.mul 2 (.v 8)))
private noncomputable def fr1436:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 7)) (.v 0)) (.mul 2 (.v 16)))
private noncomputable def fr1437:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 7))) (.mul 12 (.v 8))) (.mul 10 (.v 4))) (.mul 8 (.v 9))) (.mul 11 (.v 10))) (.mul 24 (.v 11))) (.mul 24 (.v 12))) (.mul 12 (.v 13))) (.mul 12 (.v 2))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1438:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 4)) (.v 10)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr1439:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 12))) (.v 18)) (.v 11)) (.v 17)) (.v 12)) (.k 2))
private noncomputable def fr1440:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 18))) (.mul 4 (.v 12))) (.v 17))
private noncomputable def fr1441:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 19)) (.k 0))
private noncomputable def fr1442:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 14))) (.v 19))
private noncomputable def fr1443:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 18)) (.v 5))
private noncomputable def fr1444:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 12))) (.v 19)) (.v 11)) (.v 17)) (.v 12)) (.k 2))
private noncomputable def fr1445:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 19))) (.mul 4 (.v 12))) (.v 17))
private noncomputable def fr1446:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 20)) (.k 0))
private noncomputable def fr1447:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 14))) (.v 20))
private noncomputable def fr1448:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 4))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 13))) (.mul 12 (.v 14))) (.mul 12 (.v 2))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1449:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 0)) (.v 7))
private noncomputable def fr1450:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 13))) (.v 17)) (.v 12)) (.v 16)) (.v 13)) (.k 2))
private noncomputable def fr1451:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.v 8)) (.v 11)) (.mul 2 (.v 7)))
private noncomputable def fr1452:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 17))) (.mul 4 (.v 13))) (.v 16))
private noncomputable def fr1453:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 11)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 17))) (.v 18))
private noncomputable def fr1454:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 13))) (.v 19)) (.v 12)) (.v 16)) (.v 13)) (.k 2))
private noncomputable def fr1455:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 20))) (.v 8)) (.v 11)) (.mul 2 (.v 17)))
private noncomputable def fr1456:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 19))) (.mul 4 (.v 13))) (.v 16))
private noncomputable def fr1457:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 5) (.v 0)) (.v 21)) (.k 0))
private noncomputable def fr1458:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 1 (.v 17))) (.v 20)) (.k 0))
private noncomputable def fr1459:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 15))) (.v 21))
private noncomputable def fr1460:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 16)) (.v 12)) (.v 8)) (.v 7)))
private noncomputable def fr1461:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 14)) (.v 11)) (.v 6)) (.v 5)))
private noncomputable def fr1462:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 14)) (.v 12))
private noncomputable def fr1463:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 2))) (.mul 8 (.v 10))) (.mul 11 (.v 11))) (.mul 24 (.v 12))) (.mul 24 (.v 6))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1464:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 11)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr1465:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 18)) (.v 12)) (.v 7)) (.v 6)))
private noncomputable def fr1466:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 18)) (.v 13))
private noncomputable def fr1467:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 18)) (.v 3))
private noncomputable def fr1468:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 19)) (.v 12)) (.v 7)) (.v 6)))
private noncomputable def fr1469:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 19)) (.v 13))
private noncomputable def fr1470:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 15))) (.v 3)) (.v 16)) (.mul 3 (.v 17))) (.v 5))
private noncomputable def fr1471:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 11)) (.mul 2 (.v 3))) (.v 16)) (.mul 2 (.v 17))) (.v 18))
private noncomputable def fr1472:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 16)) (.v 17))
private noncomputable def fr1473:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 17)) (.mul 1 (.v 18))))
private noncomputable def fr1474:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 4)) (.v 12)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr1475:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 18)) (.v 13)) (.v 8)) (.v 7)))
private noncomputable def fr1476:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 18)) (.v 5))
private noncomputable def fr1477:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 19)) (.v 13)) (.v 8)) (.v 7)))
private noncomputable def fr1478:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 4)) (.v 12)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 17))) (.v 19))
private noncomputable def fr1479:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 20))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr1480:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 20)) (.v 14))
private noncomputable def fr1481:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 17)) (.mul 1 (.v 19))))
private noncomputable def fr1482:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 10))
private noncomputable def fr1483:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 11)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 3))) (.mul 24 (.v 14))) (.mul 24 (.v 9))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1484:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 6)) (.mul 4 (.v 8))) (.mul 2 (.v 17))) (.v 12)) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def fr1485:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 5))) (.mul 4 (.v 9))) (.v 10))
private noncomputable def fr1486:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 2 (.v 9))) (.v 5)) (.v 15))
private noncomputable def fr1487:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 8)) (.v 0)) (.mul 2 (.v 16))) (.v 18))
private noncomputable def fr1488:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 2) (.v 6)) (.v 7)) (.v 3)) (.v 8))
private noncomputable def fr1489:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 2))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 14))) (.mul 24 (.v 10))) (.mul 12 (.v 15))) (.mul 12 (.v 0))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1490:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 9))) (.v 3)) (.v 17)) (.mul 3 (.v 8))) (.v 5))
private noncomputable def fr1491:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 17)) (.mul 2 (.v 16)))
private noncomputable def fr1492:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 18)) (.v 14)) (.v 11)) (.v 10)))
private noncomputable def fr1493:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 19))) (.v 12)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr1494:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 10))) (.v 18)) (.v 15))
private noncomputable def fr1495:FQ.R:=.le (.k 0) (.sub (.v 19) (.k 4))
private noncomputable def fr1496:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 4) (.v 7)) (.v 8)) (.v 5)) (.v 9))
private noncomputable def fr1497:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 4))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 14))) (.mul 24 (.v 10))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1498:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 4)) (.v 8)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 9))) (.v 17))
private noncomputable def fr1499:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 0)) (.v 9))
private noncomputable def fr1500:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.v 12)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1501:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 19))) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr1502:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 19)) (.v 15))
private noncomputable def fr1503:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 16))) (.v 20))
private noncomputable def fr1504:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.mul 4 (.v 3))) (.mul 8 (.v 9))) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr1505:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 10))
private noncomputable def fr1506:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 2))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 14))) (.mul 24 (.v 8))) (.mul 12 (.v 15))) (.mul 12 (.v 0))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1507:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 11)) (.v 14)) (.v 10)) (.v 8)))
private noncomputable def fr1508:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 18))) (.v 12)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr1509:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 11)) (.v 15))
private noncomputable def fr1510:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 17)) (.v 3))
private noncomputable def fr1511:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 18)) (.mul 2 (.v 16)))
private noncomputable def fr1512:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 9) (.v 17))) (.k 0))
private noncomputable def fr1513:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 19))) (.v 12)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr1514:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 3) (.v 18)) (.v 5)))
private noncomputable def fr1515:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 17)) (.v 9))
private noncomputable def fr1516:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 2))) (.mul 8 (.v 6))) (.mul 11 (.v 7))) (.mul 24 (.v 15))) (.mul 24 (.v 8))) (.mul 12 (.v 16))) (.mul 12 (.v 0))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1517:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 14))) (.v 7))
private noncomputable def fr1518:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 3)) (.v 18)) (.mul 2 (.v 17)))
private noncomputable def fr1519:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 11)) (.v 15)) (.v 10)) (.v 8)))
private noncomputable def fr1520:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 19))) (.v 13)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr1521:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 8))) (.v 11)) (.v 16))
private noncomputable def fr1522:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 12)) (.v 3))
private noncomputable def fr1523:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 18)) (.v 9))
private noncomputable def fr1524:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 16))
private noncomputable def fr1525:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 19))) (.v 8)) (.v 11)) (.mul 2 (.v 16)))
private noncomputable def fr1526:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 4))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 5))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr1527:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 11))
private noncomputable def fr1528:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 4))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 15))) (.mul 24 (.v 9))) (.mul 12 (.v 16))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1529:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 0)) (.v 10))
private noncomputable def fr1530:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.v 13)) (.v 8)) (.mul 2 (.v 10)))
private noncomputable def fr1531:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 12))) (.mul 4 (.v 9))) (.v 11))
private noncomputable def fr1532:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 9))) (.v 12)) (.v 16))
private noncomputable def fr1533:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 9))) (.v 0))
private noncomputable def fr1534:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 17))) (.v 19))
private noncomputable def fr1535:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 11)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr1536:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 4))) (.mul 8 (.v 12))) (.mul 11 (.v 13))) (.mul 24 (.v 14))) (.mul 24 (.v 8))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1537:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 13)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 17))) (.v 18))
private noncomputable def fr1538:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 0)) (.v 17))
private noncomputable def fr1539:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 0)) (.mul 2 (.v 16)))
private noncomputable def fr1540:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 19)) (.v 14)) (.v 9)) (.v 8)))
private noncomputable def fr1541:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 20))) (.v 10)) (.v 13)) (.mul 2 (.v 17)))
private noncomputable def fr1542:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 19)) (.v 15))
private noncomputable def fr1543:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 5) (.v 0)) (.v 7)))
private noncomputable def fr1544:FQ.R:=.le (.k 0) (.sub (.v 20) (.k 4))
private noncomputable def fr1545:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 17))) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr1546:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 7))) (.v 17)) (.v 14))
private noncomputable def fr1547:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 19))) (.v 9)) (.v 12)) (.mul 2 (.v 17)))
private noncomputable def fr1548:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 15)) (.v 11)) (.v 7)))
private noncomputable def fr1549:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 7))) (.v 5)) (.v 0)) (.mul 3 (.v 17))) (.v 18))
private noncomputable def fr1550:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 4) (.v 13)) (.mul 2 (.v 5))) (.v 0)) (.mul 2 (.v 17))) (.v 19))
private noncomputable def fr1551:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 21))) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr1552:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 21)) (.v 15))
private noncomputable def fr1553:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 17)) (.mul 1 (.v 19))) (.k 2))
private noncomputable def fr1554:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 16)) (.k 0))
private noncomputable def fr1555:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 17)) (.v 13))
private noncomputable def fr1556:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 17)) (.v 2))
private noncomputable def fr1557:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 14))) (.v 19))
private noncomputable def fr1558:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 10)) (.mul 4 (.v 2))) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr1559:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 5)) (.v 15))
private noncomputable def fr1560:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 12))) (.v 12))
private noncomputable def fr1561:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 12))) (.v 18)) (.v 13))
private noncomputable def fr1562:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 12))
private noncomputable def fr1563:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 12))) (.mul 24 (.v 13))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1564:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 8))
private noncomputable def fr1565:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 16))) (.v 10)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1566:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 17))) (.v 1)) (.mul 2 (.v 13))) (.v 13))
private noncomputable def fr1567:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 13)) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def fr1568:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 8 (.v 10))) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr1569:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 15))) (.mul 24 (.v 9))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1570:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 18)) (.v 2))
private noncomputable def fr1571:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 13)) (.v 8)) (.mul 2 (.v 10)))
private noncomputable def fr1572:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 12))) (.v 1)) (.mul 2 (.v 9))) (.v 9))
private noncomputable def fr1573:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 9))) (.v 12)) (.v 16))
private noncomputable def fr1574:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 17))) (.v 9)) (.v 12)) (.mul 2 (.v 8)))
private noncomputable def fr1575:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 9))) (.v 12)) (.v 15)) (.v 11)) (.v 9)) (.k 2))
private noncomputable def fr1576:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 13)) (.v 8)) (.mul 2 (.v 10)))
private noncomputable def fr1577:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12)) (.v 15)) (.v 11)) (.v 7)))
private noncomputable def fr1578:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 17))) (.v 1)) (.mul 2 (.v 12))) (.v 12))
private noncomputable def fr1579:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 17)) (.v 2))
private noncomputable def fr1580:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 12))) (.v 18))
private noncomputable def fr1581:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 6)) (.v 8)) (.mul 2 (.v 14))) (.v 0)) (.mul 2 (.v 15))) (.v 17))
private noncomputable def fr1582:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.v 0)) (.k 2))
private noncomputable def fr1583:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 18))) (.v 6)) (.mul 2 (.v 10))) (.v 10))
private noncomputable def fr1584:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 18)) (.v 11))
private noncomputable def fr1585:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 14) (.v 0)) (.v 16)) (.k 0))
private noncomputable def fr1586:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 15)) (.mul 1 (.v 17))))
private noncomputable def fr1587:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 18))
private noncomputable def fr1588:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 13))) (.mul 24 (.v 14))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1589:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 10))) (.v 2)) (.v 5)) (.mul 3 (.v 9))) (.v 17))
private noncomputable def fr1590:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 11)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1591:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 19))) (.v 1)) (.mul 2 (.v 14))) (.v 14))
private noncomputable def fr1592:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 14))) (.v 19)) (.v 15))
private noncomputable def fr1593:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr1594:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr1595:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 15))) (.v 2)) (.v 5)) (.mul 3 (.v 16))) (.v 17))
private noncomputable def fr1596:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 5)) (.v 16))
private noncomputable def fr1597:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 15)) (.k 2))
private noncomputable def fr1598:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 7)) (.v 10)) (.mul 2 (.v 16)))
private noncomputable def fr1599:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 19))) (.v 1)) (.mul 2 (.v 12))) (.v 12))
private noncomputable def fr1600:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 12))) (.v 19)) (.v 13))
private noncomputable def fr1601:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 12))) (.v 19))
private noncomputable def fr1602:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 11)) (.mul 2 (.v 2))) (.v 5)) (.mul 2 (.v 16))) (.v 17))
private noncomputable def fr1603:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 8)) (.v 11)) (.mul 2 (.v 16)))
private noncomputable def fr1604:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 19))) (.v 1)) (.mul 2 (.v 13))) (.v 13))
private noncomputable def fr1605:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 13))) (.v 19)) (.v 14))
private noncomputable def fr1606:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 1 (.v 16))) (.v 18)) (.k 0))
private noncomputable def fr1607:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 14)) (.v 3))
private noncomputable def fr1608:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 15)) (.v 16)) (.k 0))
private noncomputable def fr1609:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 15)) (.mul 2 (.v 12))) (.v 16))
private noncomputable def fr1610:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 2)) (.v 5)) (.v 6)) (.mul 2 (.v 3))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1611:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 2))) (.mul 8 (.v 11))) (.mul 11 (.v 5))) (.mul 24 (.v 12))) (.mul 24 (.v 6))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1612:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 5)) (.mul 4 (.v 3))) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr1613:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 5))
private noncomputable def fr1614:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr1615:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 17) (.mul 1 (.v 7))) (.v 15)))
private noncomputable def fr1616:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 6))) (.v 16))
private noncomputable def fr1617:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 6)) (.v 5)) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1618:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 9))) (.v 2)) (.v 10)) (.mul 3 (.v 7))) (.v 11))
private noncomputable def fr1619:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 10)) (.v 11)) (.k 0))
private noncomputable def fr1620:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 6)))
private noncomputable def fr1621:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 8))) (.v 4)) (.v 9)) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1622:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 10))) (.v 3))
private noncomputable def fr1623:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 9)) (.v 5))
private noncomputable def fr1624:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 3))
private noncomputable def fr1625:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 4) (.v 9)) (.v 0)))
private noncomputable def fr1626:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 8) (.mul 1 (.v 5))) (.v 6)))
private noncomputable def fr1627:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 7))) (.mul 3 (.v 3))) (.v 11))
private noncomputable def fr1628:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 7)) (.v 5)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr1629:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 12))) (.mul 11 (.v 7))) (.mul 24 (.v 13))) (.mul 24 (.v 5))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1630:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 16))) (.v 2)) (.v 17)) (.mul 3 (.v 8))) (.v 6))
private noncomputable def fr1631:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 7))
private noncomputable def fr1632:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 10)) (.mul 4 (.v 5))) (.mul 3 (.v 9)))
private noncomputable def fr1633:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 7))
private noncomputable def fr1634:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 17)) (.v 6)) (.k 4))
private noncomputable def fr1635:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 12))) (.mul 3 (.v 7))) (.v 5))
private noncomputable def fr1636:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 7)) (.v 8)) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1637:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 13))) (.mul 11 (.v 7))) (.mul 24 (.v 14))) (.mul 24 (.v 8))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1638:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 17))) (.v 2)) (.v 5)) (.mul 3 (.v 9))) (.v 18))
private noncomputable def fr1639:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 8))) (.mul 3 (.v 10)))
private noncomputable def fr1640:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 7))
private noncomputable def fr1641:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 6)) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr1642:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 8))) (.v 10)) (.v 15))
private noncomputable def fr1643:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 5)) (.v 18)) (.k 4))
private noncomputable def fr1644:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 11))) (.mul 3 (.v 12))) (.v 7))
private noncomputable def fr1645:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 4)) (.v 7)) (.v 8)) (.mul 2 (.v 5))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1646:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 11))
private noncomputable def fr1647:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 4))) (.mul 8 (.v 14))) (.mul 11 (.v 7))) (.mul 24 (.v 15))) (.mul 24 (.v 8))) (.mul 12 (.v 16))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1648:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 10))) (.mul 4 (.v 8))) (.v 11))
private noncomputable def fr1649:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 10)) (.v 16))
private noncomputable def fr1650:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 10))) (.v 1)) (.mul 2 (.v 8))) (.v 8))
private noncomputable def fr1651:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 6)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr1652:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 10))) (.mul 3 (.v 1))) (.mul 6 (.v 11))) (.mul 2 (.v 6))) (.v 12)) (.mul 50 (.v 7))) (.mul 2 (.v 13)))
private noncomputable def fr1653:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 7))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1654:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 16))) (.v 2)) (.v 17)) (.mul 3 (.v 8))) (.v 5))
private noncomputable def fr1655:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 7))) (.mul 3 (.v 9)))
private noncomputable def fr1656:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 17)) (.v 5)) (.k 0))
private noncomputable def fr1657:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 11))) (.mul 3 (.v 6))) (.v 7))
private noncomputable def fr1658:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 12))) (.mul 11 (.v 6))) (.mul 24 (.v 13))) (.mul 24 (.v 7))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1659:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 6))
private noncomputable def fr1660:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 6))
private noncomputable def fr1661:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 9)) (.v 14))
private noncomputable def fr1662:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr1663:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 17))) (.v 2)) (.v 18)) (.mul 3 (.v 8))) (.v 5))
private noncomputable def fr1664:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 17)) (.v 2))
private noncomputable def fr1665:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 17) (.mul 1 (.v 8))) (.v 16)))
private noncomputable def fr1666:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 18))
private noncomputable def fr1667:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 12))) (.mul 3 (.v 6))) (.v 7))
private noncomputable def fr1668:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 17)) (.v 8))
private noncomputable def fr1669:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 17))
private noncomputable def fr1670:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 1)) (.v 5)) (.v 6)) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1671:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 9))) (.mul 3 (.v 1))) (.mul 6 (.v 10))) (.mul 2 (.v 5))) (.v 11)) (.mul 50 (.v 6))) (.mul 2 (.v 12)))
private noncomputable def fr1672:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 10))) (.mul 11 (.v 5))) (.mul 24 (.v 11))) (.mul 24 (.v 6))) (.mul 12 (.v 12))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1673:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 13) (.mul 2 (.v 1))) (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr1674:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr1675:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 6))) (.mul 3 (.v 8)))
private noncomputable def fr1676:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 6))) (.v 16))
private noncomputable def fr1677:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 10))) (.mul 3 (.v 1))) (.mul 6 (.v 11))) (.mul 2 (.v 5))) (.v 12)) (.mul 50 (.v 6))) (.mul 2 (.v 13)))
private noncomputable def fr1678:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 5))) (.mul 24 (.v 12))) (.mul 24 (.v 6))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1679:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 1))) (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr1680:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 10))) (.v 5))
private noncomputable def fr1681:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 6))) (.mul 3 (.v 8)))
private noncomputable def fr1682:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 7) (.v 9))) (.k 0))
private noncomputable def fr1683:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 9) (.mul 1 (.v 7))) (.v 16)))
private noncomputable def fr1684:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 6))) (.v 17))
private noncomputable def fr1685:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 1)) (.v 8)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1686:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 11))) (.v 2)) (.v 5)) (.mul 3 (.v 9))) (.v 18))
private noncomputable def fr1687:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 17))) (.v 18))
private noncomputable def fr1688:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 14))) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr1689:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 15))
private noncomputable def fr1690:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 11))) (.v 2)) (.v 5)) (.mul 3 (.v 9))) (.v 19))
private noncomputable def fr1691:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr1692:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 5)) (.mul 2 (.v 18))) (.v 19))
private noncomputable def fr1693:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 15))) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr1694:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 12))) (.mul 3 (.v 1))) (.mul 6 (.v 13))) (.mul 2 (.v 8))) (.v 14)) (.mul 50 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr1695:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 16))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 13))) (.mul 11 (.v 8))) (.mul 24 (.v 14))) (.mul 24 (.v 7))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr1696:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 16)) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr1697:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 16)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr1698:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 4))) (.v 7)) (.mul 4 (.v 5))) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def fr1699:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 19))) (.v 5)) (.v 0)) (.mul 3 (.v 9))) (.v 20))
private noncomputable def fr1700:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 18))) (.v 2)) (.v 5)) (.mul 3 (.v 9))) (.v 19))
private noncomputable def fr1701:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 18)) (.v 2))
private noncomputable def fr1702:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.k 1))
private noncomputable def fr1703:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 8))
private noncomputable def fr1704:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 1)) (.v 2)) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1705:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 7)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 10))) (.mul 11 (.v 2))) (.mul 24 (.v 11))) (.mul 24 (.v 3))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1706:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 14)))
private noncomputable def fr1707:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 2))
private noncomputable def fr1708:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 2))
private noncomputable def fr1709:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 4) (.v 15))) (.k 0))
private noncomputable def fr1710:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 15)) (.v 16)) (.k 0))
private noncomputable def fr1711:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 15)) (.mul 2 (.v 13))) (.v 16))
private noncomputable def fr1712:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 6))
private noncomputable def fr1713:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 3) (.v 17))) (.k 0))
private noncomputable def fr1714:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 17)) (.v 18)) (.k 0))
private noncomputable def fr1715:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 17)) (.mul 2 (.v 13))) (.v 18))
private noncomputable def fr1716:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 16)) (.v 5))
private noncomputable def fr1717:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 3) (.v 16))) (.k 0))
private noncomputable def fr1718:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 2)) (.mul 2 (.v 4))) (.v 15)) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr1719:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 4)) (.v 15)) (.mul 2 (.v 13)))
private noncomputable def fr1720:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 3))) (.v 15))
private noncomputable def fr1721:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 15)) (.k 2))
private noncomputable def fr1722:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 5)) (.mul 2 (.v 3))) (.v 16)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1723:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 8)) (.k 1))
private noncomputable def fr1724:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr1725:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 2))) (.mul 8 (.v 11))) (.mul 11 (.v 3))) (.mul 24 (.v 12))) (.mul 24 (.v 4))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1726:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 15)))
private noncomputable def fr1727:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 6))
private noncomputable def fr1728:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 16)) (.mul 2 (.v 14)))
private noncomputable def fr1729:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 5) (.v 16)) (.v 1)))
private noncomputable def fr1730:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 7))
private noncomputable def fr1731:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 7)) (.k 1))
private noncomputable def fr1732:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr1733:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 7))
private noncomputable def fr1734:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 2))) (.mul 24 (.v 12))) (.mul 24 (.v 3))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1735:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 2))
private noncomputable def fr1736:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 5))
private noncomputable def fr1737:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 2))
private noncomputable def fr1738:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 15)) (.v 17)) (.k 4))
private noncomputable def fr1739:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 3))) (.v 15))
private noncomputable def fr1740:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 15)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr1741:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 2)) (.mul 2 (.v 4))) (.v 14)) (.mul 2 (.v 5))) (.v 15))
private noncomputable def fr1742:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 14)) (.v 5))
private noncomputable def fr1743:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 10)))
private noncomputable def fr1744:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 5)) (.mul 1 (.v 15))))
private noncomputable def fr1745:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 14)) (.v 16)) (.k 4))
private noncomputable def fr1746:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 3))) (.v 14))
private noncomputable def fr1747:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 14)) (.mul 2 (.v 13))) (.v 16))
private noncomputable def fr1748:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 7))
private noncomputable def fr1749:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 6))) (.v 15))
private noncomputable def fr1750:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 5))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1751:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 15)) (.v 17)) (.k 0))
private noncomputable def fr1752:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 15)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr1753:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 2) (.v 5)) (.v 6)) (.mul 2 (.v 3))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1754:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 1)) (.mul 20 (.v 9))) (.mul 3 (.v 2))) (.mul 6 (.v 10))) (.mul 2 (.v 5))) (.v 11)) (.mul 50 (.v 6))) (.mul 2 (.v 12)))
private noncomputable def fr1755:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 13))) (.mul 12 (.v 9))) (.mul 10 (.v 2))) (.mul 8 (.v 10))) (.mul 11 (.v 5))) (.mul 24 (.v 11))) (.mul 24 (.v 6))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1756:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 5)) (.mul 2 (.v 3))) (.v 15)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr1757:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 15)) (.k 2))
private noncomputable def fr1758:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 8)) (.v 12))
private noncomputable def fr1759:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 15)) (.v 17)) (.k 0))
private noncomputable def fr1760:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 5))
private noncomputable def fr1761:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 6))) (.v 8)) (.v 13))
private noncomputable def fr1762:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 3))
private noncomputable def fr1763:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 4))) (.v 7)) (.v 13))
private noncomputable def fr1764:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 4)) (.v 14)) (.mul 2 (.v 13)))
private noncomputable def fr1765:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 2))
private noncomputable def fr1766:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 6)) (.v 12))
private noncomputable def fr1767:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 9)) (.mul 6 (.v 10))) (.mul 9 (.v 2))) (.mul 6 (.v 11))) (.mul 3 (.v 5))) (.mul 5 (.v 12))) (.mul 86 (.v 6))) (.mul 28 (.v 14)))
private noncomputable def fr1768:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 3)) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1769:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 3))) (.mul 8 (.v 12))) (.mul 11 (.v 4))) (.mul 24 (.v 13))) (.mul 24 (.v 5))) (.mul 12 (.v 14))) (.mul 12 (.v 2))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1770:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 4))
private noncomputable def fr1771:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 10)) (.mul 4 (.v 5))) (.mul 3 (.v 8)))
private noncomputable def fr1772:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 4)) (.mul 2 (.v 6))) (.v 0)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr1773:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 6)) (.v 0)) (.mul 2 (.v 15)))
private noncomputable def fr1774:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 4))
private noncomputable def fr1775:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 5))) (.v 3))
private noncomputable def fr1776:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 7)) (.mul 1 (.v 16))) (.k 2))
private noncomputable def fr1777:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1778:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 3))) (.mul 8 (.v 13))) (.mul 11 (.v 4))) (.mul 24 (.v 14))) (.mul 24 (.v 5))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1779:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 10)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 3))) (.mul 6 (.v 13))) (.mul 3 (.v 4))) (.mul 5 (.v 14))) (.mul 86 (.v 5))) (.mul 28 (.v 16)))
private noncomputable def fr1780:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 3) (.v 4)) (.mul 2 (.v 6))) (.v 0)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1781:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 6)) (.v 0)) (.mul 2 (.v 16)))
private noncomputable def fr1782:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 8))) (.mul 4 (.v 5))) (.v 9))
private noncomputable def fr1783:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 2))
private noncomputable def fr1784:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1785:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 3))) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.mul 12 (.v 5)))
private noncomputable def fr1786:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 8))) (.v 3)) (.mul 2 (.v 5))) (.v 5))
private noncomputable def fr1787:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 9)) (.v 5)) (.mul 2 (.v 7)))
private noncomputable def fr1788:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul 1 (.v 7))) (.v 11)) (.k 0))
private noncomputable def fr1789:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 2))) (.mul 8 (.v 12))) (.mul 11 (.v 5))) (.mul 24 (.v 13))) (.mul 24 (.v 6))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1790:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 5))
private noncomputable def fr1791:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 1)) (.v 10)) (.mul 6 (.v 11))) (.mul 9 (.v 2))) (.mul 6 (.v 12))) (.mul 3 (.v 5))) (.mul 5 (.v 13))) (.mul 86 (.v 6))) (.mul 28 (.v 15)))
private noncomputable def fr1792:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 17))) (.v 10)) (.v 5)) (.mul 2 (.v 7)))
private noncomputable def fr1793:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul 1 (.v 7))) (.v 17)) (.k 0))
private noncomputable def fr1794:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 0)) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1795:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 8)))
private noncomputable def fr1796:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 9))) (.v 1))
private noncomputable def fr1797:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 1 (.v 4))) (.v 8)) (.k 0))
private noncomputable def fr1798:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 4))
private noncomputable def fr1799:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 16)) (.v 17)) (.k 0))
private noncomputable def fr1800:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 3))) (.v 16))
private noncomputable def fr1801:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 16)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr1802:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 8)))
private noncomputable def fr1803:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 9))) (.v 2))
private noncomputable def fr1804:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 11)) (.v 5))
private noncomputable def fr1805:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 4) (.v 11)) (.v 0)))
private noncomputable def fr1806:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr1807:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 8)) (.v 9)) (.mul 6 (.v 10))) (.mul 9 (.v 2))) (.mul 6 (.v 11))) (.mul 3 (.v 3))) (.mul 5 (.v 12))) (.mul 86 (.v 4))) (.mul 28 (.v 14)))
private noncomputable def fr1808:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 6))
private noncomputable def fr1809:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 5) (.v 15)) (.v 1)))
private noncomputable def fr1810:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 4))) (.v 15))
private noncomputable def fr1811:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr1812:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 16)) (.v 18)) (.k 4))
private noncomputable def fr1813:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 16)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr1814:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.v 16)) (.v 18)) (.k 0))
private noncomputable def fr1815:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 16))) (.v 10)) (.v 5)) (.mul 2 (.v 7)))
private noncomputable def fr1816:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 12)))
private noncomputable def fr1817:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul 1 (.v 7))) (.v 16)) (.k 0))
private noncomputable def fr1818:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 6))) (.v 17))
private noncomputable def fr1819:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.v 17)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr1820:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 2) (.v 6)) (.v 7)) (.mul 2 (.v 3))) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr1821:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 1)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 2))) (.mul 8 (.v 13))) (.mul 11 (.v 6))) (.mul 24 (.v 14))) (.mul 24 (.v 7))) (.mul 12 (.v 15))) (.mul 12 (.v 0))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1822:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 18))) (.v 11)) (.v 6)) (.mul 2 (.v 8)))
private noncomputable def fr1823:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 13)))
private noncomputable def fr1824:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 10) (.mul 1 (.v 8))) (.v 18)) (.k 0))
private noncomputable def fr1825:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 7))) (.v 9))
private noncomputable def fr1826:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 13))) (.mul 11 (.v 7))) (.mul 24 (.v 14))) (.mul 24 (.v 5))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1827:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 11)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr1828:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 13)))
private noncomputable def fr1829:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 2) (.v 17)) (.v 6)))
private noncomputable def fr1830:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 9))
private noncomputable def fr1831:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 2))) (.mul 8 (.v 12))) (.mul 11 (.v 3))) (.mul 24 (.v 13))) (.mul 24 (.v 4))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1832:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 9)) (.v 10)) (.mul 6 (.v 11))) (.mul 9 (.v 2))) (.mul 6 (.v 12))) (.mul 3 (.v 3))) (.mul 5 (.v 13))) (.mul 86 (.v 4))) (.mul 28 (.v 15)))
private noncomputable def fr1833:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 16)) (.mul 2 (.v 15)))
private noncomputable def fr1834:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 2)) (.mul 4 (.v 5))) (.mul 2 (.v 17))) (.v 10)) (.v 3)) (.mul 2 (.v 6)))
private noncomputable def fr1835:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 6))) (.v 17)) (.k 0))
private noncomputable def fr1836:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul 2 (.v 4))) (.v 7))
private noncomputable def fr1837:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.mul 2 (.v 7))) (.v 9)) (.k 1))
private noncomputable def fr1838:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 4) (.v 7)) (.v 8)) (.mul 2 (.v 5))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr1839:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 18))) (.v 12)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr1840:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 1)) (.mul 3 (.v 8))) (.v 4))
private noncomputable def fr1841:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.mul 2 (.v 8))) (.v 10)) (.k 1))
private noncomputable def fr1842:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 17))
private noncomputable def fr1843:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 11) (.mul 1 (.v 9))) (.v 18)) (.k 0))
private noncomputable def fr1844:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 12))
private noncomputable def fr1845:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 3)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 4))) (.mul 8 (.v 15))) (.mul 11 (.v 7))) (.mul 24 (.v 16))) (.mul 24 (.v 8))) (.mul 12 (.v 17))) (.mul 12 (.v 2))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr1846:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 0)) (.mul 2 (.v 18)))
private noncomputable def fr1847:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 7))
private noncomputable def fr1848:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 2 (.v 19))) (.v 13)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr1849:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 10))) (.mul 4 (.v 8))) (.v 12))
private noncomputable def fr1850:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.v 0)) (.mul 2 (.v 18))) (.v 20))
private noncomputable def fr1851:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 10))) (.v 4)) (.mul 2 (.v 8))) (.v 8))
private noncomputable def fr1852:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 4))) (.mul 2 (.v 15))) (.v 9)) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def fr1853:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 6)) (.k 1))
private noncomputable def fr1854:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 0))
private noncomputable def fr1855:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 7) (.mul 1 (.v 5))) (.v 15)) (.k 0))
private noncomputable def fr1856:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 5)) (.v 6)) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1857:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 9)) (.v 5)) (.v 2)) (.v 7))
private noncomputable def fr1858:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 10))) (.mul 3 (.v 1))) (.mul 6 (.v 9))) (.mul 2 (.v 5))) (.v 11)) (.mul 50 (.v 6))) (.mul 2 (.v 12)))
private noncomputable def fr1859:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 5))) (.mul 24 (.v 11))) (.mul 24 (.v 6))) (.mul 12 (.v 12))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1860:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 10))) (.v 5))
private noncomputable def fr1861:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 13)) (.mul 6 (.v 10))) (.mul 9 (.v 1))) (.mul 6 (.v 9))) (.mul 3 (.v 5))) (.mul 5 (.v 11))) (.mul 86 (.v 6))) (.mul 28 (.v 14)))
private noncomputable def fr1862:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 8))
private noncomputable def fr1863:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 7)) (.v 2)) (.v 4)) (.v 5))
private noncomputable def fr1864:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 8)) (.mul 20 (.v 9))) (.mul 3 (.v 1))) (.mul 6 (.v 7))) (.mul 2 (.v 2))) (.v 10)) (.mul 50 (.v 3))) (.mul 2 (.v 11)))
private noncomputable def fr1865:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 12))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 2))) (.mul 24 (.v 10))) (.mul 24 (.v 3))) (.mul 12 (.v 11))) (.mul 12 (.v 0))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1866:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 9))) (.v 2))
private noncomputable def fr1867:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr1868:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 4) (.v 14))) (.k 0))
private noncomputable def fr1869:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 14)) (.v 15)) (.k 0))
private noncomputable def fr1870:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 3))) (.v 14))
private noncomputable def fr1871:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 14)) (.mul 2 (.v 13))) (.v 15))
private noncomputable def fr1872:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 6))
private noncomputable def fr1873:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 8))) (.mul 12 (.v 9))) (.mul 10 (.v 1))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 10))) (.mul 24 (.v 11))) (.mul 12 (.v 12))) (.mul 12 (.v 3))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1874:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 14)))
private noncomputable def fr1875:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 9))) (.v 6))
private noncomputable def fr1876:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 8)) (.mul 6 (.v 9))) (.mul 9 (.v 1))) (.mul 6 (.v 5))) (.mul 3 (.v 6))) (.mul 5 (.v 10))) (.mul 86 (.v 11))) (.mul 28 (.v 13)))
private noncomputable def fr1877:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 4 (.v 9))) (.mul 2 (.v 1))) (.mul 2 (.v 5))) (.mul 4 (.v 10))) (.mul 12 (.v 11)))
private noncomputable def fr1878:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 0) (.v 5)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 6))) (.v 3))
private noncomputable def fr1879:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 0) (.v 7)) (.v 5)) (.v 2)) (.v 6))
private noncomputable def fr1880:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 0))) (.mul 8 (.v 7))) (.mul 11 (.v 5))) (.mul 24 (.v 11))) (.mul 24 (.v 1))) (.mul 12 (.v 12))) (.mul 12 (.v 4))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1881:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr1882:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 14))) (.k 0))
private noncomputable def fr1883:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr1884:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 5))) (.v 3))
private noncomputable def fr1885:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 0) (.v 6)) (.v 4)) (.v 2)) (.v 5))
private noncomputable def fr1886:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 4))
private noncomputable def fr1887:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 9)))
private noncomputable def fr1888:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 3 (.v 6))) (.v 5))
private noncomputable def fr1889:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 15)) (.v 17)) (.k 0))
private noncomputable def fr1890:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 15)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr1891:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 10))) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr1892:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 14)) (.v 12))
private noncomputable def fr1893:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 14)) (.v 1))
private noncomputable def fr1894:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 8)) (.mul 20 (.v 9))) (.mul 3 (.v 0))) (.mul 6 (.v 7))) (.mul 2 (.v 5))) (.v 10)) (.mul 50 (.v 1))) (.mul 2 (.v 11)))
private noncomputable def fr1895:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 12))) (.mul 12 (.v 9))) (.mul 10 (.v 0))) (.mul 8 (.v 7))) (.mul 11 (.v 5))) (.mul 24 (.v 10))) (.mul 24 (.v 1))) (.mul 12 (.v 11))) (.mul 12 (.v 4))) (.mul 12 (.v 13))) (.k 0)
private noncomputable def fr1896:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr1897:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 8)) (.v 12)) (.mul 6 (.v 9))) (.mul 9 (.v 0))) (.mul 6 (.v 7))) (.mul 3 (.v 5))) (.mul 5 (.v 10))) (.mul 86 (.v 1))) (.mul 28 (.v 13)))
private noncomputable def fr1898:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr1899:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 1)) (.v 6)) (.v 5)) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr1900:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 9)) (.v 6)) (.v 2)) (.v 7))
private noncomputable def fr1901:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 5))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1902:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 15)) (.mul 2 (.v 14))) (.v 16))
private noncomputable def fr1903:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 6))) (.mul 2 (.v 5))) (.mul 4 (.v 2))) (.mul 8 (.v 7))) (.mul 2 (.v 10))) (.v 8))
private noncomputable def fr1904:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 10))
private noncomputable def fr1905:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 0))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 1))) (.mul 4 (.v 2))) (.mul 8 (.v 7))) (.mul 2 (.v 8))) (.v 3))
private noncomputable def fr1906:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 8))
private noncomputable def fr1907:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 0))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 12))) (.mul 24 (.v 1))) (.mul 12 (.v 13))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1908:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 9)) (.v 10)) (.mul 6 (.v 11))) (.mul 9 (.v 0))) (.mul 6 (.v 5))) (.mul 3 (.v 6))) (.mul 5 (.v 12))) (.mul 86 (.v 1))) (.mul 28 (.v 14)))
private noncomputable def fr1909:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 0))) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 12 (.v 1)))
private noncomputable def fr1910:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr1911:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 5))) (.mul 2 (.v 14)))
private noncomputable def fr1912:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 12)) (.mul 6 (.v 6))) (.mul 9 (.v 1))) (.mul 6 (.v 7))) (.mul 3 (.v 8))) (.mul 5 (.v 9))) (.mul 86 (.v 10))) (.mul 28 (.v 13)))
private noncomputable def fr1913:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 8 (.v 5))) (.mul 2 (.v 8))) (.v 6))
private noncomputable def fr1914:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 8))
private noncomputable def fr1915:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 9)) (.mul 20 (.v 10))) (.mul 3 (.v 1))) (.mul 6 (.v 7))) (.mul 2 (.v 2))) (.v 11)) (.mul 50 (.v 3))) (.mul 2 (.v 12)))
private noncomputable def fr1916:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 13))) (.mul 12 (.v 10))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 2))) (.mul 24 (.v 11))) (.mul 24 (.v 3))) (.mul 12 (.v 12))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1917:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 10))) (.v 2))
private noncomputable def fr1918:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 3))) (.v 15))
private noncomputable def fr1919:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 9))) (.mul 2 (.v 5))) (.mul 2 (.v 6))) (.mul 4 (.v 2))) (.mul 8 (.v 7))) (.mul 2 (.v 10))) (.v 8))
private noncomputable def fr1920:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 10))
private noncomputable def fr1921:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 5))) (.mul 24 (.v 13))) (.mul 24 (.v 6))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr1922:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 1))) (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr1923:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 5))
private noncomputable def fr1924:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 1))) (.mul 6 (.v 9))) (.mul 3 (.v 5))) (.mul 5 (.v 13))) (.mul 86 (.v 6))) (.mul 28 (.v 15)))
private noncomputable def fr1925:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 9))) (.mul 4 (.v 13))) (.mul 12 (.v 6)))
private noncomputable def fr1926:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr1927:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 3)) (.k 1))
private noncomputable def fr1928:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 1)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 7)))
private noncomputable def fr1929:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 8))) (.v 1))
private noncomputable def fr1930:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 7))
private noncomputable def fr1931:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 0))) (.mul 4 (.v 7))) (.mul 2 (.v 5))) (.mul 2 (.v 1))) (.mul 4 (.v 2))) (.mul 8 (.v 6))) (.mul 2 (.v 8))) (.v 3))
private noncomputable def fr1932:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 0))) (.mul 8 (.v 7))) (.mul 11 (.v 5))) (.mul 24 (.v 12))) (.mul 24 (.v 1))) (.mul 12 (.v 13))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1933:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 0))) (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 6))) (.mul 2 (.v 15)))
private noncomputable def fr1934:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 16)) (.v 2))
private noncomputable def fr1935:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 17))) (.k 0))
private noncomputable def fr1936:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 6) (.v 16))) (.k 0))
private noncomputable def fr1937:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 17)) (.v 18)) (.k 0))
private noncomputable def fr1938:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 17)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr1939:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 16)) (.v 6))
private noncomputable def fr1940:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1941:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 1)) (.mul 2 (.v 3))) (.v 6)) (.mul 2 (.v 4))) (.v 7))
private noncomputable def fr1942:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 9)) (.v 2)) (.v 5))
private noncomputable def fr1943:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 4)) (.mul 1 (.v 7))))
private noncomputable def fr1944:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 8)) (.v 2)) (.v 5))
private noncomputable def fr1945:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 5))) (.mul 3 (.v 8)))
private noncomputable def fr1946:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 6))
private noncomputable def fr1947:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 7))
private noncomputable def fr1948:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 8)) (.mul 9 (.v 9))) (.mul 12 (.v 10))) (.mul 10 (.v 0))) (.mul 8 (.v 11))) (.mul 11 (.v 5))) (.mul 24 (.v 12))) (.mul 24 (.v 1))) (.mul 12 (.v 13))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1949:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 5)) (.mul 2 (.v 2))) (.v 15)) (.mul 2 (.v 6))) (.v 16))
private noncomputable def fr1950:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 2)) (.v 15)) (.mul 2 (.v 14)))
private noncomputable def fr1951:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 8) (.mul 2 (.v 1))) (.v 3)) (.v 12)) (.v 7)) (.v 1)) (.k 2))
private noncomputable def fr1952:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 9)))
private noncomputable def fr1953:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 2))) (.mul 24 (.v 12))) (.mul 24 (.v 3))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1954:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 10)) (.mul 2 (.v 11))) (.v 2))
private noncomputable def fr1955:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.v 2))
private noncomputable def fr1956:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 15)) (.v 5))
private noncomputable def fr1957:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 4)) (.v 15)) (.mul 2 (.v 14)))
private noncomputable def fr1958:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 9) (.mul 2 (.v 3))) (.v 6)) (.v 12)) (.v 8)) (.v 3)) (.k 2))
private noncomputable def fr1959:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 6) (.v 1)) (.v 8)) (.v 3)) (.k 0)) (.k 2))
private noncomputable def fr1960:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.sub (.sub (.v 5) (.v 0)) (.v 8)) (.v 2)) (.k 0)))
private noncomputable def fr1961:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr1962:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.v 5)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr1963:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 5)) (.k 2))
private noncomputable def fr1964:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.k 1))
private noncomputable def fr1965:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 4)) (.mul 1 (.v 6))))
private noncomputable def fr1966:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 14)) (.mul 2 (.v 15))) (.v 16))
private noncomputable def fr1967:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 17)) (.v 10)) (.v 6)) (.v 5)))
private noncomputable def fr1968:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 14))
private noncomputable def fr1969:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 6)) (.mul 2 (.v 2))) (.v 11)) (.mul 2 (.v 7))) (.v 12))
private noncomputable def fr1970:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 6))
private noncomputable def fr1971:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 8)) (.v 13)) (.v 10)) (.v 5)))
private noncomputable def fr1972:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 10)) (.v 5)) (.v 8))
private noncomputable def fr1973:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 11)) (.k 2))
private noncomputable def fr1974:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.mul 2 (.v 7)) (.mul 1 (.v 12))))
private noncomputable def fr1975:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 5))) (.v 11))
private noncomputable def fr1976:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 5))) (.v 17)) (.v 11))
private noncomputable def fr1977:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 8)) (.v 13)) (.v 10)) (.v 6)))
private noncomputable def fr1978:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 8) (.v 1)) (.v 10)) (.v 6)) (.k 0)) (.k 2))
private noncomputable def fr1979:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 8)) (.v 14))
private noncomputable def fr1980:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.sub (.sub (.v 8) (.v 1)) (.v 10)) (.v 5)) (.k 0)))
private noncomputable def fr1981:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 13)) (.mul 6 (.v 9))) (.mul 9 (.v 1))) (.mul 6 (.v 10))) (.mul 3 (.v 6))) (.mul 5 (.v 11))) (.mul 86 (.v 5))) (.mul 28 (.v 14)))
private noncomputable def fr1982:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 6))
private noncomputable def fr1983:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr1984:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 2) (.v 17)) (.v 5)))
private noncomputable def fr1985:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 9))) (.mul 11 (.v 5))) (.mul 24 (.v 12))) (.mul 24 (.v 6))) (.mul 12 (.v 13))) (.mul 12 (.v 3))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr1986:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 5)) (.mul 2 (.v 2))) (.v 15)) (.mul 2 (.v 7))) (.v 16))
private noncomputable def fr1987:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 10)) (.mul 4 (.v 6))) (.mul 3 (.v 8)))
private noncomputable def fr1988:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 5))
private noncomputable def fr1989:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 15)) (.v 7))
private noncomputable def fr1990:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 6))) (.v 8)) (.v 13))
private noncomputable def fr1991:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 5)) (.mul 2 (.v 2))) (.v 16)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1992:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 16)) (.v 7))
private noncomputable def fr1993:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 16)) (.v 18)) (.k 4))
private noncomputable def fr1994:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 16)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr1995:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr1996:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 6)) (.v 3)) (.v 7)) (.mul 2 (.v 8))) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1997:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 6))) (.mul 8 (.v 13))) (.mul 11 (.v 3))) (.mul 24 (.v 14))) (.mul 24 (.v 7))) (.mul 12 (.v 15))) (.mul 12 (.v 2))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr1998:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 3))
private noncomputable def fr1999:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 10)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 6))) (.mul 6 (.v 13))) (.mul 3 (.v 3))) (.mul 5 (.v 14))) (.mul 86 (.v 7))) (.mul 28 (.v 16)))
private noncomputable def fr2000:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 7))) (.mul 3 (.v 5)))
private noncomputable def fr2001:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 3)) (.mul 2 (.v 8))) (.v 0)) (.mul 2 (.v 4))) (.v 17))
private noncomputable def fr2002:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 3))
private noncomputable def fr2003:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 5))) (.mul 4 (.v 7))) (.v 9))
private noncomputable def fr2004:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 4)) (.mul 1 (.v 17))) (.k 2))
private noncomputable def fr2005:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 6))) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.mul 12 (.v 7)))
private noncomputable def fr2006:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 15)))
private noncomputable def fr2007:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 8)) (.v 10)) (.v 1)) (.v 11)) (.v 12)) (.mul 7 (.v 3))) (.v 7)) (.mul 2 (.v 14)))
private noncomputable def fr2008:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.neg (.k 1)))
private noncomputable def fr2009:FQ.R:=.le (.k 0) (.sub (.neg (.v 8)) (.k 2))
private noncomputable def fr2010:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 8)) (.mul 4 (.v 10))) (.mul 2 (.v 1))) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 12 (.v 3)))
private noncomputable def fr2011:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 5))) (.mul 11 (.v 6))) (.mul 24 (.v 13))) (.mul 24 (.v 9))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr2012:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 2))) (.v 10)) (.v 16))
private noncomputable def fr2013:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 11)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr2014:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 16)) (.mul 3 (.v 9))) (.v 1))
private noncomputable def fr2015:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 17)) (.v 19)) (.k 0))
private noncomputable def fr2016:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 7))) (.v 18)) (.k 0))
private noncomputable def fr2017:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 17)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr2018:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 7))) (.mul 11 (.v 2))) (.mul 24 (.v 13))) (.mul 24 (.v 3))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr2019:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 12))) (.v 2))
private noncomputable def fr2020:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 8)) (.v 16))
private noncomputable def fr2021:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 4) (.v 17))) (.k 0))
private noncomputable def fr2022:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 9))) (.k 0))
private noncomputable def fr2023:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 4))) (.mul 2 (.v 18))) (.v 11)) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def fr2024:FQ.R:=.le (.k 0) (.add (.add (.neg (.v 16)) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr2025:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 17)) (.v 19)) (.k 0))
private noncomputable def fr2026:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul 1 (.v 5))) (.v 18)) (.k 0))
private noncomputable def fr2027:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 17)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr2028:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 6))
private noncomputable def fr2029:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 0))
private noncomputable def fr2030:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 12))) (.mul 11 (.v 5))) (.mul 24 (.v 13))) (.mul 24 (.v 6))) (.mul 12 (.v 14))) (.mul 12 (.v 3))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr2031:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 17))) (.v 10)) (.v 5)) (.mul 2 (.v 7)))
private noncomputable def fr2032:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 16)) (.v 18)) (.k 0))
private noncomputable def fr2033:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 4) (.v 16))) (.k 0))
private noncomputable def fr2034:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 7))) (.k 0))
private noncomputable def fr2035:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 16)) (.mul 2 (.v 14))) (.v 17))
private noncomputable def fr2036:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 15))) (.k 0))
private noncomputable def fr2037:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 7) (.mul 2 (.v 3))) (.v 6)) (.k 1))
private noncomputable def fr2038:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 5))
private noncomputable def fr2039:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 5)) (.v 8))
private noncomputable def fr2040:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 0))
private noncomputable def fr2041:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 8)) (.mul 4 (.v 2))) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr2042:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.neg (.k 1)))
private noncomputable def fr2043:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 2))
private noncomputable def fr2044:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 4)) (.mul 20 (.v 5))) (.mul 3 (.v 6))) (.mul 6 (.v 7))) (.mul 2 (.v 8))) (.v 9)) (.mul 50 (.v 1))) (.mul 2 (.v 10)))
private noncomputable def fr2045:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 4)) (.mul 9 (.v 11))) (.mul 12 (.v 5))) (.mul 10 (.v 6))) (.mul 8 (.v 7))) (.mul 11 (.v 8))) (.mul 24 (.v 9))) (.mul 24 (.v 1))) (.mul 12 (.v 10))) (.mul 12 (.v 0))) (.mul 12 (.v 12))) (.k 0)
private noncomputable def fr2046:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 6))) (.v 8)) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 2 (.v 14)))
private noncomputable def fr2047:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 5))) (.v 8))
private noncomputable def fr2048:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 1))) (.v 15))
private noncomputable def fr2049:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 7))) (.mul 3 (.v 8))) (.v 1))
private noncomputable def fr2050:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 1)) (.v 7)) (.v 8)) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr2051:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 1))) (.mul 8 (.v 14))) (.mul 11 (.v 7))) (.mul 24 (.v 15))) (.mul 24 (.v 8))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr2052:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 1))) (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def fr2053:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 2))) (.v 11)) (.v 6))
private noncomputable def fr2054:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 8))) (.v 11))
private noncomputable def fr2055:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 8))) (.v 10)) (.v 16))
private noncomputable def fr2056:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 14))) (.mul 3 (.v 7))) (.v 8))
private noncomputable def fr2057:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 7)) (.v 16))
private noncomputable def fr2058:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 17)) (.v 4))
private noncomputable def fr2059:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 4) (.v 18))) (.k 0))
private noncomputable def fr2060:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 17))) (.k 0))
private noncomputable def fr2061:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 11)))
private noncomputable def fr2062:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 16)) (.mul 4 (.v 6))) (.mul 4 (.v 3))) (.v 7))
private noncomputable def fr2063:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 8) (.mul 2 (.v 3))) (.v 6)) (.v 13))
private noncomputable def fr2064:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 18)) (.v 19)) (.k 0))
private noncomputable def fr2065:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 18)) (.mul 2 (.v 14))) (.v 19))
private noncomputable def fr2066:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 11))) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr2067:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 17)) (.v 5))
private noncomputable def fr2068:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 17)) (.v 18)) (.k 0))
private noncomputable def fr2069:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 17)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr2070:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 11)) (.v 7)) (.v 2)) (.v 9))
private noncomputable def fr2071:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 13))
private noncomputable def fr2072:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 14))) (.mul 12 (.v 15))) (.mul 10 (.v 1))) (.mul 8 (.v 11))) (.mul 11 (.v 7))) (.mul 24 (.v 16))) (.mul 24 (.v 8))) (.mul 12 (.v 17))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr2073:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 15))) (.v 7))
private noncomputable def fr2074:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 7))
private noncomputable def fr2075:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 14)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr2076:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 8))) (.v 13))
private noncomputable def fr2077:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 12) (.mul 1 (.v 9))) (.v 19)) (.k 0))
private noncomputable def fr2078:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 8))) (.v 5))
private noncomputable def fr2079:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 1) (.v 8)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr2080:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 13)) (.mul 6 (.v 14))) (.mul 9 (.v 1))) (.mul 6 (.v 15))) (.mul 3 (.v 8))) (.mul 5 (.v 16))) (.mul 86 (.v 7))) (.mul 28 (.v 18)))
private noncomputable def fr2081:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 13)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr2082:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 8))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 8 (.v 6))) (.mul 2 (.v 9))) (.v 7))
private noncomputable def fr2083:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 9))
private noncomputable def fr2084:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 6) (.v 10))) (.k 0))
private noncomputable def fr2085:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 7))) (.mul 4 (.v 4))) (.v 9))
private noncomputable def fr2086:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 3) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr2087:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 4))) (.mul 2 (.v 5))) (.mul 4 (.v 6))) (.mul 8 (.v 7))) (.mul 2 (.v 10))) (.v 8))
private noncomputable def fr2088:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 12)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 3))) (.mul 8 (.v 9))) (.mul 11 (.v 4))) (.mul 24 (.v 15))) (.mul 24 (.v 5))) (.mul 12 (.v 16))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr2089:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 14))) (.v 4))
private noncomputable def fr2090:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 4))
private noncomputable def fr2091:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 6)) (.v 0)) (.mul 2 (.v 17)))
private noncomputable def fr2092:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 3)) (.mul 4 (.v 6))) (.mul 2 (.v 18))) (.v 13)) (.v 4)) (.mul 2 (.v 7)))
private noncomputable def fr2093:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 8))) (.mul 4 (.v 5))) (.v 10))
private noncomputable def fr2094:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 12) (.mul 2 (.v 5))) (.v 8)) (.v 16))
private noncomputable def fr2095:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 11) (.mul 1 (.v 7))) (.v 18)) (.k 0))
private noncomputable def fr2096:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr2097:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 13))) (.mul 12 (.v 14))) (.mul 10 (.v 1))) (.mul 8 (.v 15))) (.mul 11 (.v 7))) (.mul 24 (.v 16))) (.mul 24 (.v 8))) (.mul 12 (.v 17))) (.mul 12 (.v 3))) (.mul 12 (.v 18))) (.k 0)
private noncomputable def fr2098:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 12)) (.v 8)) (.v 10))
private noncomputable def fr2099:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 13)) (.v 7)) (.mul 2 (.v 9)))
private noncomputable def fr2100:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 8))) (.v 12))
private noncomputable def fr2101:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 8))) (.v 10)) (.v 17))
private noncomputable def fr2102:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 17))
private noncomputable def fr2103:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 4))
private noncomputable def fr2104:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 12) (.mul 2 (.v 5))) (.v 8)) (.v 15)) (.v 10)) (.v 5)) (.k 2))
private noncomputable def fr2105:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 7) (.v 11))) (.k 0))
private noncomputable def fr2106:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 6) (.v 0)) (.v 19)) (.k 0))
private noncomputable def fr2107:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.v 0)) (.mul 2 (.v 17))) (.v 19))
private noncomputable def fr2108:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 10)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 1))) (.mul 6 (.v 7))) (.mul 3 (.v 2))) (.mul 5 (.v 13))) (.mul 86 (.v 3))) (.mul 28 (.v 15)))
private noncomputable def fr2109:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 6)) (.v 13)) (.v 8)) (.v 3)))
private noncomputable def fr2110:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 6)) (.v 14))
private noncomputable def fr2111:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 3))) (.v 16))
private noncomputable def fr2112:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 7))) (.mul 4 (.v 13))) (.mul 12 (.v 3)))
private noncomputable def fr2113:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 14)))
private noncomputable def fr2114:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 15)))
private noncomputable def fr2115:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 11)) (.mul 9 (.v 12))) (.mul 12 (.v 13))) (.mul 10 (.v 3))) (.mul 8 (.v 14))) (.mul 11 (.v 4))) (.mul 24 (.v 15))) (.mul 24 (.v 5))) (.mul 12 (.v 16))) (.mul 12 (.v 2))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr2116:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 18)))
private noncomputable def fr2117:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 4))
private noncomputable def fr2118:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 11)) (.v 12)) (.mul 6 (.v 13))) (.mul 9 (.v 3))) (.mul 6 (.v 14))) (.mul 3 (.v 4))) (.mul 5 (.v 15))) (.mul 86 (.v 5))) (.mul 28 (.v 17)))
private noncomputable def fr2119:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 8) (.v 3)) (.v 10)) (.v 5)) (.k 0)) (.k 2))
private noncomputable def fr2120:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 0)) (.k 2))
private noncomputable def fr2121:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr2122:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 11) (.mul 2 (.v 5))) (.v 8)) (.v 16))
private noncomputable def fr2123:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 17)))
private noncomputable def fr2124:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 18)) (.v 6))
private noncomputable def fr2125:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 10)) (.v 12)) (.v 3)) (.v 13)) (.v 14)) (.mul 7 (.v 5))) (.v 18)) (.mul 2 (.v 16)))
private noncomputable def fr2126:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr2127:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 10) (.mul 2 (.v 5))) (.v 8)) (.v 15))
private noncomputable def fr2128:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 3)) (.mul 2 (.v 13))) (.mul 3 (.v 4))) (.v 5))
private noncomputable def fr2129:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fr2130:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 3) (.v 0)) (.v 1)) (.v 2)) (.k 0)) (.k 2))
private noncomputable def fr2131:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 3) (.v 2)) (.v 1)) (.v 0)) (.k 0)) (.k 2))
private noncomputable def fr2132:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 2))) (.mul 8 (.v 8))) (.mul 11 (.v 3))) (.mul 24 (.v 13))) (.mul 24 (.v 4))) (.mul 12 (.v 14))) (.mul 12 (.v 0))) (.mul 12 (.v 15))) (.k 0)
private noncomputable def fr2133:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 16)))
private noncomputable def fr2134:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 6))
private noncomputable def fr2135:FQ.R:=.le (.k 0) (.add (.sub (.sub (.k 2) (.v 5)) (.v 17)) (.mul 2 (.v 15)))
private noncomputable def fr2136:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 10) (.mul 2 (.v 4))) (.v 7)) (.v 13)) (.v 9)) (.v 4)) (.k 2))
private noncomputable def fr2137:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.sub (.v 7) (.v 2)) (.v 9)) (.v 4)) (.k 0)) (.k 2))
private noncomputable def fr2138:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 8)))
private noncomputable def fr2139:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 0))
private noncomputable def fr2140:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 5) (.v 17)) (.v 1)))
private noncomputable def fr2141:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 10)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 2))) (.mul 8 (.v 13))) (.mul 11 (.v 3))) (.mul 24 (.v 14))) (.mul 24 (.v 4))) (.mul 12 (.v 15))) (.mul 12 (.v 0))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr2142:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 17)))
private noncomputable def fr2143:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 10)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 2))) (.mul 6 (.v 13))) (.mul 3 (.v 3))) (.mul 5 (.v 14))) (.mul 86 (.v 4))) (.mul 28 (.v 16)))
private noncomputable def fr2144:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 10) (.mul 2 (.v 4))) (.v 7)) (.v 14)) (.v 9)) (.v 4)))
private noncomputable def fr2145:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 6) (.v 8))) (.k 0))
private noncomputable def fr2146:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 13)))
private noncomputable def fr2147:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 10) (.mul 2 (.v 4))) (.v 7)) (.v 15))
private noncomputable def fr2148:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 5) (.v 18)) (.v 1)))
private noncomputable def fr2149:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.k 0))
private noncomputable def fr2150:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 6) (.v 0)) (.v 19)) (.k 4))
private noncomputable def fr2151:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 13))) (.mul 11 (.v 14))) (.mul 24 (.v 15))) (.mul 24 (.v 7))) (.mul 12 (.v 16))) (.mul 12 (.v 3))) (.mul 12 (.v 17))) (.k 0)
private noncomputable def fr2152:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 5)) (.v 10))
private noncomputable def fr2153:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 18))) (.v 11)) (.v 14)) (.mul 2 (.v 10)))
private noncomputable def fr2154:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 19))) (.mul 4 (.v 7))) (.v 9))
private noncomputable def fr2155:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 19)) (.v 16))
private noncomputable def fr2156:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 8) (.mul 1 (.v 10))) (.v 18)) (.k 0))
private noncomputable def fr2157:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.sub (.sub (.v 10) (.v 1)) (.v 18)) (.v 7)) (.k 0)))
private noncomputable def fr2158:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 0)) (.mul 9 (.v 11))) (.mul 12 (.v 12))) (.mul 10 (.v 1))) (.mul 8 (.v 13))) (.mul 11 (.v 5))) (.mul 24 (.v 14))) (.mul 24 (.v 6))) (.mul 12 (.v 15))) (.mul 12 (.v 3))) (.mul 12 (.v 16))) (.k 0)
private noncomputable def fr2159:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 2))) (.v 10)) (.v 17))
private noncomputable def fr2160:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 5))
private noncomputable def fr2161:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 2) (.v 18))) (.k 0))
private noncomputable def fr2162:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 19))) (.v 11)) (.v 5)) (.mul 2 (.v 7)))
private noncomputable def fr2163:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 17)) (.mul 2 (.v 8))) (.v 1)) (.mul 2 (.v 6))) (.v 6))
private noncomputable def fr2164:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 2) (.v 18)) (.v 20)) (.k 0))
private noncomputable def fr2165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul 1 (.v 7))) (.v 19)) (.k 0))
private noncomputable def fr2166:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.v 18)) (.mul 2 (.v 16))) (.v 20))
private noncomputable def fr2167:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)) (.v 5))
private noncomputable def fr2168:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 10))) (.mul 12 (.v 11))) (.mul 10 (.v 1))) (.mul 8 (.v 2))) (.mul 11 (.v 3))) (.mul 24 (.v 12))) (.mul 24 (.v 7))) (.mul 12 (.v 13))) (.mul 12 (.v 0))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr2169:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 8)) (.v 15))
private noncomputable def fr2170:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 6))) (.k 0))
private noncomputable def fr2171:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 4))) (.mul 2 (.v 17))) (.v 10)) (.v 3)) (.mul 2 (.v 5)))
private noncomputable def fr2172:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.v 15)) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 7))) (.v 7))
private noncomputable def fr2173:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 9) (.mul 2 (.v 7))) (.v 18)) (.v 13))
private noncomputable def fr2174:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 16)) (.v 19)) (.k 0))
private noncomputable def fr2175:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.mul 1 (.v 5))) (.v 17)) (.k 0))
private noncomputable def fr2176:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 16)) (.mul 2 (.v 14))) (.v 19))
private noncomputable def fr2177:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 9)) (.mul 20 (.v 10))) (.mul 3 (.v 0))) (.mul 6 (.v 7))) (.mul 2 (.v 5))) (.v 11)) (.mul 50 (.v 1))) (.mul 2 (.v 12)))
private noncomputable def fr2178:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.add (.add (.sub (.mul 14 (.v 9)) (.mul 9 (.v 13))) (.mul 12 (.v 10))) (.mul 10 (.v 0))) (.mul 8 (.v 7))) (.mul 11 (.v 5))) (.mul 24 (.v 11))) (.mul 24 (.v 1))) (.mul 12 (.v 12))) (.mul 12 (.v 4))) (.mul 12 (.v 14))) (.k 0)
private noncomputable def fr2179:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr2180:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.add (.sub (.mul 2 (.v 9)) (.v 10)) (.v 0)) (.v 7)) (.v 11)) (.mul 7 (.v 1))) (.v 8)) (.mul 2 (.v 14)))
private noncomputable def fr2181:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.mul 3 (.v 9)) (.mul 4 (.v 10))) (.mul 2 (.v 0))) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.mul 12 (.v 1)))
private noncomputable def fr2182:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 1)) (.mul 4 (.v 4))) (.mul 2 (.v 17))) (.v 11)) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def fr2183:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 4) (.v 16)) (.v 18)) (.k 0))
private noncomputable def fr2184:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 9) (.mul 1 (.v 5))) (.v 17)) (.k 0))
private noncomputable def fr2185:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 4)) (.v 16)) (.mul 2 (.v 15))) (.v 18))
private noncomputable def fr2186:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 7))) (.mul 3 (.v 2))) (.v 3))
private noncomputable def fr2187:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 11)) (.mul 4 (.v 3))) (.mul 3 (.v 6)))
private noncomputable def fr2188:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 12)) (.mul 6 (.v 13))) (.mul 9 (.v 1))) (.mul 6 (.v 14))) (.mul 3 (.v 8))) (.mul 5 (.v 15))) (.mul 86 (.v 7))) (.mul 28 (.v 17)))
private noncomputable def fr2189:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 9) (.v 18))) (.k 0))
private noncomputable def fr2190:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 27 (.v 0)) (.v 11)) (.mul 6 (.v 12))) (.mul 9 (.v 1))) (.mul 6 (.v 13))) (.mul 3 (.v 8))) (.mul 5 (.v 14))) (.mul 86 (.v 7))) (.mul 28 (.v 16)))
private noncomputable def fr2191:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 1)) (.v 7)) (.v 5)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr2192:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 1))) (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr2193:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 8))) (.v 16)))
private noncomputable def fr2194:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.sub (.neg (.k 8)) (.mul 3 (.v 15))) (.v 5)) (.v 16)) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr2195:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 11))) (.v 3))
private noncomputable def fr2196:FQ.R:=.le (.k 0) (.add (.k 1) (.v 3))
private noncomputable def fr2197:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 4))) (.v 16))
private noncomputable def fr2198:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 11))) (.mul 3 (.v 3))) (.v 4))
private noncomputable def fr2199:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr2200:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 20)) (.v 7)) (.v 10))
private noncomputable def fr2201:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 6)) (.mul 4 (.v 10))) (.mul 4 (.v 7))) (.v 20))
private noncomputable def fr2202:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 6))) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr2203:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 0)) (.v 7))
private noncomputable def fr2204:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 9) (.mul 2 (.v 5))) (.v 8)) (.v 13)) (.v 17)) (.v 5)) (.k 2))
private noncomputable def fr2205:FQ.R:=.le (.k 0) (.add (.k 1) (.v 4))
private noncomputable def fr2206:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.v 1)) (.mul 4 (.v 8))) (.mul 4 (.v 5))) (.v 17))
private noncomputable def fr2207:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 7))) (.v 16)))
private noncomputable def fr2208:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.add (.k 4) (.mul 3 (.v 18))) (.v 6)) (.v 0)) (.mul 3 (.v 7))) (.v 19))
private noncomputable def fr2209:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 0)) (.v 7))
private noncomputable def fr2210:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 4))
private noncomputable def fr2211:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 10) (.mul 2 (.v 5))) (.v 8)) (.v 14)) (.v 9)) (.v 5)))
private noncomputable def fr2212:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.v 18) (.mul 1 (.v 7))) (.v 17)))
private noncomputable def fr2213:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.v 0)) (.mul 2 (.v 16))) (.v 19))
private noncomputable def fr2214:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.sub (.mul (-2) (.v 0)) (.mul 4 (.v 2))) (.mul 2 (.v 14))) (.v 8)) (.v 5)) (.mul 2 (.v 6)))
private noncomputable def fr2215:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 1))) (.v 15))
private noncomputable def fr2216:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 3))
private noncomputable def frc0:List FQ.C:=[⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr100,fr101],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩]
private theorem frk1:FQ.allOk 1 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr114,fr70],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr70,fr114],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr100,fr101],[1,1]⟩,⟨[fr70,fr292],[1,1]⟩]
private theorem frk2:FQ.allOk 1 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr57,fr59,fr114],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr57,fr59,fr114],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr57,fr59,fr114],[1,1,1]⟩,⟨[fr57,fr59,fr114],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr70,fr63,fr679],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr57,fr59,fr114],[1,1,1]⟩,⟨[fr57,fr59,fr114],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩,⟨[fr70,fr487,fr174],[1,1,1]⟩]
private theorem frk3:FQ.allOk 2 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr679,fr680,fr681],[1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr70,fr174,fr680,fr853],[1,1,1,1]⟩,⟨[fr70,fr174,fr680,fr853],[1,1,1,1]⟩,⟨[fr679,fr680,fr681],[1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr0,fr516,fr63,fr209],[1,1,1,1]⟩,⟨[fr70,fr174,fr680,fr853],[1,1,1,1]⟩,⟨[fr0,fr68,fr362,fr363],[1,2,1,1]⟩,⟨[fr679,fr680,fr681],[1,1,1]⟩]
private theorem frk4:FQ.allOk 3 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr57,fr58,fr59,fr60,fr61],[2,1,2,1,1]⟩,⟨[fr62,fr63,fr64,fr65,fr66],[4,1,3,1,1]⟩,⟨[fr62,fr115,fr116,fr117,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr63,fr64,fr65,fr66],[4,1,3,1,1]⟩,⟨[fr62,fr115,fr116,fr117,fr118],[4,3,1,1,1]⟩,⟨[fr57,fr58,fr59,fr60,fr61],[2,1,2,1,1]⟩,⟨[fr401,fr59,fr402,fr58,fr403],[1,4,4,1,2]⟩,⟨[fr62,fr63,fr64,fr65,fr66],[4,1,3,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr57,fr58,fr59,fr60,fr61],[2,1,2,1,1]⟩,⟨[fr57,fr58,fr59,fr60,fr61],[2,1,2,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr62,fr115,fr494,fr462,fr118],[4,3,1,1,1]⟩,⟨[fr401,fr59,fr402,fr58,fr403],[1,4,4,1,2]⟩,⟨[fr57,fr58,fr59,fr60,fr61],[2,1,2,1,1]⟩,⟨[fr2129,fr2130],[1,1]⟩,⟨[fr57,fr58,fr496,fr2131],[1,1,1,1]⟩]
private theorem frk5:FQ.allOk 4 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr57,fr189,fr137,fr190,fr59,fr191],[1,4,1,3,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr57,fr189,fr137,fr190,fr59,fr191],[1,4,1,3,1,1]⟩,⟨[fr590,fr591,fr592],[1,3,1]⟩,⟨[fr590,fr591,fr592],[1,3,1]⟩,⟨[fr57,fr781,fr59,fr782,fr71,fr783],[3,1,3,1,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr57,fr781,fr59,fr782,fr71,fr783],[3,1,3,1,1,1]⟩,⟨[fr590,fr591,fr592],[1,3,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr67,fr68,fr69,fr70,fr71,fr72],[1,4,4,2,1,1]⟩,⟨[fr401,fr496,fr269,fr58,fr2029,fr1179],[1,4,4,1,2,4]⟩,⟨[fr57,fr280,fr100,fr281,fr193,fr69],[2,1,2,1,4,4]⟩,⟨[fr401,fr496,fr269,fr58,fr2029,fr1179],[1,4,4,1,2,4]⟩,⟨[fr401,fr496,fr269,fr58,fr2029,fr1179],[1,4,4,1,2,4]⟩]
private theorem frk6:FQ.allOk 5 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr57,fr280,fr100,fr281,fr69,fr276,fr282],[2,1,10,1,4,4,4]⟩,⟨[fr57,fr280,fr100,fr281,fr69,fr276,fr282],[2,1,10,1,4,4,4]⟩,⟨[fr57,fr280,fr100,fr281,fr69,fr276,fr282],[2,1,10,1,4,4,4]⟩,⟨[fr524,fr525,fr131,fr526,fr63,fr209,fr527],[3,1,3,3,3,3,2]⟩,⟨[fr501,fr602,fr193,fr1024,fr494,fr892,fr1025],[1,1,4,4,3,1,4]⟩,⟨[fr501,fr602,fr193,fr1024,fr494,fr892,fr1025],[1,1,4,4,3,1,4]⟩]
private theorem frk7:FQ.allOk 6 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr67,fr269,fr270,fr68,fr69,fr271,fr93,fr272],[1,8,6,6,4,1,1,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr67,fr269,fr270,fr68,fr69,fr271,fr93,fr272],[1,8,6,6,4,1,1,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr67,fr269,fr270,fr68,fr69,fr271,fr93,fr272],[1,8,6,6,4,1,1,2]⟩,⟨[fr67,fr269,fr270,fr68,fr69,fr271,fr93,fr272],[1,8,6,6,4,1,1,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr0,fr1,fr193,fr131,fr327,fr330,fr312,fr116],[4,1,2,1,4,1,2,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr73,fr74,fr694,fr78,fr522,fr81,fr82,fr695],[1,4,4,8,2,2,5,4]⟩,⟨[fr73,fr74,fr21,fr63,fr209,fr522,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr0,fr1,fr131,fr623,fr12,fr14,fr116,fr784],[4,1,1,2,4,2,2,1]⟩,⟨[fr73,fr74,fr694,fr78,fr522,fr81,fr82,fr695],[1,4,4,8,2,2,5,4]⟩,⟨[fr73,fr74,fr21,fr63,fr209,fr522,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr0,fr1,fr131,fr623,fr12,fr14,fr116,fr784],[4,1,1,2,4,2,2,1]⟩,⟨[fr73,fr74,fr694,fr78,fr522,fr81,fr82,fr695],[1,4,4,8,2,2,5,4]⟩,⟨[fr73,fr74,fr21,fr63,fr209,fr522,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr0,fr1,fr131,fr862,fr21,fr14,fr116,fr63],[4,1,4,4,4,2,2,1]⟩,⟨[fr73,fr74,fr63,fr694,fr78,fr79,fr82,fr695],[1,4,2,4,8,2,5,4]⟩,⟨[fr73,fr74,fr63,fr694,fr78,fr79,fr82,fr695],[1,4,2,4,8,2,5,4]⟩,⟨[fr67,fr269,fr270,fr68,fr69,fr271,fr93,fr272],[1,8,6,6,4,1,1,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr524,fr63,fr1334,fr40,fr130,fr1335,fr1336,fr1337],[1,1,1,1,1,1,1,1]⟩,⟨[fr0,fr516,fr137,fr1339,fr1348,fr1349,fr271,fr1350],[1,1,1,3,1,1,1,1]⟩,⟨[fr0,fr1,fr131,fr623,fr12,fr14,fr116,fr784],[4,1,1,2,4,2,2,1]⟩,⟨[fr73,fr74,fr694,fr78,fr522,fr81,fr82,fr695],[1,4,4,8,2,2,5,4]⟩,⟨[fr0,fr516,fr137,fr1339,fr1348,fr1349,fr271,fr1350],[1,1,1,3,1,1,1,1]⟩,⟨[fr0,fr1,fr131,fr623,fr12,fr14,fr116,fr784],[4,1,1,2,4,2,2,1]⟩,⟨[fr73,fr74,fr694,fr78,fr522,fr81,fr82,fr695],[1,4,4,8,2,2,5,4]⟩,⟨[fr73,fr74,fr21,fr63,fr209,fr522,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr73,fr74,fr63,fr694,fr78,fr79,fr82,fr695],[1,4,2,4,8,2,5,4]⟩,⟨[fr0,fr1,fr131,fr623,fr12,fr14,fr116,fr784],[4,1,1,2,4,2,2,1]⟩,⟨[fr67,fr1884,fr1885,fr208,fr1886,fr68,fr69,fr70],[1,1,4,8,2,2,8,6]⟩]
private theorem frk8:FQ.allOk 7 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩,⟨[fr1961,fr193,fr1962,fr1963,fr1964,fr1965],[1,1,1,1,1,1]⟩,⟨[fr73,fr74,fr21,fr63,fr94,fr79,fr82,fr95],[1,4,2,2,4,2,3,2]⟩]
private theorem frk9:FQ.allOk 7 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr73,fr74,fr265,fr283,fr351,fr79,fr235,fr81,fr82],[1,4,1,1,1,2,2,1,1]⟩,⟨[fr73,fr74,fr265,fr283,fr351,fr79,fr235,fr81,fr82],[1,4,1,1,1,2,2,1,1]⟩,⟨[fr375,fr376,fr377,fr378,fr379,fr380,fr193],[1,2,1,4,8,4,4]⟩,⟨[fr501,fr602,fr40,fr603,fr21,fr604,fr494,fr605,fr7],[1,1,4,4,4,4,3,1,4]⟩,⟨[fr501,fr602,fr494,fr892,fr193,fr883,fr893,fr894],[1,1,3,1,4,4,2,2]⟩,⟨[fr375,fr59,fr507,fr1059,fr1060,fr1061,fr462,fr131,fr21],[1,4,3,3,2,4,6,3,3]⟩,⟨[fr501,fr602,fr494,fr892,fr193,fr1343,fr454,fr1344],[1,1,3,1,4,2,4,2]⟩,⟨[fr67,fr1884,fr1885,fr7,fr1886,fr2034,fr68,fr69,fr70],[1,1,4,8,2,8,2,8,6]⟩]
private theorem frk10:FQ.allOk 8 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr73,fr74,fr265,fr18,fr266,fr267,fr79,fr81,fr82,fr268],[1,4,1,1,1,1,2,1,2,1]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr284,fr79,fr81,fr82,fr285],[1,4,1,1,2,1,2,1,3,2]⟩,⟨[fr73,fr74,fr265,fr18,fr266,fr267,fr79,fr81,fr82,fr268],[1,4,1,1,1,1,2,1,2,1]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr284,fr79,fr81,fr82,fr285],[1,4,1,1,2,1,2,1,3,2]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr284,fr79,fr81,fr82,fr285],[1,4,1,1,2,1,2,1,3,2]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr361,fr79,fr81,fr82,fr285],[1,4,2,1,6,1,2,2,5,4]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr284,fr79,fr81,fr82,fr285],[1,4,1,1,2,1,2,1,3,2]⟩,⟨[fr0,fr1,fr488,fr21,fr489,fr43,fr12,fr14,fr490,fr491],[4,1,8,1,6,4,4,2,1,2]⟩,⟨[fr0,fr1,fr488,fr21,fr489,fr43,fr12,fr14,fr490,fr491],[4,1,8,1,6,4,4,2,1,2]⟩,⟨[fr0,fr1,fr488,fr21,fr489,fr43,fr12,fr14,fr490,fr491],[4,1,8,1,6,4,4,2,1,2]⟩,⟨[fr0,fr1,fr488,fr21,fr489,fr43,fr12,fr14,fr490,fr491],[4,1,8,1,6,4,4,2,1,2]⟩,⟨[fr0,fr878,fr879,fr880,fr312,fr1004,fr1020,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr312,fr1004,fr1020,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr312,fr1004,fr1020,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr375,fr496,fr1026,fr1178,fr1179,fr1180,fr854,fr138,fr21,fr18],[1,4,3,3,4,2,4,6,3,3]⟩,⟨[fr0,fr878,fr879,fr880,fr312,fr1004,fr1020,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr73,fr74,fr265,fr18,fr266,fr267,fr79,fr81,fr82,fr268],[1,4,1,1,1,1,2,1,2,1]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr361,fr79,fr81,fr82,fr285],[1,4,2,1,6,1,2,2,5,4]⟩,⟨[fr73,fr74,fr265,fr283,fr78,fr284,fr79,fr81,fr82,fr285],[1,4,1,1,2,1,2,1,3,2]⟩,⟨[fr501,fr189,fr1338,fr1339,fr1340,fr893,fr575,fr1341,fr1342],[1,4,3,4,1,2,4,2,1]⟩,⟨[fr0,fr1,fr193,fr488,fr42,fr1361,fr43,fr1362,fr1363,fr1364],[4,1,2,8,6,1,5,5,1,2]⟩,⟨[fr0,fr1,fr488,fr21,fr489,fr43,fr12,fr14,fr490,fr491],[4,1,8,1,6,4,4,2,1,2]⟩,⟨[fr1794,fr193,fr1928,fr1929,fr131,fr139,fr1930,fr332],[2,2,1,1,2,2,2,2]⟩,⟨[fr401,fr496,fr1026,fr192,fr2039,fr2040,fr1179,fr1339,fr2041,fr2042],[4,16,2,16,1,8,16,2,1,4]⟩]
private theorem frk11:FQ.allOk 9 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr2,fr193,fr21,fr288,fr289,fr290,fr291,fr129,fr116],[4,1,2,2,1,2,1,2,4,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr1,fr193,fr131,fr1314,fr1315,fr1316,fr80,fr7,fr116,fr1317],[4,1,2,1,4,1,2,4,2,2,2]⟩,⟨[fr1325,fr192,fr1326,fr7,fr1327,fr25,fr44,fr12,fr1328,fr1329],[1,4,1,2,4,2,2,4,2,2]⟩,⟨[fr1325,fr192,fr1326,fr18,fr1330,fr1327,fr25,fr44,fr1328,fr1329],[1,4,1,2,4,4,6,2,2,2]⟩,⟨[fr0,fr1,fr2,fr21,fr288,fr289,fr14,fr291,fr1392,fr129,fr116],[4,1,2,1,2,1,2,4,2,2,2]⟩,⟨[fr1325,fr192,fr1326,fr18,fr1330,fr1327,fr25,fr44,fr1328,fr1329],[1,4,1,2,4,4,6,2,2,2]⟩,⟨[fr0,fr1,fr1610,fr7,fr25,fr807,fr1702,fr14,fr1703],[4,1,2,4,3,2,4,2,1]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr1794,fr312,fr1795,fr1796,fr131,fr129,fr291,fr1797,fr332],[2,2,1,1,2,2,4,2,2]⟩,⟨[fr73,fr74,fr1617,fr18,fr1887,fr78,fr79,fr81,fr82,fr285,fr1888],[1,4,2,4,1,3,2,1,3,2,1]⟩,⟨[fr1940,fr40,fr1941,fr443,fr1942,fr1385,fr129,fr854,fr1943],[1,2,2,1,1,2,1,2,2]⟩,⟨[fr1940,fr40,fr1941,fr43,fr1944,fr1385,fr1056,fr1702,fr1943],[1,2,2,1,1,2,1,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr58,fr312,fr1004,fr1952,fr1702,fr881,fr883],[2,1,1,4,2,2,4,2,4,4,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr1940,fr40,fr1941,fr43,fr1944,fr1385,fr1056,fr1702,fr1943],[1,2,2,1,1,2,1,2,2]⟩,⟨[fr1940,fr40,fr1941,fr43,fr1960,fr1385,fr1056,fr1702,fr1943],[1,2,2,1,1,2,1,2,2]⟩,⟨[fr0,fr878,fr879,fr880,fr1003,fr148,fr1004,fr881,fr883],[2,1,1,2,2,2,2,2,2]⟩,⟨[fr73,fr74,fr1617,fr18,fr1887,fr78,fr79,fr81,fr82,fr285,fr1888],[1,4,2,4,1,3,2,1,3,2,1]⟩]
private theorem frk12:FQ.allOk 10 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr73,fr74,fr96,fr97,fr98,fr99,fr78,fr79,fr80,fr82,fr83],[2,8,2,1,2,4,2,4,4,5,3]⟩,⟨[fr0,fr134,fr135,fr136,fr137,fr42,fr44,fr138,fr139,fr140,fr141,fr56],[252,21,180,9,14,48,252,103,482,617,17,8]⟩,⟨[fr0,fr134,fr131,fr135,fr136,fr42,fr44,fr138,fr139,fr140,fr63,fr141],[168,14,26,120,6,16,168,68,288,402,7,9]⟩,⟨[fr73,fr74,fr96,fr97,fr98,fr99,fr78,fr79,fr80,fr82,fr83],[2,8,2,1,2,4,2,4,4,5,3]⟩,⟨[fr0,fr134,fr131,fr135,fr136,fr42,fr44,fr138,fr139,fr140,fr63,fr141],[168,14,26,120,6,16,168,68,288,402,7,9]⟩,⟨[fr0,fr134,fr135,fr40,fr137,fr42,fr129,fr92,fr63,fr18,fr141],[12,1,9,6,2,2,12,12,8,32,2]⟩,⟨[fr0,fr134,fr135,fr40,fr137,fr42,fr129,fr92,fr63,fr18,fr141],[12,1,9,6,2,2,12,12,8,32,2]⟩,⟨[fr0,fr1,fr2,fr21,fr18,fr25,fr799,fr800,fr14,fr801,fr195,fr116],[4,1,4,4,1,4,4,1,2,4,2,2]⟩,⟨[fr0,fr134,fr131,fr135,fr136,fr40,fr137,fr42,fr44,fr139,fr140,fr141],[252,21,32,180,9,95,14,24,252,474,617,17]⟩,⟨[fr0,fr878,fr879,fr880,fr312,fr881,fr80,fr882,fr883,fr884],[2,1,1,2,2,2,2,1,2,1]⟩,⟨[fr501,fr995,fr378,fr996,fr997,fr742,fr998,fr999,fr1000],[1,4,3,4,8,4,1,8,4]⟩,⟨[fr501,fr995,fr378,fr996,fr997,fr742,fr998,fr999,fr1000],[1,4,3,4,8,4,1,8,4]⟩,⟨[fr375,fr507,fr1150,fr1151,fr21,fr1156,fr1153,fr1157,fr1100,fr291],[1,3,1,1,1,2,3,2,2,2]⟩,⟨[fr0,fr134,fr135,fr40,fr137,fr42,fr129,fr92,fr63,fr18,fr141],[12,1,9,6,2,2,12,12,8,32,2]⟩,⟨[fr0,fr134,fr488,fr135,fr40,fr496,fr42,fr44,fr711,fr63,fr18,fr56],[12,1,92,9,34,6,74,12,12,14,24,24]⟩,⟨[fr0,fr134,fr135,fr40,fr137,fr42,fr129,fr92,fr63,fr18,fr141],[12,1,9,6,2,2,12,12,8,32,2]⟩,⟨[fr0,fr134,fr135,fr40,fr137,fr42,fr44,fr711,fr140,fr63,fr141],[12,1,9,6,2,2,12,12,32,8,2]⟩,⟨[fr73,fr74,fr1617,fr1903,fr1904,fr79,fr81,fr82,fr285,fr1888],[3,12,4,1,2,6,2,6,3,2]⟩,⟨[fr501,fr1724,fr2082,fr195,fr2083,fr1024,fr2084,fr1339,fr2085,fr379,fr854],[3,8,4,48,11,12,48,1,3,12,16]⟩]
private theorem frk13:FQ.allOk 11 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr73,fr74,fr21,fr75,fr76,fr77,fr78,fr79,fr80,fr81,fr82,fr83,fr84],[2,8,4,2,1,1,3,4,4,1,5,3,1]⟩,⟨[fr0,fr134,fr131,fr135,fr136,fr293,fr42,fr44,fr153,fr294,fr139,fr133,fr18],[648,54,60,408,28,25,102,648,75,136,1212,288,1436]⟩,⟨[fr0,fr302,fr303,fr304,fr32,fr305,fr137,fr270,fr43,fr306,fr92,fr7,fr21],[120,2,10,80,95,5,94,34,116,110,120,100,242]⟩,⟨[fr73,fr74,fr21,fr75,fr76,fr77,fr78,fr79,fr80,fr81,fr82,fr83,fr84],[2,8,4,2,1,1,3,4,4,1,5,3,1]⟩,⟨[fr0,fr59,fr176,fr178,fr450,fr40,fr181,fr451,fr125,fr235,fr129,fr99,fr452],[204,32,17,148,5,22,24,32,204,67,402,517,13]⟩,⟨[fr0,fr302,fr303,fr304,fr32,fr58,fr270,fr43,fr462,fr92,fr63,fr21,fr463],[60,2,5,45,10,10,14,56,44,60,30,122,10]⟩,⟨[fr0,fr302,fr303,fr304,fr32,fr305,fr137,fr270,fr43,fr306,fr92,fr7,fr21],[120,2,10,80,95,5,94,34,116,110,120,100,242]⟩,⟨[fr0,fr302,fr303,fr304,fr32,fr137,fr270,fr43,fr133,fr92,fr63,fr21,fr463],[120,3,10,90,45,91,26,114,10,120,50,243,45]⟩,⟨[fr524,fr409,fr1026,fr1027,fr1028,fr18,fr1029,fr1030,fr1031,fr1032,fr80],[2,1,3,1,1,1,2,3,2,2,2]⟩,⟨[fr375,fr507,fr1150,fr1151,fr1152,fr21,fr129,fr1153,fr1154,fr1100,fr1155,fr291],[1,3,2,2,2,1,4,3,2,6,2,4]⟩,⟨[fr524,fr409,fr1026,fr1027,fr1028,fr18,fr1029,fr1030,fr1031,fr1032,fr80],[2,1,3,1,1,1,2,3,2,2,2]⟩,⟨[fr0,fr134,fr131,fr135,fr32,fr40,fr42,fr43,fr44,fr711,fr140,fr141,fr500],[24,2,2,18,19,14,4,26,24,24,60,3,19]⟩,⟨[fr73,fr74,fr21,fr1303,fr1304,fr1305,fr79,fr1306,fr82,fr95,fr393],[1,4,1,4,2,4,2,4,2,1,2]⟩,⟨[fr0,fr302,fr303,fr304,fr32,fr305,fr137,fr270,fr43,fr306,fr92,fr7,fr21],[120,2,10,80,95,5,94,34,116,110,120,100,242]⟩,⟨[fr0,fr1,fr1384,fr148,fr474,fr1385,fr10,fr12,fr999,fr14,fr1386,fr1387],[4,1,2,1,2,2,2,2,4,2,2,1]⟩,⟨[fr0,fr302,fr303,fr304,fr32,fr305,fr137,fr270,fr43,fr306,fr92,fr7,fr21],[120,2,10,80,95,5,94,34,116,110,120,100,242]⟩,⟨[fr73,fr74,fr1617,fr1618,fr148,fr52,fr78,fr1619,fr522,fr82,fr285],[3,12,6,4,12,6,6,4,6,9,6]⟩,⟨[fr524,fr1620,fr454,fr1621,fr1622,fr16,fr1623,fr1624,fr25,fr10,fr1625,fr1626,fr1627],[12,3,12,4,3,6,12,12,18,6,8,6,6]⟩,⟨[fr0,fr1,fr1610,fr129,fr25,fr474,fr999,fr14,fr459,fr1788,fr1703],[4,1,2,4,3,2,4,2,4,4,1]⟩,⟨[fr524,fr1704,fr131,fr1802,fr1803,fr21,fr1708,fr1804,fr1018,fr1805,fr291,fr462,fr59],[2,1,2,1,1,1,1,2,2,2,2,1,1]⟩]
private theorem frk14:FQ.allOk 12 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr67,fr40,fr273,fr25,fr4,fr274,fr9,fr68,fr10,fr69,fr275,fr92,fr276,fr277],[13,96,8,20,66,6,4,376,96,52,72,222,63,13]⟩,⟨[fr67,fr40,fr273,fr25,fr4,fr274,fr9,fr68,fr10,fr69,fr275,fr92,fr276,fr277],[13,96,8,20,66,6,4,376,96,52,72,222,63,13]⟩,⟨[fr67,fr40,fr273,fr25,fr4,fr274,fr9,fr68,fr10,fr69,fr275,fr92,fr276,fr277],[13,96,8,20,66,6,4,376,96,52,72,222,63,13]⟩,⟨[fr67,fr40,fr273,fr25,fr4,fr274,fr9,fr68,fr10,fr69,fr275,fr92,fr276,fr277],[13,96,8,20,66,6,4,376,96,52,72,222,63,13]⟩,⟨[fr0,fr1,fr193,fr324,fr325,fr326,fr21,fr327,fr153,fr328,fr195,fr116,fr148,fr329],[76,16,32,1,8,1,6,64,12,16,74,33,33,1]⟩,⟨[fr67,fr40,fr273,fr4,fr274,fr9,fr68,fr69,fr352,fr153,fr92,fr276,fr353,fr277],[34,168,14,120,6,16,424,136,26,168,402,27,9,34]⟩,⟨[fr67,fr40,fr273,fr4,fr274,fr9,fr68,fr69,fr352,fr153,fr92,fr276,fr353,fr277],[34,168,14,120,6,16,424,136,26,168,402,27,9,34]⟩,⟨[fr67,fr453,fr312,fr454,fr455,fr456,fr457,fr458,fr459,fr328,fr460,fr59,fr461],[3,1,4,16,6,8,3,6,6,4,4,6,3]⟩,⟨[fr0,fr1,fr689,fr148,fr690,fr691,fr49,fr125,fr12,fr14,fr692,fr116,fr693],[12,3,2,4,1,2,4,10,20,6,4,10,3]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr810,fr270,fr43,fr811,fr7,fr117,fr63,fr21,fr701],[120,3,10,10,90,60,26,114,60,90,91,35,243,60]⟩]
private theorem frk15:FQ.allOk 13 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr73,fr248,fr278,fr148,fr23,fr28,fr78,fr11,fr69,fr79,fr132,fr166,fr279,fr95],[6,13,2,2,18,4,40,24,28,12,24,60,3,13]⟩,⟨[fr73,fr248,fr278,fr148,fr23,fr28,fr78,fr11,fr69,fr79,fr132,fr166,fr279,fr95],[6,13,2,2,18,4,40,24,28,12,24,60,3,13]⟩,⟨[fr73,fr248,fr137,fr297,fr298,fr25,fr87,fr9,fr10,fr79,fr132,fr81,fr0,fr16,fr95],[45,45,60,6,20,20,180,52,228,90,240,182,100,486,45]⟩,⟨[fr73,fr248,fr137,fr297,fr298,fr87,fr63,fr18,fr9,fr153,fr79,fr182,fr0,fr16,fr95],[5,5,40,2,5,45,44,10,14,56,10,60,30,122,5]⟩,⟨[fr73,fr248,fr137,fr297,fr298,fr87,fr18,fr9,fr10,fr174,fr79,fr182,fr0,fr16,fr95],[5,5,40,2,5,45,10,14,56,44,10,60,30,122,5]⟩,⟨[fr73,fr248,fr278,fr148,fr23,fr28,fr78,fr11,fr69,fr79,fr132,fr166,fr279,fr95],[6,13,2,2,18,4,40,24,28,12,24,60,3,13]⟩,⟨[fr73,fr248,fr278,fr148,fr23,fr28,fr78,fr11,fr69,fr79,fr132,fr166,fr279,fr95],[6,13,2,2,18,4,40,24,28,12,24,60,3,13]⟩,⟨[fr73,fr248,fr137,fr297,fr298,fr87,fr63,fr18,fr9,fr153,fr79,fr182,fr0,fr16,fr95],[5,5,40,2,5,45,44,10,14,56,10,60,30,122,5]⟩,⟨[fr73,fr248,fr137,fr297,fr298,fr87,fr9,fr10,fr79,fr132,fr81,fr0,fr16,fr95,fr338],[175,175,260,24,80,720,268,912,350,960,748,410,1944,175,20]⟩,⟨[fr73,fr248,fr137,fr278,fr23,fr349,fr63,fr28,fr350,fr110,fr79,fr208,fr32,fr279,fr95],[7,7,308,28,240,12,136,32,52,336,14,604,804,18,7]⟩,⟨[fr73,fr248,fr137,fr297,fr298,fr87,fr360,fr9,fr10,fr352,fr79,fr208,fr81,fr16,fr95],[35,35,1540,18,140,1200,60,196,1644,260,70,2840,806,3678,35]⟩,⟨[fr73,fr248,fr137,fr278,fr23,fr349,fr28,fr78,fr11,fr350,fr174,fr79,fr166,fr279,fr95],[7,7,308,28,240,12,32,604,336,52,136,14,804,18,7]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr137,fr270,fr378,fr139,fr699,fr700,fr21,fr701,fr702],[120,3,10,10,90,91,26,270,114,60,25,243,120,60]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr270,fr378,fr43,fr699,fr117,fr700,fr21,fr701,fr702],[120,3,10,10,90,26,270,114,60,91,25,243,120,60]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr270,fr378,fr43,fr462,fr699,fr703,fr700,fr701,fr702],[120,3,10,10,90,26,270,114,91,60,243,25,120,60]⟩,⟨[fr0,fr1,fr366,fr367,fr21,fr368,fr58,fr704,fr181,fr125,fr14,fr275,fr129,fr25,fr705],[740,95,9,30,30,270,83,380,78,342,190,400,870,729,380]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr270,fr43,fr710,fr711,fr117,fr63,fr21,fr701,fr702],[120,3,10,10,90,26,114,15,90,91,65,243,30,15]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr137,fr270,fr43,fr699,fr711,fr7,fr21,fr701,fr702],[240,6,20,20,180,182,52,228,95,50,390,486,190,95]⟩,⟨[fr0,fr134,fr131,fr135,fr40,fr496,fr730,fr43,fr44,fr699,fr63,fr18,fr731,fr702],[12,1,4,9,10,6,2,12,12,6,2,24,12,6]⟩,⟨[fr0,fr1,fr324,fr18,fr325,fr58,fr312,fr704,fr215,fr10,fr493,fr92,fr63,fr148,fr758],[36,3,2,8,18,14,12,12,4,24,6,12,19,48,12]⟩,⟨[fr0,fr1,fr324,fr18,fr325,fr326,fr229,fr787,fr125,fr10,fr12,fr14,fr185,fr329,fr788],[304,34,14,26,120,6,41,16,370,168,136,68,402,9,41]⟩,⟨[fr73,fr74,fr674,fr675,fr677,fr63,fr1355,fr215,fr322,fr78,fr125,fr209,fr79,fr148,fr1356],[35,20,3,10,90,161,60,31,5,70,114,200,70,243,60]⟩,⟨[fr0,fr1,fr324,fr18,fr325,fr326,fr229,fr787,fr125,fr10,fr12,fr14,fr185,fr329,fr788],[304,34,14,26,120,6,41,16,370,168,136,68,402,9,41]⟩,⟨[fr73,fr74,fr96,fr16,fr1379,fr153,fr49,fr1380,fr782,fr522,fr1381,fr82,fr1356,fr1382],[2,8,3,4,3,6,6,2,6,4,6,4,2,2]⟩,⟨[fr73,fr74,fr96,fr16,fr1379,fr1383,fr49,fr1380,fr522,fr1381,fr82,fr1356,fr1382],[2,8,3,4,3,6,12,2,4,6,4,2,2]⟩,⟨[fr0,fr1,fr324,fr325,fr326,fr229,fr215,fr125,fr10,fr12,fr447,fr14,fr185,fr329,fr788],[304,34,14,120,6,41,16,370,168,136,26,68,402,9,41]⟩,⟨[fr0,fr1,fr366,fr367,fr21,fr368,fr58,fr704,fr181,fr125,fr14,fr275,fr129,fr25,fr705],[740,95,9,30,30,270,83,380,78,342,190,400,870,729,380]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr137,fr270,fr43,fr699,fr711,fr7,fr21,fr701,fr702],[240,6,20,20,180,182,52,228,95,50,390,486,190,95]⟩,⟨[fr0,fr302,fr303,fr40,fr304,fr270,fr43,fr710,fr711,fr117,fr63,fr21,fr701,fr702],[120,3,10,10,90,26,114,15,90,91,65,243,30,15]⟩,⟨[fr0,fr134,fr135,fr40,fr496,fr42,fr52,fr43,fr44,fr699,fr140,fr731,fr702,fr141],[36,3,27,26,10,10,4,60,36,18,80,36,18,2]⟩,⟨[fr67,fr40,fr468,fr1879,fr312,fr1894,fr1895,fr18,fr1896,fr1897,fr68,fr10,fr69,fr92,fr1898],[375,3360,235,862,1802,36,280,442,2400,120,6430,3288,2362,7356,140]⟩,⟨[fr73,fr74,fr1617,fr1903,fr7,fr1969,fr1970,fr1971,fr1972,fr1973,fr1702,fr79,fr1974,fr229,fr1975],[1,4,3,1,2,9,4,4,6,12,12,2,9,4,3]⟩,⟨[fr73,fr74,fr1617,fr1903,fr7,fr1969,fr1970,fr1971,fr1980,fr1973,fr1702,fr79,fr1974,fr229,fr1975],[1,4,3,1,2,9,4,4,6,12,12,2,9,4,3]⟩]
private theorem frk16:FQ.allOk 14 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr67,fr40,fr2,fr85,fr86,fr25,fr87,fr88,fr89,fr90,fr68,fr10,fr69,fr91,fr92,fr93],[130,456,74,7,38,60,331,11,74,68,904,442,372,74,974,130]⟩,⟨[fr0,fr34,fr35,fr36,fr131,fr37,fr49,fr51,fr42,fr44,fr132,fr53,fr133,fr58,fr18,fr55],[120,60,3,10,10,90,45,60,26,114,120,60,91,50,243,45]⟩,⟨[fr0,fr34,fr35,fr36,fr131,fr37,fr49,fr51,fr42,fr44,fr132,fr53,fr133,fr58,fr18,fr55],[120,60,3,10,10,90,45,60,26,114,120,60,91,50,243,45]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr286,fr18,fr8,fr110,fr13,fr287,fr153,fr116,fr16,fr246],[76,16,32,32,1,8,1,6,32,12,32,80,74,33,33,1]⟩,⟨[fr67,fr40,fr2,fr85,fr86,fr87,fr137,fr295,fr89,fr9,fr10,fr296,fr91,fr59,fr101,fr16],[30,120,60,2,10,80,65,5,60,34,6,110,60,160,34,242]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr300,fr0,fr25,fr89,fr28,fr11,fr91,fr59,fr166,fr301,fr93],[16,204,32,17,148,5,35,54,32,24,204,32,434,549,29,16]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr58,fr7,fr8,fr9,fr11,fr13,fr166,fr63,fr16,fr307],[24,3,6,6,1,9,5,6,6,5,12,6,23,17,24,1]⟩,⟨[fr0,fr1,fr2,fr193,fr237,fr238,fr239,fr335,fr8,fr215,fr10,fr13,fr336,fr195,fr148,fr337],[21992,2540,5080,5080,69,986,8307,567,5080,2566,11694,5080,14204,29078,26568,530]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr286,fr58,fr18,fr8,fr9,fr11,fr13,fr153,fr92,fr246],[436,16,32,32,31,268,11,77,106,32,40,372,32,814,1003,51]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr58,fr7,fr8,fr9,fr245,fr11,fr13,fr166,fr63,fr16],[24,3,6,6,1,9,4,6,6,4,2,12,6,24,17,24]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr139,fr89,fr28,fr69,fr350,fr110,fr91,fr174,fr21,fr32,fr93],[5,12,6,1,9,6,6,2,8,4,12,6,4,9,24,5]⟩,⟨[fr73,fr74,fr358,fr297,fr298,fr87,fr63,fr89,fr9,fr94,fr352,fr153,fr359,fr79,fr235,fr16],[95,260,60,3,10,90,281,60,26,500,10,114,60,190,350,243]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr139,fr89,fr28,fr11,fr350,fr91,fr174,fr101,fr21,fr32,fr93],[3,12,6,1,9,6,6,2,12,4,6,12,4,11,24,3]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr137,fr0,fr139,fr89,fr28,fr11,fr350,fr364,fr91,fr21,fr32],[3,12,6,1,9,6,4,6,6,2,12,4,9,6,5,24]⟩,⟨[fr0,fr134,fr135,fr32,fr40,fr496,fr42,fr52,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,9,2,10,6,4,2,16,12,6,24,12,6,2]⟩,⟨[fr73,fr74,fr358,fr278,fr520,fr23,fr63,fr139,fr89,fr28,fr11,fr209,fr521,fr522,fr32,fr523],[14,44,6,1,268,9,106,6,6,206,12,68,6,28,24,68]⟩,⟨[fr0,fr134,fr135,fr32,fr40,fr496,fr42,fr52,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,9,2,10,6,4,2,16,12,6,24,12,6,2]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr131,fr181,fr98,fr125,fr599,fr600,fr137,fr25,fr601],[30,120,3,10,90,61,31,5,114,30,60,95,243,60]⟩,⟨[fr0,fr134,fr135,fr32,fr40,fr496,fr42,fr52,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,9,2,10,6,4,2,16,12,6,24,12,6,2]⟩,⟨[fr0,fr134,fr135,fr32,fr40,fr496,fr42,fr52,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,9,2,10,6,4,2,16,12,6,24,12,6,2]⟩,⟨[fr501,fr58,fr119,fr598,fr21,fr122,fr131,fr181,fr125,fr599,fr600,fr137,fr25,fr601],[30,120,3,10,10,90,61,26,114,30,60,95,243,60]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr229,fr369,fr785,fr719,fr44,fr125,fr12,fr493,fr25,fr786,fr373],[308,47,2,10,80,82,5,60,34,254,116,128,94,242,60,97]⟩,⟨[fr0,fr302,fr303,fr304,fr305,fr793,fr378,fr43,fr462,fr497,fr700,fr21,fr794,fr499,fr463],[120,2,10,80,5,34,270,116,94,60,25,242,120,60,15]⟩,⟨[fr0,fr1,fr366,fr367,fr21,fr368,fr181,fr795,fr125,fr12,fr796,fr14,fr129,fr25,fr705,fr797],[604,91,6,20,20,180,52,41,228,405,120,182,663,486,281,120]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr286,fr18,fr8,fr110,fr14,fr287,fr798,fr153,fr116,fr16],[64,13,26,1,2,8,1,2,26,12,26,68,26,62,25,29]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr58,fr7,fr8,fr90,fr11,fr14,fr798,fr166,fr63,fr16],[24,3,6,1,4,9,4,6,6,2,12,6,6,24,17,24]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr286,fr58,fr8,fr9,fr11,fr352,fr14,fr798,fr92,fr63,fr246],[1320,144,288,62,552,6,116,288,112,744,74,288,288,1842,607,81]⟩,⟨[fr67,fr40,fr273,fr25,fr4,fr274,fr9,fr1296,fr68,fr10,fr1297,fr275,fr92,fr276,fr1298,fr277],[13,96,8,20,66,6,4,52,376,96,26,124,222,63,26,13]⟩,⟨[fr0,fr1,fr193,fr324,fr18,fr325,fr326,fr21,fr1295,fr153,fr796,fr328,fr195,fr116,fr148,fr797],[64,13,26,1,2,8,1,2,52,12,26,68,62,25,29,26]⟩,⟨[fr0,fr1,fr193,fr324,fr325,fr326,fr58,fr21,fr215,fr1295,fr10,fr796,fr195,fr185,fr797,fr329],[436,16,32,31,268,11,77,106,40,64,372,32,814,1003,32,51]⟩,⟨[fr0,fr1,fr193,fr324,fr18,fr325,fr58,fr312,fr215,fr1295,fr10,fr796,fr92,fr63,fr148,fr797],[24,3,6,1,4,9,4,6,2,12,12,6,24,17,24,6]⟩,⟨[fr73,fr74,fr358,fr278,fr520,fr23,fr63,fr139,fr89,fr28,fr11,fr209,fr521,fr522,fr32,fr523],[14,44,6,1,268,9,106,6,6,206,12,68,6,28,24,68]⟩,⟨[fr0,fr134,fr135,fr32,fr40,fr496,fr42,fr52,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,9,2,10,6,4,2,16,12,6,24,12,6,2]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr229,fr369,fr785,fr719,fr44,fr125,fr12,fr493,fr25,fr786,fr373],[308,47,2,10,80,82,5,60,34,254,116,128,94,242,60,97]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr229,fr369,fr785,fr181,fr44,fr125,fr12,fr493,fr25,fr786,fr373],[308,47,2,10,80,82,5,60,34,254,116,128,94,242,60,97]⟩,⟨[fr0,fr134,fr131,fr135,fr32,fr40,fr496,fr42,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,4,9,2,10,6,2,16,12,6,24,12,6,2]⟩]
private theorem frk17:FQ.allOk 15 frc17=true:=by decide +kernel
private noncomputable def frc18:List FQ.C:=[⟨[fr0,fr134,fr131,fr135,fr32,fr496,fr42,fr43,fr44,fr138,fr497,fr18,fr498,fr499,fr500],[12,1,4,9,2,6,2,16,12,10,6,24,12,6,2]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr286,fr18,fr8,fr110,fr14,fr287,fr798,fr153,fr116,fr16],[64,13,26,1,2,8,1,2,26,12,26,68,26,62,25,29]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr58,fr7,fr8,fr9,fr11,fr14,fr798,fr166,fr63,fr16],[24,3,6,1,4,9,4,6,6,2,12,6,6,24,17,24]⟩,⟨[fr501,fr58,fr502,fr18,fr212,fr21,fr208,fr215,fr10,fr503,fr600,fr92,fr137,fr148,fr601],[3,12,1,4,9,7,6,2,12,3,6,15,14,24,6]⟩,⟨[fr0,fr134,fr135,fr32,fr40,fr496,fr42,fr52,fr43,fr129,fr497,fr18,fr498,fr499,fr500],[12,1,9,2,10,6,4,2,16,12,6,24,12,6,2]⟩,⟨[fr0,fr134,fr135,fr32,fr496,fr42,fr43,fr44,fr497,fr133,fr18,fr498,fr499,fr500,fr56],[12,1,9,2,6,5,17,12,6,11,24,12,6,2,1]⟩,⟨[fr0,fr1,fr2,fr3,fr575,fr4,fr58,fr7,fr8,fr9,fr11,fr14,fr798,fr63,fr16,fr307],[24,3,6,1,92,9,28,6,6,74,12,6,6,17,24,24]⟩,⟨[fr73,fr137,fr1856,fr1857,fr7,fr1858,fr1859,fr148,fr1860,fr1861,fr63,fr110,fr79,fr312,fr32,fr1862],[133,3668,42,448,364,45,350,1182,3000,150,1791,4110,266,6876,9195,42]⟩,⟨[fr73,fr137,fr1115,fr7,fr1873,fr1874,fr131,fr1875,fr1876,fr11,fr174,fr79,fr128,fr153,fr92,fr1877],[19,596,52,40,56,6,174,486,24,672,240,38,12,1188,1620,39]⟩]
private theorem frk18:FQ.allOk 15 frc18=true:=by decide +kernel
private noncomputable def frc19:List FQ.C:=[⟨[fr0,fr34,fr58,fr119,fr120,fr121,fr21,fr122,fr123,fr124,fr125,fr126,fr127,fr128,fr129,fr130,fr25],[1008,42,140,19,84,70,360,793,33,42,970,196,42,140,1772,346,2200]⟩,⟨[fr0,fr34,fr176,fr177,fr192,fr178,fr131,fr193,fr155,fr181,fr182,fr125,fr156,fr128,fr58,fr25,fr186],[12,6,1,3,80,12,28,12,6,68,6,12,6,6,14,24,24]⟩,⟨[fr0,fr34,fr176,fr177,fr192,fr178,fr40,fr194,fr155,fr181,fr182,fr125,fr156,fr128,fr58,fr25,fr186],[12,62,1,17,24,26,16,56,6,40,90,12,62,34,14,24,24]⟩,⟨[fr0,fr34,fr58,fr119,fr120,fr121,fr21,fr122,fr123,fr131,fr124,fr195,fr127,fr128,fr129,fr137,fr25],[84,14,14,2,7,7,32,68,2,32,14,80,14,14,104,14,180]⟩,⟨[fr0,fr1,fr2,fr237,fr238,fr239,fr240,fr241,fr58,fr242,fr215,fr125,fr153,fr30,fr14,fr148,fr243],[240,30,60,2,10,80,125,5,34,60,34,160,116,60,60,242,140]⟩,⟨[fr0,fr1,fr2,fr237,fr238,fr239,fr240,fr241,fr58,fr242,fr215,fr125,fr10,fr244,fr30,fr14,fr148],[240,30,60,2,10,80,125,5,34,60,34,160,116,140,60,60,242]⟩,⟨[fr0,fr1,fr2,fr237,fr238,fr239,fr240,fr241,fr242,fr215,fr125,fr10,fr30,fr14,fr209,fr148,fr243],[240,30,60,2,10,80,125,5,60,34,160,116,60,60,34,242,140]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr240,fr58,fr242,fr9,fr245,fr10,fr11,fr30,fr14,fr92,fr246,fr247],[48,6,12,2,18,25,2,12,5,1,38,24,12,12,60,3,25]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr58,fr308,fr242,fr9,fr240,fr11,fr30,fr166,fr63,fr16,fr307],[60,9,12,18,2,18,4,12,12,10,12,24,12,46,37,48,2]⟩,⟨[fr73,fr2,fr318,fr319,fr239,fr240,fr63,fr21,fr331,fr215,fr10,fr332,fr333,fr79,fr0,fr148,fr334],[15,30,2,5,45,10,74,10,30,14,56,120,30,30,15,122,10]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr354,fr331,fr28,fr240,fr69,fr350,fr110,fr333,fr174,fr21,fr32,fr93],[5,12,6,1,9,6,6,2,6,2,4,12,6,4,9,24,5]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr354,fr331,fr28,fr240,fr11,fr350,fr333,fr174,fr101,fr21,fr32,fr93],[9,24,12,2,18,12,12,4,12,24,8,12,12,2,19,48,9]⟩,⟨[fr67,fr40,fr2,fr299,fr23,fr137,fr0,fr354,fr331,fr28,fr240,fr11,fr350,fr364,fr333,fr21,fr32],[9,24,12,2,18,6,2,12,12,4,12,24,8,15,12,13,48]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr229,fr369,fr58,fr181,fr370,fr44,fr195,fr371,fr14,fr25,fr372,fr373],[240,30,2,10,80,125,5,34,34,120,160,116,60,60,242,60,140]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr229,fr369,fr181,fr370,fr44,fr125,fr371,fr14,fr209,fr25,fr372,fr373],[240,30,2,10,80,125,5,34,120,160,116,60,60,34,242,60,140]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr229,fr181,fr370,fr44,fr125,fr332,fr371,fr14,fr99,fr372,fr373,fr374],[480,60,6,20,180,250,67,240,325,228,67,120,120,486,120,250,5]⟩,⟨[fr0,fr63,fr35,fr36,fr404,fr131,fr37,fr405,fr40,fr406,fr129,fr407,fr287,fr139,fr58,fr18,fr408],[84,14,2,7,7,32,68,2,32,28,80,14,14,104,14,180,14]⟩,⟨[fr0,fr302,fr303,fr304,fr137,fr58,fr481,fr270,fr482,fr43,fr483,fr484,fr63,fr21,fr485,fr486],[1140,34,95,855,288,110,1140,858,2280,1072,570,1140,820,2314,570,580]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr240,fr58,fr7,fr242,fr9,fr245,fr10,fr110,fr492,fr493,fr16,fr247],[24,3,6,1,9,17,4,6,6,4,2,10,12,6,6,24,17]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr240,fr58,fr7,fr242,fr9,fr245,fr10,fr11,fr495,fr492,fr493,fr16],[24,3,6,1,9,17,4,6,6,4,2,10,12,17,6,6,24]⟩,⟨[fr501,fr58,fr502,fr212,fr229,fr21,fr208,fr215,fr322,fr125,fr10,fr503,fr504,fr505,fr148,fr506],[3,12,1,9,14,7,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr501,fr58,fr502,fr212,fr229,fr21,fr208,fr215,fr322,fr125,fr10,fr515,fr504,fr505,fr148,fr506],[3,12,1,9,8,7,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr520,fr316,fr63,fr28,fr11,fr532,fr209,fr533,fr522,fr32,fr534,fr535],[95,30,260,3,10,1030,90,511,806,114,30,380,60,190,243,60,260]⟩,⟨[fr501,fr58,fr502,fr454,fr212,fr229,fr633,fr21,fr215,fr125,fr10,fr515,fr504,fr505,fr148,fr506],[6,24,2,4,12,7,3,14,10,38,24,6,28,12,48,12]⟩,⟨[fr73,fr74,fr674,fr675,fr676,fr677,fr63,fr215,fr146,fr322,fr78,fr125,fr79,fr678,fr642,fr148],[95,80,17,25,95,320,199,49,190,155,170,266,190,300,190,617]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr240,fr58,fr7,fr242,fr9,fr10,fr11,fr492,fr493,fr16,fr247],[24,3,6,1,4,9,17,4,6,6,2,10,12,6,6,24,17]⟩,⟨[fr0,fr1,fr324,fr325,fr21,fr682,fr215,fr229,fr683,fr125,fr10,fr371,fr493,fr148,fr684,fr372,fr337],[68,11,2,18,47,59,10,59,15,71,24,12,22,48,39,12,2]⟩,⟨[fr0,fr1,fr324,fr696,fr18,fr325,fr326,fr697,fr698,fr125,fr10,fr12,fr14,fr642,fr185,fr329],[1068,45,74,82,278,728,20,56,164,1944,888,508,90,164,2324,71]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr369,fr131,fr719,fr125,fr599,fr720,fr505,fr185,fr137,fr25,fr506],[30,120,2,10,80,5,64,34,116,30,15,60,30,110,242,60]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr369,fr131,fr719,fr125,fr725,fr720,fr505,fr185,fr137,fr25,fr506],[30,120,2,10,80,5,64,34,116,30,75,60,30,110,242,60]⟩,⟨[fr501,fr58,fr502,fr18,fr212,fr21,fr208,fr215,fr10,fr515,fr505,fr92,fr137,fr148,fr506,fr776],[3,12,1,4,9,7,6,2,12,3,6,3,8,24,6,6]⟩,⟨[fr0,fr1,fr2,fr237,fr238,fr18,fr239,fr240,fr58,fr242,fr787,fr125,fr153,fr492,fr493,fr148,fr243],[240,30,60,3,10,10,90,125,31,60,26,160,114,60,60,243,125]⟩,⟨[fr0,fr1,fr2,fr237,fr238,fr239,fr240,fr241,fr242,fr787,fr125,fr10,fr332,fr492,fr493,fr148,fr243],[240,30,60,2,10,80,125,5,60,34,160,116,34,60,60,242,140]⟩,⟨[fr0,fr409,fr116,fr410,fr411,fr413,fr414,fr21,fr789,fr44,fr195,fr790,fr71,fr25,fr791,fr792],[360,5,20,8,30,260,5,276,96,780,344,180,60,728,360,180]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr240,fr58,fr7,fr242,fr9,fr11,fr495,fr14,fr492,fr153,fr16],[24,3,6,1,4,9,17,4,6,6,2,12,17,6,6,10,24]⟩,⟨[fr0,fr1,fr2,fr237,fr238,fr239,fr241,fr58,fr242,fr787,fr10,fr357,fr14,fr492,fr92,fr63,fr148],[240,30,60,2,10,80,5,34,60,34,116,15,60,60,120,140,242]⟩]
private theorem frk19:FQ.allOk 16 frc19=true:=by decide +kernel
private noncomputable def frc20:List FQ.C:=[⟨[fr501,fr58,fr119,fr598,fr122,fr369,fr131,fr719,fr125,fr599,fr720,fr505,fr185,fr137,fr25,fr506],[30,120,2,10,80,5,64,34,116,30,15,60,30,110,242,60]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr369,fr131,fr719,fr125,fr725,fr720,fr505,fr185,fr137,fr25,fr506],[30,120,2,10,80,5,64,34,116,30,75,60,30,110,242,60]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr369,fr131,fr719,fr125,fr599,fr816,fr505,fr137,fr25,fr506],[30,120,2,10,80,5,64,34,101,30,15,60,95,242,60]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr369,fr131,fr719,fr44,fr125,fr725,fr816,fr505,fr137,fr25,fr506],[30,120,2,10,80,5,64,34,120,41,30,75,60,35,242,60]⟩,⟨[fr0,fr63,fr176,fr420,fr178,fr193,fr864,fr125,fr356,fr407,fr287,fr130,fr58,fr25,fr865,fr408],[12,2,1,1,10,8,4,12,8,2,2,8,6,24,8,2]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr148,fr316,fr63,fr28,fr644,fr378,fr11,fr532,fr911,fr79,fr32,fr534],[95,125,260,3,10,10,90,156,26,380,25,114,125,60,190,243,60]⟩,⟨[fr73,fr74,fr21,fr278,fr1001,fr23,fr349,fr63,fr1002,fr139,fr331,fr11,fr350,fr79,fr128,fr32,fr577],[430,568,966,96,483,1321,26,620,826,1334,212,1152,2264,860,966,2434,212]⟩,⟨[fr73,fr74,fr21,fr278,fr1001,fr23,fr349,fr63,fr1002,fr139,fr331,fr11,fr350,fr79,fr128,fr32,fr577],[430,568,966,96,483,1321,26,620,826,1334,212,1152,2264,860,966,2434,212]⟩,⟨[fr0,fr1,fr324,fr454,fr325,fr229,fr1299,fr58,fr215,fr370,fr125,fr153,fr371,fr14,fr148,fr372,fr788],[48,6,2,4,12,25,3,8,10,24,32,24,12,12,48,12,34]⟩,⟨[fr67,fr40,fr311,fr312,fr1309,fr1310,fr25,fr87,fr9,fr10,fr69,fr1311,fr59,fr16,fr1312,fr1313,fr277],[41,1044,141,282,12,40,40,360,104,456,728,240,1244,972,480,240,41]⟩,⟨[fr0,fr302,fr303,fr304,fr1318,fr270,fr482,fr43,fr712,fr483,fr1319,fr117,fr63,fr21,fr701,fr485],[120,3,10,90,5,31,85,114,95,60,5,96,65,243,30,60]⟩,⟨[fr0,fr1,fr193,fr324,fr18,fr325,fr58,fr682,fr215,fr229,fr370,fr10,fr371,fr92,fr63,fr148,fr372],[60,9,18,2,8,18,2,12,4,12,24,24,12,48,37,48,12]⟩,⟨[fr0,fr302,fr303,fr304,fr137,fr58,fr481,fr270,fr482,fr43,fr483,fr484,fr63,fr21,fr485,fr486],[1140,34,95,855,288,110,1140,858,2280,1072,570,1140,820,2314,570,580]⟩,⟨[fr0,fr1,fr2,fr3,fr575,fr4,fr240,fr726,fr58,fr242,fr9,fr10,fr110,fr492,fr493,fr16,fr247],[48,6,12,2,4,12,25,3,8,12,10,32,24,12,12,48,34]⟩,⟨[fr0,fr1,fr2,fr3,fr575,fr4,fr240,fr726,fr58,fr242,fr9,fr10,fr11,fr495,fr492,fr493,fr16],[48,6,12,2,4,12,25,3,8,12,10,32,24,34,12,12,48]⟩,⟨[fr501,fr58,fr119,fr598,fr122,fr131,fr181,fr98,fr44,fr125,fr725,fr505,fr275,fr25,fr506,fr1347],[95,240,6,20,180,87,62,10,485,228,95,190,140,486,190,190]⟩,⟨[fr67,fr40,fr469,fr312,fr470,fr294,fr1357,fr0,fr148,fr474,fr1358,fr1359,fr68,fr11,fr1323,fr32,fr1360],[669,1008,223,2332,84,3508,36,618,1224,1982,204,720,3030,1008,1440,2196,204]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr240,fr58,fr7,fr242,fr9,fr10,fr11,fr492,fr493,fr16,fr247],[24,3,6,1,4,9,17,4,6,6,2,10,12,6,6,24,17]⟩,⟨[fr0,fr1,fr2,fr3,fr25,fr4,fr18,fr308,fr242,fr9,fr240,fr11,fr14,fr492,fr166,fr63,fr16],[32,5,6,1,4,9,2,8,6,2,8,12,10,6,24,19,24]⟩,⟨[fr501,fr58,fr502,fr18,fr212,fr21,fr208,fr215,fr10,fr515,fr505,fr92,fr137,fr148,fr506,fr776],[3,12,1,4,9,7,6,2,12,3,6,3,8,24,6,6]⟩,⟨[fr0,fr1,fr324,fr18,fr325,fr21,fr682,fr215,fr229,fr125,fr10,fr14,fr1393,fr63,fr148,fr684,fr372],[32,5,1,4,9,14,20,2,20,12,12,10,6,7,24,12,6]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr148,fr316,fr63,fr28,fr644,fr378,fr11,fr532,fr911,fr79,fr32,fr534],[95,125,260,3,10,10,90,156,26,380,25,114,125,60,190,243,60]⟩,⟨[fr73,fr137,fr265,fr278,fr148,fr23,fr349,fr63,fr28,fr1461,fr1119,fr1462,fr79,fr208,fr32,fr577,fr279],[7,812,840,70,130,600,30,354,80,840,28,840,14,1524,2850,28,45]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr240,fr58,fr7,fr242,fr9,fr245,fr10,fr110,fr492,fr493,fr16,fr247],[24,3,6,1,9,17,4,6,6,4,2,10,12,6,6,24,17]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr240,fr7,fr242,fr9,fr10,fr11,fr332,fr492,fr493,fr16,fr247,fr307],[24,3,6,1,9,17,6,6,5,11,12,5,6,6,24,17,1]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr240,fr58,fr7,fr242,fr9,fr245,fr10,fr11,fr495,fr492,fr493,fr16],[24,3,6,1,9,17,4,6,6,4,2,10,12,17,6,6,24]⟩,⟨[fr501,fr58,fr502,fr212,fr229,fr21,fr208,fr215,fr322,fr125,fr10,fr503,fr504,fr505,fr148,fr506],[3,12,1,9,14,7,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr501,fr58,fr502,fr212,fr229,fr21,fr208,fr215,fr322,fr125,fr10,fr515,fr504,fr505,fr148,fr506],[3,12,1,9,8,7,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr0,fr1,fr1610,fr18,fr1611,fr1613,fr25,fr1748,fr27,fr1614,fr623,fr29,fr493,fr209,fr49,fr1749,fr1703],[44,5,4,4,2,18,13,12,12,8,38,24,10,14,48,24,9]⟩,⟨[fr0,fr1,fr1753,fr18,fr1611,fr1613,fr25,fr58,fr1748,fr27,fr623,fr29,fr811,fr14,fr390,fr1749,fr1703],[28,1,4,20,2,18,1,14,12,12,38,24,16,2,48,24,5]⟩,⟨[fr0,fr1732,fr131,fr1705,fr1707,fr1741,fr21,fr1742,fr1764,fr1765,fr65,fr1766,fr138,fr1744,fr81,fr32,fr1746],[12,8,22,1,9,10,4,6,6,4,14,12,10,10,12,24,2]⟩,⟨[fr0,fr34,fr1806,fr21,fr1725,fr619,fr1807,fr18,fr58,fr1808,fr1339,fr811,fr720,fr1809,fr390,fr1810,fr1730],[84,16,8,34,7,60,3,7,35,18,134,38,84,16,183,2,15]⟩,⟨[fr0,fr1732,fr7,fr131,fr1734,fr1735,fr21,fr63,fr1737,fr1852,fr29,fr811,fr1853,fr1854,fr1855,fr25,fr49],[12,6,6,12,1,6,3,10,2,3,12,4,9,12,6,5,24]⟩,⟨[fr0,fr1732,fr1863,fr1864,fr1865,fr18,fr1866,fr1867,fr1868,fr10,fr1869,fr496,fr81,fr16,fr1870,fr1871,fr1872],[360,25,50,9,30,130,270,3,100,342,180,585,198,729,260,180,25]⟩,⟨[fr67,fr40,fr1878,fr1879,fr1880,fr18,fr1613,fr137,fr1881,fr0,fr1882,fr11,fr1883,fr1311,fr59,fr32,fr1313],[8,72,10,20,6,28,36,39,9,14,72,72,84,36,86,144,36]⟩,⟨[fr0,fr63,fr176,fr420,fr178,fr1893,fr406,fr719,fr125,fr407,fr287,fr185,fr130,fr58,fr25,fr408,fr186],[12,42,1,9,18,24,36,14,12,6,18,14,2,14,24,6,10]⟩]
private theorem frk20:FQ.allOk 16 frc20=true:=by decide +kernel
private noncomputable def frc21:List FQ.C:=[⟨[fr67,fr40,fr1878,fr21,fr470,fr16,fr472,fr137,fr1926,fr0,fr1882,fr11,fr1927,fr1311,fr59,fr32,fr1313],[1,24,10,20,2,16,12,8,3,8,24,24,28,12,32,48,12]⟩,⟨[fr73,fr137,fr1670,fr1919,fr7,fr1920,fr1921,fr1923,fr1924,fr63,fr1977,fr1978,fr1979,fr1702,fr79,fr229,fr1925],[8,136,286,151,1780,907,14,120,6,504,169,436,168,546,16,571,9]⟩,⟨[fr0,fr1704,fr7,fr1734,fr2006,fr1735,fr21,fr2007,fr65,fr29,fr2008,fr112,fr390,fr2009,fr2010],[12,2,6,1,2,11,2,6,28,12,4,4,34,1,1]⟩,⟨[fr0,fr63,fr35,fr36,fr404,fr131,fr37,fr405,fr40,fr406,fr678,fr129,fr407,fr287,fr58,fr18,fr408],[1572,366,56,131,183,688,1358,4,740,1460,728,1460,730,366,886,3220,730]⟩,⟨[fr0,fr63,fr35,fr36,fr404,fr131,fr37,fr405,fr40,fr406,fr678,fr129,fr407,fr287,fr58,fr18,fr408],[1572,366,56,131,183,688,1358,4,740,1460,728,1460,730,366,886,3220,730]⟩,⟨[fr0,fr63,fr35,fr36,fr404,fr131,fr37,fr405,fr40,fr406,fr678,fr129,fr407,fr287,fr58,fr18,fr408],[1572,366,56,131,183,688,1358,4,740,1460,728,1460,730,366,886,3220,730]⟩]
private theorem frk21:FQ.allOk 16 frc21=true:=by decide +kernel
private noncomputable def frc22:List FQ.C:=[⟨[fr0,fr34,fr35,fr36,fr37,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46,fr47,fr18,fr48],[120,55,3,10,90,5,95,96,60,31,100,114,125,55,5,243,95]⟩,⟨[fr0,fr34,fr35,fr36,fr37,fr49,fr50,fr51,fr42,fr52,fr43,fr44,fr53,fr54,fr18,fr55,fr56],[120,180,3,10,90,95,120,60,60,67,129,114,180,120,243,95,29]⟩,⟨[fr67,fr40,fr2,fr102,fr103,fr104,fr105,fr106,fr107,fr16,fr108,fr109,fr110,fr111,fr112,fr59,fr32,fr113],[35,504,252,35,28,34,42,84,462,364,252,26,436,252,168,1074,1146,26]⟩,⟨[fr0,fr34,fr142,fr143,fr144,fr145,fr146,fr147,fr58,fr148,fr149,fr150,fr11,fr151,fr152,fr128,fr153,fr16],[12,6,4,1,2,3,2,4,2,6,6,2,12,14,6,4,20,24]⟩,⟨[fr0,fr34,fr35,fr36,fr154,fr37,fr40,fr155,fr42,fr39,fr52,fr43,fr44,fr156,fr157,fr58,fr18],[60,30,3,5,15,60,11,30,11,30,25,30,54,30,30,25,123]⟩,⟨[fr0,fr34,fr158,fr159,fr160,fr161,fr40,fr25,fr7,fr162,fr163,fr164,fr11,fr165,fr112,fr166,fr131,fr16],[24,12,3,2,6,24,3,8,24,12,8,10,24,12,12,48,28,48]⟩,⟨[fr0,fr34,fr176,fr177,fr178,fr40,fr179,fr180,fr181,fr182,fr125,fr183,fr128,fr184,fr185,fr58,fr25,fr186],[12,6,1,11,20,4,32,6,16,54,12,6,54,32,12,14,24,12]⟩,⟨[fr0,fr34,fr158,fr137,fr159,fr160,fr161,fr40,fr187,fr162,fr163,fr11,fr165,fr112,fr166,fr131,fr16,fr188],[12,30,2,34,1,9,18,2,24,6,12,12,30,18,16,14,24,8]⟩,⟨[fr0,fr34,fr176,fr177,fr192,fr178,fr131,fr179,fr180,fr181,fr146,fr182,fr125,fr183,fr128,fr58,fr25,fr186],[12,6,1,9,56,18,16,24,6,56,24,18,12,6,18,14,24,24]⟩,⟨[fr0,fr34,fr58,fr210,fr211,fr18,fr212,fr146,fr213,fr21,fr214,fr215,fr10,fr216,fr217,fr128,fr195,fr148],[12,6,6,1,3,4,6,5,3,4,6,2,12,14,6,6,16,24]⟩,⟨[fr0,fr34,fr158,fr159,fr160,fr148,fr161,fr40,fr25,fr218,fr7,fr162,fr11,fr165,fr112,fr166,fr131,fr16],[24,12,3,2,6,20,24,3,8,2,24,12,24,12,12,48,28,48]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr18,fr309,fr8,fr9,fr39,fr310,fr11,fr13,fr166,fr63,fr16,fr307],[68,11,32,22,2,18,8,20,12,10,20,20,24,32,46,39,48,2]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr18,fr309,fr8,fr9,fr39,fr310,fr11,fr13,fr166,fr63,fr16,fr307],[68,11,32,22,2,18,8,20,12,10,20,20,24,32,46,39,48,2]⟩,⟨[fr67,fr40,fr2,fr219,fr220,fr221,fr223,fr49,fr355,fr253,fr356,fr357,fr111,fr174,fr16,fr229,fr343],[4,12,14,1,2,1,9,2,8,6,4,12,14,10,11,24,3]⟩,⟨[fr67,fr40,fr2,fr219,fr220,fr221,fr223,fr49,fr355,fr253,fr227,fr356,fr111,fr174,fr16,fr229,fr343],[4,12,14,1,2,1,9,2,8,6,12,4,14,10,11,24,3]⟩,⟨[fr67,fr40,fr2,fr219,fr220,fr221,fr223,fr137,fr49,fr355,fr253,fr227,fr356,fr365,fr111,fr16,fr229],[4,12,14,1,2,1,9,5,2,8,6,12,4,8,14,6,24]⟩,⟨[fr0,fr409,fr116,fr410,fr411,fr412,fr413,fr414,fr415,fr416,fr125,fr417,fr128,fr129,fr356,fr25,fr418,fr419],[720,25,40,16,60,30,520,25,192,120,688,360,60,1260,492,1456,600,360]⟩,⟨[fr0,fr63,fr176,fr420,fr21,fr178,fr240,fr421,fr131,fr181,fr422,fr125,fr423,fr424,fr287,fr129,fr25,fr425],[12,6,1,3,4,6,5,3,4,2,12,12,14,6,6,16,24,6]⟩,⟨[fr0,fr426,fr116,fr427,fr428,fr25,fr429,fr137,fr18,fr312,fr416,fr10,fr417,fr128,fr92,fr40,fr148,fr419],[12,2,2,1,3,8,12,2,4,12,12,12,6,6,24,14,24,6]⟩,⟨[fr0,fr409,fr58,fr427,fr428,fr25,fr429,fr430,fr435,fr416,fr10,fr417,fr128,fr92,fr40,fr148,fr419],[12,2,10,1,5,8,10,2,8,20,12,6,10,16,14,24,6]⟩,⟨[fr0,fr59,fr58,fr210,fr211,fr212,fr131,fr436,fr416,fr153,fr417,fr128,fr195,fr148,fr419,fr437],[12,4,2,1,1,10,4,4,4,12,2,2,28,36,2,2]⟩,⟨[fr0,fr63,fr176,fr420,fr21,fr178,fr240,fr421,fr422,fr125,fr423,fr424,fr459,fr287,fr129,fr25,fr425],[12,10,1,5,8,6,2,4,20,12,14,10,8,10,20,24,10]⟩,⟨[fr67,fr40,fr468,fr469,fr21,fr470,fr471,fr472,fr477,fr474,fr478,fr11,fr479,fr128,fr174,fr18,fr32,fr480],[4,12,1,1,2,1,1,10,8,4,20,12,6,2,16,14,24,6]⟩,⟨[fr501,fr58,fr507,fr508,fr509,fr240,fr25,fr7,fr28,fr510,fr65,fr11,fr511,fr512,fr513,fr32,fr514],[3,12,3,1,9,2,10,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr0,fr1,fr2,fr3,fr517,fr4,fr58,fr18,fr518,fr242,fr9,fr240,fr245,fr10,fr11,fr493,fr16,fr519],[164,20,38,7,38,63,30,72,114,42,28,114,14,186,84,40,168,118]⟩,⟨[fr73,fr528,fr529,fr559,fr294,fr560,fr63,fr129,fr561,fr29,fr562,fr209,fr563,fr522,fr49,fr564,fr565,fr566],[8,3,20,1,88,9,46,6,71,12,3,32,6,16,24,6,6,23]⟩,⟨[fr73,fr74,fr573,fr574,fr575,fr4,fr63,fr7,fr576,fr9,fr39,fr10,fr79,fr157,fr16,fr577,fr338],[16,40,2,19,124,37,66,50,12,122,38,24,32,38,48,12,52]⟩,⟨[fr0,fr34,fr176,fr177,fr584,fr178,fr585,fr180,fr181,fr146,fr98,fr44,fr125,fr586,fr128,fr25,fr587,fr186],[12,10,1,6,10,15,18,6,6,30,10,20,12,8,12,24,14,2]⟩,⟨[fr73,fr74,fr358,fr278,fr588,fr23,fr63,fr589,fr331,fr28,fr240,fr510,fr78,fr11,fr332,fr79,fr32,fr577],[4,4,2,1,2,9,18,6,6,4,6,2,2,12,24,8,24,10]⟩,⟨[fr501,fr58,fr502,fr212,fr131,fr593,fr215,fr240,fr594,fr125,fr503,fr153,fr513,fr148,fr595,fr596,fr597],[11,12,1,9,40,46,5,46,46,52,11,12,6,24,14,6,1]⟩,⟨[fr501,fr58,fr507,fr508,fr509,fr240,fr25,fr7,fr28,fr510,fr65,fr11,fr511,fr512,fr513,fr32,fr514],[3,12,3,1,9,2,10,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr501,fr58,fr507,fr508,fr509,fr240,fr25,fr7,fr28,fr510,fr65,fr511,fr606,fr513,fr32,fr607,fr514],[5,24,5,2,18,4,20,12,8,4,27,5,24,12,48,4,12]⟩,⟨[fr73,fr74,fr573,fr574,fr4,fr18,fr641,fr635,fr9,fr146,fr78,fr10,fr79,fr642,fr16,fr638,fr338],[8,20,1,27,36,10,70,6,32,124,2,12,16,54,24,6,28]⟩,⟨[fr0,fr1,fr2,fr21,fr22,fr148,fr23,fr146,fr25,fr685,fr686,fr28,fr11,fr29,fr687,fr493,fr32,fr688],[32,5,14,8,1,4,9,19,2,8,6,2,14,12,14,10,24,19]⟩,⟨[fr0,fr34,fr35,fr36,fr154,fr131,fr37,fr405,fr40,fr155,fr39,fr129,fr706,fr157,fr139,fr58,fr18],[84,14,2,7,7,32,68,2,32,14,14,80,14,14,104,14,180]⟩,⟨[fr0,fr34,fr176,fr177,fr178,fr40,fr155,fr39,fr125,fr706,fr712,fr157,fr129,fr99,fr58,fr452],[12,2,1,1,10,8,2,2,12,2,8,2,24,40,2,4]⟩]
private theorem frk22:FQ.allOk 17 frc22=true:=by decide +kernel
private noncomputable def frc23:List FQ.C:=[⟨[fr501,fr58,fr507,fr721,fr722,fr723,fr724,fr18,fr90,fr10,fr511,fr357,fr513,fr462,fr131,fr16,fr514],[30,120,30,2,10,80,5,94,34,116,30,135,60,30,110,242,60]⟩,⟨[fr0,fr134,fr732,fr135,fr137,fr733,fr240,fr730,fr43,fr44,fr734,fr735,fr63,fr18,fr736,fr737,fr56],[12,1,11,20,16,44,66,16,24,12,6,22,2,24,12,6,12]⟩,⟨[fr501,fr58,fr616,fr40,fr738,fr739,fr740,fr148,fr741,fr742,fr29,fr743,fr513,fr390,fr21,fr32,fr744],[8,24,1,4,2,16,1,12,8,8,24,8,12,20,28,48,12]⟩,⟨[fr501,fr58,fr616,fr40,fr738,fr739,fr148,fr741,fr742,fr11,fr29,fr755,fr756,fr513,fr21,fr32,fr744],[9,24,2,4,2,18,11,12,8,3,12,9,12,12,16,48,12]⟩,⟨[fr0,fr34,fr176,fr177,fr21,fr178,fr179,fr180,fr181,fr146,fr125,fr709,fr642,fr185,fr58,fr25,fr186],[12,6,1,9,8,18,24,6,8,42,12,6,18,16,14,24,8]⟩,⟨[fr0,fr34,fr176,fr177,fr21,fr584,fr178,fr585,fr180,fr181,fr146,fr125,fr709,fr642,fr185,fr58,fr25,fr186],[12,30,1,9,8,8,18,24,6,8,42,12,22,18,16,14,24,8]⟩,⟨[fr0,fr134,fr732,fr131,fr135,fr137,fr733,fr240,fr43,fr44,fr734,fr735,fr63,fr18,fr736,fr737,fr56],[12,1,7,16,16,8,28,42,16,12,6,14,2,24,12,6,4]⟩,⟨[fr501,fr58,fr507,fr721,fr722,fr723,fr724,fr18,fr9,fr10,fr511,fr357,fr513,fr462,fr131,fr16,fr514],[30,120,30,2,10,80,5,94,34,116,30,135,60,30,110,242,60]⟩,⟨[fr501,fr58,fr507,fr508,fr148,fr509,fr25,fr7,fr28,fr65,fr511,fr606,fr513,fr131,fr32,fr514],[3,12,3,1,4,9,10,6,2,9,3,12,6,2,24,6]⟩,⟨[fr0,fr1,fr802,fr312,fr803,fr804,fr805,fr806,fr58,fr27,fr807,fr11,fr14,fr808,fr153,fr16,fr519,fr809],[408,12,5,20,8,30,260,5,252,48,96,344,24,132,636,728,312,132]⟩,⟨[fr501,fr58,fr507,fr721,fr722,fr723,fr724,fr18,fr90,fr10,fr511,fr357,fr513,fr462,fr131,fr16,fr514],[30,120,30,2,10,80,5,94,34,116,30,135,60,30,110,242,60]⟩,⟨[fr0,fr1,fr2,fr812,fr18,fr813,fr169,fr25,fr58,fr814,fr815,fr172,fr227,fr14,fr687,fr182,fr63,fr49],[60,9,24,2,4,2,18,2,2,12,12,8,24,18,24,48,37,48]⟩,⟨[fr0,fr1,fr208,fr3,fr4,fr286,fr240,fr847,fr90,fr10,fr11,fr12,fr14,fr848,fr92,fr246,fr247],[1068,141,52,42,334,18,201,26,100,1110,504,460,282,52,1154,14,201]⟩,⟨[fr0,fr1,fr208,fr3,fr286,fr58,fr18,fr8,fr9,fr847,fr11,fr854,fr14,fr848,fr63,fr16,fr852],[2268,435,780,44,6,296,564,180,856,390,528,1396,870,780,709,1086,180]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr316,fr1044,fr656,fr63,fr1045,fr1046,fr644,fr842,fr11,fr1047,fr332,fr79,fr32],[820,365,400,48,240,1920,120,1455,3896,1440,1820,20,816,2784,365,4700,1640,3988]⟩,⟨[fr0,fr409,fr116,fr1026,fr1049,fr1050,fr1051,fr1052,fr1053,fr25,fr1054,fr1055,fr1056,fr1057,fr466,fr193,fr16,fr1058],[840,6,24,840,9,70,600,30,53,456,840,106,163,822,53,1473,2679,53]⟩,⟨[fr73,fr74,fr573,fr574,fr25,fr4,fr63,fr7,fr576,fr1216,fr39,fr10,fr79,fr157,fr16,fr577,fr338],[222,372,43,256,506,643,382,648,136,122,390,516,444,512,1154,136,142]⟩,⟨[fr0,fr1,fr193,fr366,fr367,fr192,fr368,fr1291,fr58,fr181,fr125,fr1307,fr47,fr63,fr25,fr1308,fr374],[360,60,120,3,10,590,90,120,181,416,114,60,120,155,243,60,90]⟩,⟨[fr0,fr1,fr193,fr131,fr3,fr4,fr58,fr1320,fr9,fr370,fr1321,fr11,fr1322,fr1323,fr166,fr63,fr16,fr1324],[32,5,10,2,1,8,2,4,4,16,1,12,6,2,24,19,24,6]⟩,⟨[fr0,fr1,fr193,fr324,fr696,fr325,fr58,fr431,fr1331,fr215,fr39,fr322,fr125,fr10,fr1332,fr157,fr148,fr1333],[80,2,4,6,7,61,42,50,36,24,64,26,114,72,50,64,144,86]⟩,⟨[fr501,fr58,fr507,fr508,fr509,fr25,fr7,fr28,fr510,fr65,fr511,fr606,fr513,fr336,fr32,fr607,fr514],[3,12,3,1,9,10,6,4,2,15,3,12,7,2,24,2,7]⟩,⟨[fr0,fr1,fr324,fr325,fr58,fr21,fr1351,fr215,fr146,fr1352,fr125,fr10,fr14,fr678,fr1353,fr1354,fr148,fr758],[16,1,1,8,10,11,15,4,13,1,21,12,2,12,15,13,24,15]⟩,⟨[fr0,fr59,fr176,fr192,fr131,fr40,fr181,fr1365,fr1366,fr44,fr125,fr1367,fr1368,fr363,fr25,fr1369,fr1370],[12,18,1,32,28,12,20,36,9,120,12,6,18,34,24,48,6]⟩,⟨[fr0,fr34,fr116,fr210,fr454,fr21,fr131,fr1371,fr215,fr1372,fr10,fr132,fr1373,fr1374,fr137,fr148,fr597],[12,6,18,1,128,52,12,6,92,9,12,48,6,18,14,24,24]⟩,⟨[fr0,fr59,fr176,fr192,fr131,fr40,fr181,fr1375,fr44,fr125,fr678,fr1376,fr1377,fr58,fr25,fr1378,fr425],[12,18,1,32,28,12,20,9,12,12,36,6,18,2,24,12,6]⟩,⟨[fr0,fr1,fr131,fr3,fr4,fr240,fr58,fr1390,fr242,fr9,fr1391,fr10,fr11,fr493,fr1353,fr16,fr519,fr247],[44,5,4,2,16,13,14,8,12,8,2,38,24,10,4,48,20,13]⟩,⟨[fr0,fr1,fr2,fr21,fr22,fr23,fr58,fr26,fr27,fr28,fr841,fr29,fr14,fr492,fr1353,fr390,fr63,fr32],[32,5,10,2,1,8,2,4,6,4,1,12,10,10,2,24,19,24]⟩,⟨[fr501,fr58,fr507,fr508,fr148,fr509,fr25,fr7,fr28,fr11,fr511,fr357,fr513,fr462,fr131,fr32,fr514],[3,12,3,1,4,9,10,6,2,12,3,12,6,15,14,24,6]⟩,⟨[fr501,fr58,fr507,fr508,fr148,fr509,fr25,fr7,fr28,fr65,fr511,fr606,fr513,fr131,fr32,fr514],[3,12,3,1,4,9,10,6,2,9,3,12,6,2,24,6]⟩,⟨[fr0,fr1,fr131,fr3,fr4,fr58,fr1320,fr8,fr9,fr1321,fr10,fr11,fr14,fr1394,fr1323,fr16,fr852,fr1324],[84,6,10,5,40,48,20,4,20,5,108,60,12,26,10,120,76,26]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr16,fr930,fr931,fr63,fr561,fr1460,fr644,fr29,fr541,fr542,fr79,fr49],[2260,2260,6520,4415,27,210,390,1800,90,5729,294,2155,9040,2466,2260,11195,4520,7672]⟩,⟨[fr501,fr58,fr507,fr508,fr148,fr509,fr25,fr7,fr28,fr65,fr511,fr606,fr513,fr131,fr32,fr514],[3,12,3,1,4,9,10,6,2,9,3,12,6,2,24,6]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr148,fr316,fr1044,fr63,fr28,fr644,fr11,fr562,fr636,fr1554,fr79,fr32,fr564],[930,1200,2640,22,90,40,760,25,1494,274,3720,1036,1200,2475,540,1860,2182,540]⟩,⟨[fr501,fr58,fr507,fr508,fr509,fr240,fr25,fr7,fr28,fr510,fr65,fr11,fr511,fr512,fr513,fr32,fr514],[3,12,3,1,9,2,10,6,4,2,13,12,3,14,6,24,6]⟩,⟨[fr0,fr1,fr324,fr325,fr229,fr21,fr1607,fr215,fr240,fr125,fr10,fr1608,fr493,fr148,fr1333,fr1609,fr788,fr337],[68,11,2,18,15,32,44,10,44,56,24,12,22,48,24,12,15,2]⟩,⟨[fr501,fr58,fr507,fr508,fr509,fr25,fr7,fr28,fr510,fr65,fr511,fr606,fr513,fr131,fr32,fr514],[3,12,3,1,9,10,6,4,2,9,3,12,6,2,24,6]⟩]
private theorem frk23:FQ.allOk 17 frc23=true:=by decide +kernel
private noncomputable def frc24:List FQ.C:=[⟨[fr0,fr1704,fr131,fr1705,fr1706,fr1707,fr21,fr63,fr1708,fr129,fr1709,fr11,fr1018,fr1710,fr128,fr32,fr1711,fr1712],[12,4,2,1,5,14,18,4,4,16,12,12,16,6,10,24,6,14]⟩,⟨[fr0,fr1704,fr1705,fr1706,fr1707,fr1718,fr21,fr63,fr1708,fr129,fr1719,fr1018,fr110,fr833,fr128,fr32,fr1720,fr1712],[24,13,2,13,31,7,36,14,2,38,12,20,24,7,26,48,5,23]⟩,⟨[fr0,fr1704,fr1705,fr1706,fr1707,fr1718,fr21,fr129,fr1719,fr1721,fr11,fr1018,fr174,fr833,fr128,fr32,fr1720,fr1712],[12,7,1,7,16,5,18,20,6,2,12,8,8,5,14,24,3,11]⟩,⟨[fr0,fr34,fr1724,fr21,fr1725,fr1726,fr619,fr18,fr58,fr1727,fr1728,fr130,fr811,fr720,fr1729,fr112,fr49,fr1730],[12,18,4,10,1,3,12,18,8,12,6,20,8,12,18,6,24,14]⟩,⟨[fr0,fr34,fr1724,fr21,fr1725,fr1726,fr619,fr18,fr58,fr1727,fr1728,fr29,fr130,fr811,fr1731,fr1729,fr112,fr49],[12,18,4,10,1,3,12,18,8,12,6,12,20,8,14,18,6,24]⟩,⟨[fr0,fr1732,fr131,fr1705,fr1707,fr1741,fr63,fr1742,fr1743,fr65,fr11,fr312,fr133,fr1744,fr1745,fr32,fr1746,fr1747],[12,2,10,1,9,4,12,6,4,20,12,2,4,4,6,24,14,6]⟩,⟨[fr0,fr34,fr1724,fr21,fr1725,fr1726,fr619,fr18,fr1762,fr1727,fr1728,fr1763,fr811,fr1729,fr112,fr116,fr49,fr1730],[12,38,4,50,1,13,22,18,20,32,6,12,48,38,26,12,24,2]⟩,⟨[fr0,fr1,fr1753,fr18,fr1611,fr1613,fr1767,fr1756,fr25,fr58,fr1748,fr27,fr623,fr1761,fr811,fr14,fr1023,fr390],[776,17,706,1726,59,526,5,598,2,403,314,284,1136,708,442,34,598,1441]⟩,⟨[fr501,fr58,fr1768,fr7,fr1769,fr1770,fr25,fr1771,fr1772,fr1773,fr1774,fr78,fr227,fr1775,fr45,fr1776,fr229,fr1777],[14,24,66,132,2,12,57,3,72,12,4,24,24,14,8,72,48,28]⟩,⟨[fr501,fr58,fr1768,fr7,fr1769,fr1770,fr25,fr1771,fr1772,fr1773,fr1774,fr78,fr227,fr1786,fr45,fr1776,fr229,fr1777],[14,24,66,132,2,12,29,3,72,12,4,24,24,14,8,72,48,28]⟩,⟨[fr0,fr1,fr1753,fr18,fr1611,fr1613,fr58,fr16,fr27,fr1614,fr1787,fr623,fr29,fr14,fr1353,fr49,fr1749,fr1703],[88,10,42,34,4,11,28,26,24,16,25,102,48,20,50,96,24,42]⟩,⟨[fr0,fr1,fr1753,fr18,fr1611,fr1613,fr1748,fr27,fr623,fr811,fr720,fr1608,fr14,fr209,fr49,fr1749,fr809,fr1703],[68,2,10,50,5,45,30,28,96,40,60,2,4,36,120,62,2,10]⟩,⟨[fr0,fr1,fr1753,fr18,fr1611,fr1613,fr58,fr16,fr27,fr1614,fr1787,fr623,fr29,fr14,fr1353,fr49,fr1749,fr1703],[88,10,42,34,4,11,28,26,24,16,25,102,48,20,50,96,24,42]⟩,⟨[fr0,fr63,fr176,fr420,fr178,fr1892,fr240,fr422,fr719,fr125,fr424,fr287,fr185,fr130,fr58,fr25,fr425,fr186],[12,18,1,9,18,24,24,12,14,12,6,18,14,2,14,24,6,10]⟩,⟨[fr73,fr74,fr1899,fr1900,fr7,fr1901,fr1659,fr25,fr1771,fr691,fr478,fr29,fr94,fr479,fr79,fr235,fr49,fr1902],[28,88,72,148,292,2,12,63,3,66,24,24,132,12,56,196,48,12]⟩,⟨[fr67,fr40,fr1905,fr7,fr1906,fr1907,fr131,fr1659,fr1908,fr478,fr68,fr29,fr69,fr479,fr390,fr1902,fr1909,fr1910],[157,984,50,400,100,82,146,706,32,88,2020,984,740,44,2364,44,59,107]⟩,⟨[fr73,fr137,fr131,fr318,fr319,fr1911,fr18,fr239,fr1912,fr63,fr478,fr153,fr479,fr79,fr128,fr195,fr148,fr480],[98,2212,378,52,217,189,944,2062,80,1112,364,2500,182,196,378,4272,5660,182]⟩,⟨[fr73,fr137,fr1856,fr1919,fr1920,fr1921,fr1922,fr148,fr1923,fr1924,fr807,fr227,fr174,fr79,fr207,fr312,fr182,fr1925],[63,2772,14,14,28,252,42,622,2202,108,162,3024,1182,126,84,5450,7320,183]⟩,⟨[fr67,fr40,fr1878,fr1947,fr21,fr1948,fr1613,fr1949,fr1881,fr0,fr1950,fr1614,fr1951,fr1119,fr7,fr29,fr31,fr49],[1,24,18,12,36,2,12,16,3,16,12,8,28,4,40,24,16,20]⟩,⟨[fr73,fr74,fr1617,fr18,fr1750,fr169,fr1117,fr63,fr1748,fr1950,fr139,fr1119,fr172,fr78,fr29,fr79,fr1023,fr49],[14,44,76,158,1,9,78,40,6,6,76,66,4,8,12,28,78,24]⟩,⟨[fr0,fr1704,fr1863,fr208,fr1914,fr1953,fr1954,fr1718,fr63,fr1955,fr1956,fr1957,fr1958,fr1959,fr1721,fr29,fr833,fr49],[12,4,48,50,4,1,9,22,6,20,6,6,14,18,10,12,22,10]⟩,⟨[fr0,fr1704,fr1913,fr208,fr1914,fr1953,fr1954,fr1718,fr63,fr1955,fr1956,fr1957,fr1958,fr1959,fr29,fr1061,fr833,fr49],[24,8,19,156,65,2,18,24,69,2,12,12,28,55,24,56,24,20]⟩,⟨[fr73,fr74,fr1617,fr18,fr1133,fr1134,fr1136,fr1981,fr1117,fr63,fr1982,fr1950,fr11,fr139,fr1018,fr79,fr1023,fr32],[6795,16740,19950,39900,233,870,7760,70,4240,5251,13644,4240,9974,19950,32430,13590,4240,21463]⟩,⟨[fr73,fr74,fr1617,fr18,fr1750,fr169,fr1117,fr63,fr1748,fr1950,fr1946,fr78,fr29,fr967,fr332,fr79,fr1023,fr49],[4,4,10,26,1,9,12,20,6,6,4,2,2,10,26,8,12,24]⟩,⟨[fr0,fr1704,fr131,fr1705,fr1706,fr16,fr1707,fr21,fr63,fr2038,fr1709,fr11,fr79,fr2037,fr1710,fr128,fr32,fr1711],[12,4,10,1,3,8,12,18,8,12,24,12,20,14,6,6,24,6]⟩,⟨[fr0,fr2043,fr137,fr2044,fr2045,fr2046,fr18,fr2047,fr416,fr116,fr125,fr126,fr417,fr128,fr148,fr2048,fr419,fr2049],[612,1222,494,40,51,247,376,706,498,1222,532,490,306,494,1264,114,306,104]⟩,⟨[fr0,fr1704,fr131,fr1705,fr1706,fr16,fr1707,fr21,fr63,fr2038,fr1709,fr11,fr79,fr2037,fr1710,fr128,fr32,fr1711],[12,4,10,1,3,8,12,18,8,12,24,12,20,14,6,6,24,6]⟩,⟨[fr0,fr1704,fr1913,fr129,fr1914,fr2018,fr2019,fr2108,fr63,fr1867,fr2109,fr622,fr2022,fr139,fr2110,fr229,fr2111,fr2112],[840,65,6,178,2474,70,600,30,393,133,911,106,178,1551,840,2921,106,45]⟩,⟨[fr67,fr40,fr468,fr1879,fr139,fr2177,fr2178,fr1860,fr2179,fr2180,fr478,fr2145,fr11,fr479,fr166,fr148,fr1902,fr2181],[182,1896,203,768,1780,16,158,1408,7,200,1496,1580,1864,748,4408,1272,748,100]⟩,⟨[fr0,fr1704,fr131,fr1705,fr1706,fr16,fr1707,fr21,fr63,fr2038,fr1709,fr11,fr79,fr2037,fr1710,fr128,fr32,fr1711],[12,4,10,1,3,8,12,18,8,12,24,12,20,14,6,6,24,6]⟩,⟨[fr73,fr74,fr573,fr574,fr4,fr63,fr7,fr576,fr9,fr1216,fr39,fr10,fr79,fr157,fr16,fr577,fr338],[292,544,52,339,807,662,866,188,506,124,554,624,584,678,1372,188,360]⟩,⟨[fr73,fr74,fr573,fr574,fr4,fr18,fr641,fr635,fr9,fr146,fr78,fr10,fr79,fr642,fr16,fr638,fr338],[8,20,1,27,36,10,70,6,32,124,2,12,16,54,24,6,28]⟩,⟨[fr0,fr34,fr1806,fr1725,fr2194,fr619,fr1727,fr1728,fr2195,fr146,fr2196,fr1339,fr29,fr1025,fr49,fr2197,fr1730,fr2198],[12,10,12,1,10,9,6,6,6,30,10,20,12,8,24,2,12,2]⟩,⟨[fr67,fr40,fr1878,fr21,fr470,fr0,fr148,fr474,fr2214,fr68,fr11,fr496,fr479,fr1332,fr32,fr2215,fr480,fr2216],[1,12,16,14,1,10,12,4,9,34,12,15,6,18,24,12,6,2]⟩,⟨[fr0,fr1,fr1753,fr193,fr18,fr1611,fr1613,fr58,fr16,fr27,fr1614,fr1787,fr623,fr29,fr1761,fr1353,fr49,fr1749],[88,10,42,20,34,4,11,28,26,24,16,25,102,6,42,50,96,24]⟩]
private theorem frk24:FQ.allOk 17 frc24=true:=by decide +kernel
private noncomputable def frc25:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17],[36,6,4,1,9,2,20,6,6,4,16,12,10,4,12,2,24,20]⟩,⟨[fr0,fr1,fr2,fr21,fr22,fr23,fr24,fr6,fr25,fr26,fr27,fr28,fr11,fr29,fr30,fr14,fr31,fr32,fr33],[36,6,14,10,1,9,2,20,4,10,6,4,16,12,14,12,2,24,20]⟩,⟨[fr67,fr40,fr2,fr102,fr18,fr167,fr168,fr169,fr170,fr171,fr39,fr172,fr29,fr173,fr112,fr174,fr25,fr49,fr175],[2,12,6,2,2,1,5,14,16,6,16,8,12,6,10,16,14,24,4]⟩,⟨[fr0,fr34,fr196,fr197,fr198,fr199,fr200,fr137,fr201,fr202,fr203,fr204,fr29,fr205,fr206,fr207,fr208,fr209,fr49],[1512,28,21,42,24,126,84,468,1152,52,7,28,1464,364,28,168,2676,510,3308]⟩,⟨[fr0,fr34,fr196,fr197,fr231,fr232,fr137,fr233,fr148,fr49,fr234,fr204,fr227,fr206,fr207,fr235,fr16,fr229,fr236],[12,22,3,6,1,4,4,13,3,2,16,6,12,22,8,20,14,24,4]⟩,⟨[fr73,fr248,fr249,fr250,fr195,fr251,fr252,fr21,fr253,fr254,fr78,fr227,fr255,fr79,fr256,fr229,fr95],[3,7,6,8,14,1,6,4,6,3,12,12,6,6,6,24,11]⟩,⟨[fr67,fr40,fr311,fr249,fr312,fr313,fr314,fr315,fr316,fr0,fr25,fr108,fr28,fr317,fr11,fr131,fr32,fr277],[5,100,10,30,20,2,5,30,45,14,10,30,14,90,56,45,122,5]⟩,⟨[fr73,fr137,fr2,fr318,fr319,fr320,fr239,fr63,fr321,fr215,fr6,fr322,fr125,fr10,fr111,fr79,fr323,fr148],[10,20,30,4,5,25,70,8,30,8,50,40,80,52,30,20,50,124]⟩,⟨[fr0,fr1,fr2,fr193,fr3,fr4,fr58,fr308,fr242,fr9,fr240,fr339,fr11,fr30,fr340,fr166,fr63,fr16],[32,5,6,10,1,8,2,4,6,4,2,1,12,6,2,24,19,24]⟩,⟨[fr67,fr40,fr2,fr219,fr139,fr220,fr221,fr0,fr49,fr253,fr181,fr341,fr227,fr342,fr111,fr256,fr16,fr229,fr343],[8,12,6,4,50,8,1,4,12,6,12,9,12,32,6,18,10,24,4]⟩,⟨[fr73,fr248,fr381,fr382,fr383,fr384,fr385,fr386,fr387,fr388,fr78,fr29,fr389,fr79,fr112,fr390,fr391,fr392,fr393],[180,142,61,27,60,176,710,6,552,118,1414,720,276,360,352,2134,276,166,62]⟩,⟨[fr0,fr302,fr303,fr394,fr304,fr395,fr137,fr270,fr39,fr396,fr378,fr43,fr397,fr398,fr399,fr63,fr21,fr400],[60,4,5,25,70,40,28,8,50,20,80,52,30,40,50,10,124,30]⟩,⟨[fr0,fr409,fr58,fr427,fr428,fr25,fr429,fr430,fr431,fr146,fr432,fr10,fr433,fr128,fr92,fr40,fr148,fr434],[12,2,2,1,5,8,10,2,8,8,12,12,6,10,16,14,24,6]⟩,⟨[fr0,fr409,fr193,fr438,fr439,fr440,fr441,fr442,fr443,fr444,fr10,fr445,fr112,fr446,fr195,fr447,fr148,fr448,fr449],[720,25,40,16,60,30,520,25,192,120,688,360,100,40,1260,492,1456,600,360]⟩,⟨[fr0,fr426,fr427,fr428,fr429,fr464,fr137,fr18,fr312,fr443,fr416,fr10,fr465,fr466,fr128,fr92,fr40,fr148,fr467],[36,7,3,14,41,20,7,22,46,12,16,36,18,20,28,72,42,72,18]⟩,⟨[fr67,fr40,fr468,fr469,fr470,fr471,fr472,fr473,fr474,fr146,fr387,fr11,fr389,fr128,fr475,fr174,fr18,fr32,fr476],[4,12,1,1,1,1,10,8,4,2,12,12,6,8,6,16,14,24,6]⟩,⟨[fr73,fr528,fr529,fr536,fr537,fr538,fr539,fr540,fr63,fr346,fr227,fr541,fr542,fr209,fr543,fr522,fr229,fr544,fr545],[28,6,88,6,2,428,12,3,182,328,24,6,33,112,12,56,48,12,106]⟩,⟨[fr73,fr528,fr137,fr536,fr537,fr539,fr63,fr195,fr346,fr546,fr378,fr541,fr547,fr209,fr543,fr522,fr229,fr544],[2,3,4,3,1,9,14,6,4,2,9,3,12,8,6,4,24,6]⟩,⟨[fr501,fr58,fr502,fr567,fr212,fr21,fr131,fr568,fr215,fr229,fr322,fr125,fr10,fr569,fr570,fr148,fr571,fr572],[21,36,3,16,27,9,30,48,12,48,6,75,36,21,34,72,18,42]⟩,⟨[fr73,fr74,fr358,fr278,fr578,fr579,fr23,fr25,fr580,fr581,fr28,fr39,fr11,fr79,fr112,fr582,fr32,fr583,fr523],[42,108,2,5,139,2,184,48,356,30,164,634,60,84,6,272,120,28,144]⟩,⟨[fr501,fr58,fr502,fr212,fr21,fr131,fr593,fr215,fr240,fr594,fr322,fr125,fr629,fr153,fr630,fr148,fr631,fr632],[7,12,1,9,3,10,16,4,16,16,2,25,7,12,6,24,6,14]⟩,⟨[fr73,fr74,fr573,fr574,fr4,fr634,fr63,fr635,fr9,fr6,fr245,fr10,fr636,fr79,fr637,fr16,fr638,fr338],[32,80,4,38,24,25,32,24,20,76,26,48,75,64,76,96,24,4]⟩,⟨[fr73,fr74,fr573,fr574,fr4,fr63,fr7,fr576,fr9,fr39,fr10,fr79,fr639,fr157,fr16,fr577,fr640,fr338],[122,212,23,141,348,356,420,76,256,282,276,244,62,282,552,200,62,164]⟩,⟨[fr73,fr528,fr529,fr559,fr560,fr643,fr561,fr39,fr644,fr310,fr378,fr29,fr532,fr79,fr543,fr645,fr49,fr646,fr566],[14,39,44,1,9,6,5,6,56,6,50,12,39,28,47,82,24,47,1]⟩,⟨[fr0,fr34,fr176,fr177,fr21,fr178,fr146,fr707,fr131,fr180,fr181,fr6,fr125,fr708,fr709,fr637,fr129,fr25],[12,6,1,3,4,6,5,3,4,6,2,6,12,14,6,6,16,24]⟩,⟨[fr0,fr302,fr303,fr394,fr304,fr395,fr137,fr713,fr270,fr39,fr378,fr43,fr397,fr398,fr399,fr63,fr21,fr400],[60,4,5,25,70,40,28,20,8,50,80,52,10,40,50,10,124,10]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr726,fr58,fr727,fr242,fr90,fr11,fr728,fr14,fr729,fr492,fr166,fr63,fr16],[92,11,28,4,24,6,14,4,24,16,30,18,22,4,28,36,49,96]⟩,⟨[fr0,fr1,fr2,fr3,fr714,fr25,fr4,fr58,fr7,fr757,fr6,fr11,fr14,fr687,fr323,fr166,fr63,fr16],[20,2,6,1,1,8,10,4,8,6,2,12,4,6,2,24,16,24]⟩,⟨[fr73,fr137,fr759,fr760,fr18,fr325,fr63,fr312,fr146,fr125,fr10,fr761,fr522,fr642,fr0,fr148,fr762,fr763],[1,8,1,1,8,10,10,8,2,12,12,6,2,2,1,24,12,6]⟩,⟨[fr0,fr1,fr2,fr3,fr714,fr25,fr764,fr4,fr58,fr18,fr765,fr716,fr39,fr10,fr11,fr14,fr112,fr16,fr766],[20,2,6,1,1,8,6,10,4,8,16,6,18,24,12,4,2,24,16]⟩,⟨[fr501,fr58,fr502,fr18,fr212,fr21,fr593,fr215,fr240,fr594,fr125,fr10,fr629,fr630,fr137,fr148,fr631,fr632],[9,24,2,8,18,11,12,4,12,12,15,24,9,12,10,48,12,18]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr18,fr308,fr242,fr240,fr339,fr90,fr11,fr14,fr492,fr340,fr166,fr63,fr16],[36,6,6,1,8,4,8,6,6,1,4,12,12,6,2,24,20,24]⟩,⟨[fr501,fr58,fr616,fr193,fr617,fr618,fr619,fr32,fr195,fr817,fr623,fr227,fr624,fr625,fr630,fr25,fr229,fr818],[3,12,1,4,3,1,9,10,6,4,3,3,3,9,6,5,24,6]⟩,⟨[fr0,fr1,fr208,fr21,fr22,fr23,fr58,fr26,fr841,fr842,fr11,fr29,fr843,fr493,fr844,fr700,fr32,fr845,fr846],[16,1,2,4,1,8,10,4,1,4,24,12,6,2,2,1,24,16,6]⟩,⟨[fr0,fr1,fr208,fr3,fr58,fr18,fr849,fr8,fr850,fr90,fr10,fr110,fr14,fr54,fr851,fr700,fr16,fr852],[44,5,36,2,14,24,32,12,18,8,84,24,10,32,36,11,48,44]⟩,⟨[fr0,fr1,fr208,fr3,fr18,fr849,fr8,fr850,fr90,fr10,fr11,fr332,fr14,fr54,fr851,fr700,fr16,fr852],[44,5,36,2,24,32,12,18,8,84,24,14,10,32,36,11,48,44]⟩]
private theorem frk25:FQ.allOk 18 frc25=true:=by decide +kernel
private noncomputable def frc26:List FQ.C:=[⟨[fr0,fr1,fr2,fr312,fr22,fr23,fr855,fr58,fr27,fr28,fr856,fr720,fr14,fr492,fr857,fr63,fr32,fr858],[1900,214,354,74,87,734,12,232,354,224,37,1044,428,354,74,844,2500,88]⟩,⟨[fr0,fr1,fr2,fr21,fr22,fr859,fr23,fr39,fr58,fr139,fr860,fr29,fr350,fr861,fr14,fr717,fr112,fr63,fr32],[20,2,6,2,1,1,10,12,4,8,6,12,8,12,4,6,2,4,24]⟩,⟨[fr0,fr1,fr2,fr21,fr22,fr859,fr23,fr39,fr863,fr860,fr29,fr350,fr861,fr14,fr717,fr112,fr63,fr32],[28,4,14,10,1,1,10,12,8,6,12,8,12,8,14,2,6,24]⟩,⟨[fr0,fr1,fr131,fr3,fr831,fr4,fr18,fr866,fr757,fr146,fr11,fr352,fr867,fr14,fr128,fr63,fr16,fr868,fr869],[28,4,2,1,1,10,8,16,4,16,12,8,2,8,2,10,24,8,2]⟩,⟨[fr0,fr1,fr2,fr312,fr18,fr870,fr560,fr871,fr815,fr561,fr872,fr227,fr14,fr687,fr873,fr209,fr63,fr49,fr874],[24,3,2,2,4,1,8,4,6,4,1,12,6,2,2,6,9,24,8]⟩,⟨[fr0,fr1,fr208,fr237,fr238,fr239,fr58,fr8,fr215,fr875,fr10,fr14,fr876,fr848,fr195,fr148,fr684,fr877],[220,10,10,4,15,130,128,20,48,5,172,20,70,10,320,364,160,70]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr931,fr932,fr63,fr561,fr644,fr29,fr541,fr542,fr933,fr79,fr49,fr544],[5910,7480,16800,7480,102,570,4500,20,305,17034,1914,23640,6636,7480,30835,3140,11820,13882,3140]⟩,⟨[fr73,fr74,fr958,fr7,fr959,fr960,fr961,fr962,fr963,fr63,fr964,fr965,fr966,fr172,fr967,fr79,fr968,fr49,fr638],[2313,5892,2337,9348,10299,36,280,2400,120,1824,4414,10299,424,652,3288,4626,4414,17655,4838]⟩,⟨[fr501,fr58,fr616,fr1033,fr193,fr1034,fr1035,fr125,fr21,fr1036,fr1037,fr1038,fr43,fr262,fr1039,fr1040,fr1041,fr240,fr1042],[9,24,2,2,12,2,18,15,16,12,28,4,20,24,9,8,12,20,12]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr931,fr932,fr63,fr561,fr644,fr29,fr541,fr542,fr933,fr79,fr49,fr544],[5910,7480,16800,7480,102,570,4500,20,305,17034,1914,23640,6636,7480,30835,3140,11820,13882,3140]⟩,⟨[fr0,fr409,fr193,fr265,fr1167,fr1168,fr1169,fr1170,fr1171,fr148,fr1172,fr310,fr1173,fr1174,fr1175,fr1176,fr208,fr32,fr1177],[840,6,24,840,9,70,600,30,53,456,840,106,24,163,822,53,1473,2679,53]⟩,⟨[fr73,fr74,fr573,fr574,fr25,fr4,fr641,fr635,fr9,fr146,fr10,fr389,fr79,fr642,fr16,fr638,fr763,fr338],[6,12,1,17,24,26,40,4,4,74,12,2,12,34,24,8,2,12]⟩,⟨[fr73,fr74,fr573,fr574,fr25,fr4,fr641,fr635,fr9,fr146,fr10,fr389,fr79,fr642,fr16,fr638,fr763,fr338],[6,12,1,17,24,26,40,4,4,74,12,2,12,34,24,8,2,12]⟩,⟨[fr0,fr1,fr366,fr367,fr192,fr368,fr1291,fr39,fr58,fr181,fr44,fr125,fr1292,fr14,fr47,fr25,fr1293,fr1294],[360,60,3,10,230,90,120,155,91,146,220,114,60,120,120,243,60,155]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr1291,fr39,fr58,fr181,fr1295,fr44,fr195,fr1292,fr14,fr47,fr25,fr1293,fr1294],[980,125,12,40,360,20,505,134,124,460,650,456,240,250,20,972,240,505]⟩,⟨[fr0,fr1,fr366,fr367,fr368,fr1291,fr39,fr181,fr1295,fr44,fr125,fr1292,fr14,fr47,fr209,fr25,fr1293,fr1294],[980,125,12,40,360,20,505,124,460,650,456,240,250,20,134,972,240,505]⟩,⟨[fr0,fr1,fr324,fr18,fr325,fr229,fr1299,fr697,fr1300,fr370,fr125,fr10,fr1301,fr14,fr54,fr148,fr1302,fr788],[32,2,2,28,12,21,3,6,16,40,24,24,12,4,16,48,12,30]⟩,⟨[fr0,fr1,fr208,fr237,fr238,fr239,fr240,fr242,fr215,fr1388,fr125,fr10,fr12,fr493,fr1389,fr148,fr1333,fr243],[476,74,10,4,15,130,134,90,48,5,378,172,186,148,10,364,90,134]⟩,⟨[fr0,fr1,fr208,fr3,fr18,fr849,fr8,fr9,fr850,fr10,fr11,fr12,fr14,fr54,fr851,fr700,fr16,fr852],[36,6,18,1,12,16,6,4,9,42,12,14,12,16,18,2,24,22]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr316,fr1395,fr1044,fr63,fr28,fr1396,fr644,fr11,fr1047,fr636,fr933,fr79,fr32,fr646],[5910,7480,16800,102,570,4500,20,305,9554,1914,7480,23640,6636,7480,23355,3140,11820,13882,3140]⟩,⟨[fr73,fr528,fr529,fr559,fr16,fr560,fr262,fr129,fr561,fr1397,fr644,fr378,fr29,fr1398,fr1399,fr933,fr79,fr49,fr646],[4,7,4,1,4,9,11,6,2,18,16,2,2,7,10,6,8,24,6]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr931,fr932,fr63,fr561,fr542,fr644,fr29,fr541,fr933,fr79,fr49,fr544],[5910,7480,16800,7480,102,570,4500,20,305,17034,1914,30835,23640,6636,7480,3140,11820,13882,3140]⟩,⟨[fr0,fr1,fr1610,fr1611,fr1612,fr1613,fr25,fr58,fr16,fr814,fr686,fr1614,fr6,fr623,fr29,fr493,fr1615,fr49,fr1616],[176,20,42,8,13,85,42,56,10,84,48,32,26,162,96,40,26,192,132]⟩,⟨[fr73,fr74,fr358,fr1628,fr1629,fr1630,fr1631,fr1632,fr63,fr1184,fr1633,fr39,fr227,fr129,fr1634,fr522,fr229,fr583,fr1635],[272,776,64,654,26,436,156,39,464,156,418,1308,312,771,372,544,624,92,314]⟩,⟨[fr501,fr58,fr548,fr1645,fr1646,fr1647,fr645,fr748,fr40,fr229,fr1499,fr750,fr938,fr43,fr1648,fr1649,fr555,fr146,fr904],[31,224,44,76,31,4,136,36,28,128,152,24,84,173,31,48,88,96,52]⟩,⟨[fr73,fr2,fr1651,fr1652,fr1653,fr32,fr1654,fr962,fr1655,fr63,fr1184,fr39,fr29,fr129,fr1656,fr522,fr0,fr49,fr1657],[294,588,1176,11,98,1234,784,698,92,617,588,2352,1154,1452,196,588,913,2363,258]⟩,⟨[fr73,fr137,fr2,fr1651,fr1658,fr49,fr1654,fr1659,fr63,fr1660,fr153,fr1184,fr39,fr378,fr227,fr1661,fr522,fr0,fr229],[3,12,12,18,2,44,12,18,8,14,12,12,36,6,6,18,6,7,48]⟩,⟨[fr73,fr137,fr2,fr1651,fr1658,fr49,fr1654,fr1659,fr63,fr1660,fr1668,fr1184,fr39,fr378,fr227,fr1661,fr522,fr229,fr1669],[1,8,8,9,1,22,8,9,3,7,6,6,24,15,3,9,2,24,4]⟩,⟨[fr73,fr137,fr1670,fr7,fr1671,fr1672,fr1673,fr1674,fr1675,fr63,fr108,fr474,fr6,fr623,fr11,fr522,fr1615,fr32,fr1676],[85,440,525,1050,29,65,445,680,175,368,390,173,890,1235,722,170,890,1589,390]⟩,⟨[fr73,fr137,fr1670,fr129,fr1677,fr1678,fr1679,fr1680,fr1681,fr63,fr1184,fr1614,fr1682,fr623,fr29,fr522,fr1683,fr49,fr1684],[85,440,525,160,29,65,445,680,175,368,390,173,1050,1235,722,170,890,1589,390]⟩,⟨[fr0,fr1,fr131,fr3,fr831,fr4,fr146,fr1716,fr1717,fr10,fr11,fr352,fr867,fr14,fr128,fr16,fr869,fr830],[28,4,10,1,1,10,18,8,20,12,12,8,6,8,2,24,6,18]⟩,⟨[fr0,fr1,fr1610,fr18,fr1611,fr1612,fr1613,fr1722,fr25,fr58,fr195,fr686,fr29,fr811,fr1723,fr14,fr1141,fr112,fr49],[28,1,10,6,2,13,31,12,39,14,38,12,24,16,29,2,12,26,48]⟩,⟨[fr0,fr1732,fr1733,fr131,fr1734,fr1735,fr1718,fr63,fr1736,fr1737,fr7,fr29,fr312,fr811,fr833,fr1738,fr49,fr1739,fr1740],[12,4,22,14,1,9,4,10,6,2,22,12,4,4,4,6,24,14,6]⟩,⟨[fr73,fr74,fr1617,fr18,fr1750,fr169,fr1117,fr1748,fr1119,fr78,fr29,fr139,fr811,fr1751,fr1023,fr522,fr81,fr49,fr1752],[14,44,72,150,1,9,70,6,52,4,12,72,8,6,70,28,36,24,6]⟩,⟨[fr0,fr1,fr1753,fr18,fr1754,fr1755,fr1674,fr1756,fr474,fr1757,fr623,fr1758,fr327,fr1759,fr14,fr1023,fr32,fr1749,fr846],[312,48,114,228,3,10,90,119,31,28,339,114,210,60,96,119,243,29,60]⟩,⟨[fr0,fr1,fr1610,fr1611,fr1612,fr1613,fr1722,fr25,fr58,fr1760,fr195,fr686,fr1761,fr811,fr14,fr1141,fr112,fr49,fr1616],[76,1,39,6,39,93,23,111,42,4,114,36,72,56,2,23,78,144,13]⟩]
private theorem frk26:FQ.allOk 18 frc26=true:=by decide +kernel
private noncomputable def frc27:List FQ.C:=[⟨[fr0,fr1,fr1753,fr18,fr1611,fr1613,fr1756,fr58,fr1748,fr27,fr1614,fr623,fr1761,fr14,fr1023,fr843,fr49,fr1749,fr846],[84,6,60,150,5,45,70,48,30,4,20,108,60,12,70,26,120,16,26]⟩,⟨[fr501,fr58,fr1768,fr7,fr959,fr1778,fr233,fr1779,fr137,fr49,fr1780,fr1781,fr262,fr1782,fr1783,fr968,fr240,fr1784,fr1785],[342,180,1368,2736,342,15,132,3,61,10,1392,48,180,342,64,1392,451,72,19]⟩,⟨[fr0,fr1,fr1753,fr129,fr18,fr1789,fr1790,fr1791,fr58,fr815,fr1792,fr45,fr357,fr14,fr1793,fr312,fr229,fr1616,fr1703],[144,3,78,58,156,11,69,1,75,52,29,82,132,6,58,212,269,52,78]⟩,⟨[fr0,fr1704,fr131,fr1705,fr1706,fr1707,fr21,fr1708,fr1798,fr146,fr65,fr1018,fr110,fr1799,fr128,fr32,fr1800,fr1801,fr1712],[12,4,6,1,7,16,6,8,20,20,12,24,12,6,14,24,12,6,2]⟩,⟨[fr0,fr34,fr1806,fr139,fr21,fr1831,fr1424,fr1832,fr18,fr1833,fr1834,fr1339,fr227,fr45,fr332,fr1729,fr1835,fr182,fr1836],[36,4,14,10,28,3,21,1,1,4,5,58,36,18,17,4,10,77,15]⟩,⟨[fr0,fr1704,fr1705,fr1706,fr1707,fr1718,fr21,fr129,fr1743,fr11,fr1889,fr833,fr128,fr462,fr81,fr18,fr32,fr1890,fr1891],[12,12,1,12,21,12,12,30,5,12,6,12,24,35,11,14,24,6,1]⟩,⟨[fr0,fr1732,fr1913,fr208,fr1914,fr1915,fr1916,fr1917,fr1718,fr1867,fr1709,fr11,fr1889,fr833,fr496,fr81,fr32,fr1918,fr1740],[120,6,6,36,12,3,10,90,11,19,14,114,60,11,201,84,243,95,60]⟩,⟨[fr67,fr40,fr468,fr1931,fr312,fr1906,fr1932,fr1933,fr18,fr1790,fr1939,fr387,fr29,fr389,fr112,fr174,fr148,fr49,fr391],[8,36,4,4,18,8,3,3,8,30,24,60,36,18,6,56,42,72,18]⟩,⟨[fr73,fr74,fr1617,fr18,fr1750,fr169,fr1117,fr1945,fr63,fr1946,fr139,fr1119,fr78,fr29,fr1751,fr79,fr1023,fr49,fr1752],[28,88,134,268,2,12,132,3,74,8,143,108,10,24,12,56,132,48,12]⟩,⟨[fr73,fr74,fr265,fr297,fr298,fr87,fr360,fr1966,fr63,fr9,fr1967,fr1358,fr10,fr1226,fr79,fr15,fr16,fr1968],[2325,7620,11685,18,140,1200,60,130,5586,326,11685,9560,1644,11685,4650,130,15363,9430]⟩,⟨[fr73,fr74,fr265,fr297,fr298,fr87,fr360,fr1966,fr63,fr9,fr1967,fr1226,fr1358,fr1976,fr79,fr15,fr16,fr1968],[2325,7620,13329,18,140,1200,60,130,5586,326,13329,11685,9560,1644,4650,130,17007,9430]⟩,⟨[fr73,fr74,fr1617,fr18,fr1750,fr1983,fr169,fr1137,fr63,fr1183,fr195,fr108,fr29,fr967,fr811,fr79,fr1141,fr112,fr49],[60,72,136,382,14,55,181,84,98,134,194,84,32,136,380,120,84,110,336]⟩,⟨[fr73,fr137,fr2,fr1651,fr25,fr1658,fr1662,fr1659,fr1660,fr1668,fr1184,fr378,fr1661,fr45,fr79,fr1984,fr207,fr229],[2,4,14,12,34,1,1,10,12,8,6,12,12,32,4,14,2,24]⟩,⟨[fr73,fr137,fr1856,fr1857,fr1985,fr1790,fr1986,fr1987,fr1988,fr1989,fr623,fr29,fr1990,fr350,fr79,fr1023,fr639,fr49,fr1752],[37,44,142,320,16,114,228,15,172,36,192,5,187,152,74,228,96,384,96]⟩,⟨[fr501,fr58,fr1995,fr1996,fr193,fr984,fr1997,fr1998,fr1999,fr2000,fr21,fr49,fr2001,fr2002,fr262,fr2003,fr2004,fr240,fr2005],[482,252,6,1928,3880,482,21,176,9,2,95,22,1928,40,252,482,1928,617,17]⟩,⟨[fr73,fr137,fr1670,fr129,fr1677,fr1678,fr1679,fr1680,fr1681,fr63,fr1184,fr1614,fr1682,fr623,fr29,fr79,fr1683,fr49,fr1684],[85,440,525,160,29,65,445,680,175,368,390,173,1050,1235,722,170,890,1589,390]⟩,⟨[fr0,fr1704,fr7,fr1734,fr2006,fr32,fr1735,fr21,fr63,fr195,fr2033,fr2034,fr29,fr79,fr1853,fr1799,fr112,fr49,fr2035],[12,4,2,1,3,8,12,18,8,12,12,2,12,8,14,6,6,24,6]⟩,⟨[fr0,fr1704,fr1705,fr1706,fr16,fr1707,fr21,fr63,fr1798,fr146,fr2033,fr2036,fr11,fr79,fr2037,fr1799,fr128,fr32,fr1801],[12,4,1,3,8,12,18,8,12,10,12,2,12,20,14,6,6,24,6]⟩,⟨[fr0,fr1704,fr7,fr1734,fr2006,fr32,fr1735,fr21,fr63,fr195,fr2033,fr2034,fr29,fr79,fr1853,fr1799,fr112,fr49,fr2035],[12,4,2,1,3,8,12,18,8,12,12,2,12,8,14,6,6,24,6]⟩,⟨[fr0,fr1704,fr1705,fr1706,fr16,fr1707,fr21,fr63,fr1798,fr146,fr2033,fr2036,fr11,fr79,fr2037,fr1799,fr128,fr32,fr1801],[12,4,1,3,8,12,18,8,12,10,12,2,12,20,14,6,6,24,6]⟩,⟨[fr0,fr34,fr1724,fr2082,fr2083,fr2132,fr2133,fr1998,fr58,fr2134,fr2135,fr2136,fr2137,fr2138,fr227,fr2139,fr2140,fr207,fr229],[48,56,16,1,19,4,4,40,119,32,24,56,73,14,48,92,56,8,40]⟩,⟨[fr0,fr1704,fr7,fr1734,fr2006,fr32,fr1735,fr21,fr63,fr195,fr2033,fr2034,fr29,fr79,fr1853,fr1799,fr112,fr49,fr2035],[12,4,2,1,3,8,12,18,8,12,12,2,12,8,14,6,6,24,6]⟩,⟨[fr0,fr1704,fr1705,fr1706,fr16,fr1707,fr21,fr63,fr1798,fr146,fr2033,fr2036,fr11,fr79,fr2037,fr1799,fr128,fr32,fr1801],[12,4,1,3,8,12,18,8,12,10,12,2,12,20,14,6,6,24,6]⟩]
private theorem frk27:FQ.allOk 18 frc27=true:=by decide +kernel
private noncomputable def frc28:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr18,fr19,fr8,fr9,fr20,fr10,fr11,fr13,fr14,fr15,fr16,fr17],[36,6,4,1,9,2,20,4,10,6,4,10,16,12,4,12,2,24,20]⟩,⟨[fr67,fr40,fr2,fr219,fr220,fr221,fr222,fr21,fr223,fr224,fr225,fr226,fr6,fr227,fr228,fr207,fr174,fr16,fr229,fr230],[1,144,72,16,32,12,64,116,162,5,180,72,180,144,72,128,224,168,288,42]⟩,⟨[fr73,fr248,fr249,fr250,fr153,fr257,fr258,fr21,fr259,fr260,fr261,fr78,fr262,fr263,fr79,fr264,fr240,fr95],[3,7,6,8,14,1,6,4,6,14,3,12,12,6,6,6,24,11]⟩,⟨[fr67,fr40,fr311,fr249,fr312,fr139,fr344,fr345,fr0,fr16,fr253,fr346,fr347,fr227,fr348,fr255,fr264,fr131,fr229,fr277],[6,36,6,6,12,18,1,6,4,12,6,20,9,12,32,12,18,14,24,6]⟩,⟨[fr501,fr58,fr616,fr617,fr618,fr275,fr619,fr32,fr620,fr621,fr39,fr622,fr623,fr624,fr625,fr626,fr229,fr627,fr628],[12,36,4,12,3,4,27,30,18,14,2,2,54,12,36,18,72,6,18]⟩,⟨[fr0,fr1,fr2,fr3,fr714,fr4,fr715,fr58,fr716,fr20,fr90,fr11,fr542,fr14,fr717,fr718,fr166,fr63,fr16],[20,2,6,1,1,6,2,4,6,2,4,12,6,4,6,2,16,16,24]⟩,⟨[fr501,fr58,fr548,fr745,fr746,fr25,fr747,fr748,fr40,fr749,fr750,fr751,fr125,fr752,fr753,fr555,fr556,fr146,fr595,fr754],[75,256,4,20,75,40,20,180,192,120,16,80,357,75,240,8,104,480,44,104]⟩,⟨[fr501,fr58,fr502,fr777,fr18,fr212,fr131,fr778,fr39,fr10,fr569,fr779,fr582,fr92,fr137,fr148,fr780,fr572,fr597],[12,48,4,19,52,55,14,76,114,48,12,24,38,2,32,96,24,24,10]⟩,⟨[fr501,fr58,fr548,fr745,fr746,fr25,fr747,fr748,fr40,fr749,fr750,fr751,fr125,fr752,fr753,fr555,fr556,fr146,fr595,fr754],[75,256,4,20,75,40,20,180,192,120,16,80,357,75,240,8,104,480,44,104]⟩,⟨[fr0,fr1,fr2,fr312,fr825,fr826,fr827,fr146,fr58,fr686,fr828,fr90,fr10,fr11,fr687,fr493,fr829,fr16,fr830],[380,50,90,10,4,15,130,200,48,90,5,48,240,172,90,100,10,364,200]⟩,⟨[fr0,fr1,fr131,fr3,fr831,fr4,fr832,fr6,fr58,fr7,fr90,fr10,fr11,fr833,fr834,fr493,fr128,fr16,fr835,fr17],[16,1,10,1,5,14,12,15,10,16,4,6,12,12,6,2,10,24,6,15]⟩,⟨[fr0,fr1,fr324,fr325,fr836,fr39,fr21,fr837,fr6,fr787,fr125,fr10,fr47,fr838,fr493,fr148,fr758,fr839,fr840],[36,6,1,9,2,10,14,20,20,4,26,12,2,6,12,24,10,6,10]⟩,⟨[fr0,fr1,fr131,fr3,fr831,fr4,fr832,fr885,fr6,fr11,fr352,fr14,fr833,fr834,fr128,fr166,fr63,fr16,fr835],[28,4,14,1,7,16,12,20,20,12,8,8,12,6,14,24,18,24,6]⟩,⟨[fr501,fr58,fr548,fr7,fr25,fr886,fr539,fr887,fr888,fr821,fr227,fr262,fr889,fr555,fr207,fr556,fr890,fr137,fr229,fr891],[10,16,1,2,4,1,8,4,1,4,6,12,10,2,24,18,2,15,24,18]⟩,⟨[fr0,fr1,fr208,fr3,fr4,fr58,fr849,fr8,fr850,fr90,fr10,fr11,fr14,fr54,fr909,fr851,fr16,fr852,fr910],[84,6,30,5,30,48,20,4,15,20,108,60,12,20,26,30,120,76,26]⟩,⟨[fr501,fr58,fr507,fr131,fr975,fr976,fr977,fr978,fr148,fr979,fr561,fr980,fr193,fr29,fr610,fr981,fr207,fr49,fr982],[2,12,6,2,1,1,6,2,8,4,4,14,18,12,2,2,2,10,2]⟩,⟨[fr73,fr137,fr983,fr984,fr985,fr986,fr987,fr988,fr989,fr63,fr42,fr990,fr991,fr129,fr992,fr79,fr993,fr207,fr229,fr994],[33,5580,41,16529,476,164,4244,204,688,2492,822,5753,688,10694,5712,66,688,328,19749,388]⟩,⟨[fr73,fr528,fr137,fr18,fr1010,fr1011,fr560,fr952,fr1012,fr1013,fr1014,fr1015,fr29,fr1016,fr1017,fr1018,fr79,fr207,fr49],[8,19,16,80,4,14,50,9,20,52,24,28,48,19,48,72,16,28,96]⟩,⟨[fr73,fr528,fr137,fr18,fr1010,fr560,fr1021,fr952,fr1013,fr1014,fr1022,fr1015,fr644,fr1019,fr227,fr1016,fr79,fr1023,fr49],[2,7,4,6,1,9,2,21,6,6,12,16,18,4,12,7,4,2,12]⟩,⟨[fr73,fr528,fr137,fr18,fr1010,fr560,fr1021,fr952,fr1013,fr1014,fr1022,fr1043,fr644,fr1019,fr227,fr1016,fr79,fr1023,fr49],[2,7,4,6,1,9,2,21,6,6,12,16,18,4,12,7,4,2,12]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr931,fr969,fr63,fr1048,fr644,fr1019,fr29,fr971,fr918,fr79,fr972,fr49],[9235,9430,26860,18245,108,840,7200,360,780,24086,8815,38500,1956,9864,9430,46535,18470,780,30883]⟩,⟨[fr73,fr528,fr529,fr536,fr148,fr1062,fr1063,fr1064,fr1065,fr153,fr954,fr1066,fr971,fr1067,fr1068,fr45,fr79,fr1069,fr140,fr240],[16,3,40,15,52,2,26,44,48,64,12,12,3,24,28,112,32,52,55,60]⟩,⟨[fr501,fr58,fr1090,fr139,fr1091,fr1092,fr1093,fr1094,fr1095,fr1096,fr1097,fr623,fr1098,fr1099,fr1100,fr133,fr1101,fr1069,fr229,fr1102],[159,636,194,1470,701,20,53,41,518,324,154,1089,159,596,940,176,318,82,1446,318]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr63,fr1014,fr1048,fr1019,fr378,fr971,fr974,fr332,fr79,fr972,fr49],[160,55,160,291,12,40,360,20,704,240,236,124,85,55,456,920,320,20,1208]⟩,⟨[fr73,fr528,fr529,fr647,fr129,fr648,fr649,fr240,fr652,fr1103,fr63,fr953,fr937,fr654,fr656,fr657,fr79,fr957,fr140,fr146],[168,111,528,166,664,111,12,56,72,18,84,372,72,20,144,111,336,372,411,288]⟩,⟨[fr73,fr137,fr1115,fr139,fr1116,fr169,fr1117,fr1118,fr1119,fr1120,fr1121,fr11,fr29,fr1122,fr79,fr1023,fr1123,fr32,fr1124,fr1125],[2,4,32,38,1,6,12,12,12,32,3,12,12,6,4,12,6,24,12,6]⟩,⟨[fr501,fr58,fr507,fr131,fr975,fr976,fr977,fr978,fr148,fr979,fr561,fr980,fr193,fr29,fr610,fr981,fr207,fr49,fr982],[2,12,6,2,1,1,6,2,8,4,4,14,18,12,2,2,2,10,2]⟩,⟨[fr73,fr137,fr983,fr984,fr985,fr986,fr987,fr988,fr989,fr63,fr42,fr990,fr991,fr129,fr992,fr79,fr993,fr207,fr229,fr994],[33,5580,41,16529,476,164,4244,204,688,2492,822,5753,688,10694,5712,66,688,328,19749,388]⟩,⟨[fr73,fr528,fr137,fr18,fr1010,fr1011,fr560,fr952,fr1012,fr1013,fr1014,fr1015,fr29,fr1016,fr1017,fr1018,fr79,fr207,fr49],[8,19,16,80,4,14,50,9,20,52,24,28,48,19,48,72,16,28,96]⟩,⟨[fr73,fr74,fr958,fr1133,fr1134,fr1135,fr1136,fr1137,fr1138,fr63,fr108,fr20,fr1139,fr1140,fr78,fr11,fr79,fr1141,fr1142,fr32],[48,48,29,8,12,102,152,72,29,60,72,88,116,24,180,128,96,72,204,296]⟩,⟨[fr501,fr58,fr616,fr1033,fr1034,fr1158,fr1035,fr125,fr21,fr1036,fr1037,fr1038,fr43,fr262,fr1039,fr1040,fr1159,fr1069,fr240,fr1160],[39,96,14,2,8,6,78,69,64,60,112,28,80,96,39,32,48,12,80,48]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr931,fr969,fr63,fr1048,fr644,fr1019,fr29,fr971,fr918,fr79,fr972,fr49],[9235,9430,26860,18245,108,840,7200,360,780,24086,8815,38500,1956,9864,9430,46535,18470,780,30883]⟩,⟨[fr73,fr528,fr529,fr536,fr148,fr1062,fr1063,fr1064,fr1065,fr153,fr954,fr1066,fr971,fr1067,fr1068,fr45,fr79,fr1069,fr140,fr240],[16,3,40,15,52,2,26,44,48,64,12,12,3,24,28,112,32,52,55,60]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr63,fr129,fr1045,fr1219,fr6,fr29,fr1220,fr79,fr769,fr49,fr1221,fr566],[650,68,1148,121,718,1310,1807,950,1708,272,454,982,1452,68,1300,1436,3358,136,398]⟩,⟨[fr73,fr528,fr529,fr647,fr662,fr663,fr229,fr664,fr943,fr63,fr665,fr954,fr1222,fr20,fr262,fr667,fr79,fr671,fr240,fr673],[6638,4080,15812,3474,895,7244,7042,13791,754,2126,13896,2424,2946,11542,10740,4080,13276,14488,24426,1414]⟩,⟨[fr73,fr528,fr529,fr530,fr531,fr316,fr1223,fr1224,fr63,fr28,fr644,fr11,fr1225,fr1226,fr1227,fr79,fr15,fr32,fr1228],[4050,5240,11520,94,390,3280,80,115,6558,1278,16360,4492,5240,10825,2340,8100,80,9454,2340]⟩]
private theorem frk28:FQ.allOk 19 frc28=true:=by decide +kernel
private noncomputable def frc29:List FQ.C:=[⟨[fr73,fr528,fr529,fr250,fr195,fr1229,fr252,fr1230,fr1231,fr1082,fr644,fr378,fr227,fr1225,fr1203,fr1227,fr79,fr1232,fr229,fr1233],[7,6,4,52,52,2,12,24,3,18,24,20,3,6,21,12,14,24,48,12]⟩,⟨[fr73,fr528,fr529,fr25,fr537,fr539,fr1246,fr63,fr1007,fr346,fr1226,fr644,fr227,fr1225,fr1203,fr1227,fr79,fr1247,fr229,fr1233],[31,46,88,18,3,27,6,52,18,12,81,136,25,46,11,18,62,6,72,18]⟩,⟨[fr73,fr528,fr529,fr647,fr648,fr148,fr649,fr650,fr652,fr63,fr653,fr937,fr654,fr1248,fr656,fr667,fr658,fr79,fr1076,fr146],[109,122,220,154,361,36,18,136,298,365,380,108,72,361,73,122,143,218,272,432]⟩,⟨[fr73,fr528,fr529,fr647,fr129,fr1250,fr1251,fr1252,fr1253,fr63,fr944,fr1254,fr644,fr227,fr667,fr1227,fr79,fr948,fr229,fr1255],[110940,110700,275640,73800,295200,3781,14010,125035,1055,90902,139540,41532,164680,160558,110700,69290,221880,139540,345296,69290]⟩,⟨[fr73,fr528,fr137,fr1400,fr148,fr23,fr262,fr580,fr28,fr39,fr1401,fr644,fr11,fr1402,fr1403,fr1227,fr79,fr32,fr1228],[4,13,8,2,8,18,15,12,4,12,28,28,24,13,24,12,8,48,12]⟩,⟨[fr501,fr58,fr616,fr738,fr1417,fr16,fr739,fr952,fr148,fr741,fr979,fr20,fr1418,fr11,fr29,fr1419,fr1353,fr1420,fr32,fr1421],[135,432,12,36,54,296,378,369,256,324,216,384,504,184,432,135,276,384,360,4]⟩,⟨[fr501,fr58,fr616,fr1422,fr193,fr1423,fr1424,fr656,fr32,fr1425,fr1426,fr1427,fr1428,fr29,fr227,fr1429,fr1430,fr256,fr49,fr1431],[26,84,2,160,258,7,18,72,48,52,98,20,45,34,84,26,42,90,70,42]⟩,⟨[fr501,fr58,fr1090,fr139,fr1274,fr1276,fr44,fr137,fr720,fr270,fr1278,fr1279,fr1432,fr623,fr262,fr1098,fr1433,fr256,fr240,fr1102],[18,60,2,26,5,40,48,56,20,16,70,12,5,26,60,18,30,10,50,30]⟩,⟨[fr501,fr58,fr1090,fr139,fr1274,fr1276,fr44,fr137,fr749,fr1436,fr270,fr1278,fr1432,fr623,fr262,fr1098,fr1433,fr256,fr240,fr1102],[19,60,6,38,5,40,39,48,20,4,8,70,5,38,60,19,26,10,50,26]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr560,fr1464,fr58,fr129,fr27,fr561,fr1465,fr1466,fr972,fr492,fr703,fr63,fr49],[52,7,8,14,24,2,18,4,10,12,12,8,24,24,4,8,48,35,72]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr63,fr1014,fr561,fr1048,fr378,fr971,fr974,fr332,fr79,fr972,fr49],[160,55,160,291,12,40,360,20,704,240,124,236,85,55,456,920,320,20,1208]⟩,⟨[fr501,fr58,fr616,fr1422,fr193,fr1482,fr1483,fr1035,fr229,fr1425,fr1427,fr1484,fr44,fr1485,fr1486,fr1430,fr256,fr32,fr240,fr1487],[24,84,4,152,250,24,7,22,40,48,12,41,72,24,84,42,82,14,168,42]⟩,⟨[fr0,fr1,fr2,fr1504,fr193,fr129,fr1505,fr1506,fr748,fr58,fr720,fr1491,fr1507,fr1508,fr1509,fr717,fr264,fr99,fr63,fr240],[20,2,6,2,4,18,18,1,8,4,4,6,14,1,12,6,2,28,18,38]⟩,⟨[fr0,fr1,fr2,fr1504,fr193,fr129,fr1505,fr1506,fr748,fr58,fr1515,fr1491,fr1507,fr1508,fr1509,fr717,fr264,fr99,fr63,fr240],[24,3,10,2,6,14,18,1,8,2,4,6,14,1,12,10,2,28,19,38]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr560,fr1464,fr58,fr129,fr27,fr561,fr1465,fr1466,fr972,fr492,fr703,fr63,fr49],[52,7,8,14,24,2,18,4,10,12,12,8,24,24,4,8,48,35,72]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr16,fr560,fr58,fr1535,fr129,fr27,fr1465,fr1466,fr729,fr492,fr703,fr63,fr49],[44,5,16,10,24,2,16,18,6,4,12,12,24,24,4,16,48,33,72]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr32,fr539,fr40,fr819,fr346,fr39,fr378,fr1545,fr1546,fr556,fr137,fr229,fr558],[6,36,3,6,6,2,8,18,14,12,4,12,18,6,24,12,7,48,12]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr1408,fr63,fr129,fr1045,fr20,fr29,fr1225,fr1555,fr79,fr613,fr49,fr566],[595,174,988,116,769,1496,1359,227,922,1326,696,1538,363,174,1029,1190,1538,2784,284]⟩,⟨[fr73,fr528,fr137,fr1400,fr1558,fr148,fr23,fr63,fr25,fr1559,fr1045,fr6,fr11,fr1560,fr1561,fr79,fr1353,fr769,fr32,fr1562],[12,36,24,6,21,68,75,16,30,108,36,150,118,36,72,24,108,150,144,10]⟩,⟨[fr73,fr528,fr137,fr921,fr129,fr1563,fr1564,fr32,fr697,fr644,fr1565,fr29,fr1566,fr1407,fr1227,fr79,fr1353,fr49,fr1233],[2,6,4,20,32,1,3,6,6,12,6,18,6,12,6,4,12,24,6]⟩,⟨[fr73,fr528,fr529,fr25,fr537,fr539,fr63,fr1007,fr346,fr542,fr644,fr1574,fr227,fr1262,fr547,fr1227,fr79,fr256,fr229,fr1233],[31,46,88,6,3,24,52,12,12,81,136,3,25,46,11,18,62,6,72,18]⟩,⟨[fr73,fr528,fr137,fr1400,fr23,fr1223,fr63,fr139,fr28,fr644,fr11,fr29,fr1578,fr1403,fr1227,fr79,fr15,fr32,fr1228],[14,35,16,6,54,12,65,36,24,80,101,2,35,70,36,28,12,144,36]⟩,⟨[fr501,fr58,fr502,fr567,fr212,fr1581,fr21,fr131,fr568,fr215,fr229,fr1582,fr125,fr1583,fr1584,fr1585,fr1586,fr148,fr571,fr1587],[21,36,3,14,27,6,15,24,42,12,42,12,75,21,36,32,6,72,18,6]⟩,⟨[fr73,fr528,fr1636,fr1637,fr1638,fr223,fr1639,fr63,fr1640,fr6,fr98,fr43,fr262,fr1641,fr1642,fr1643,fr522,fr0,fr240,fr1255],[6,6,12,2,8,12,3,14,8,24,10,36,3,6,21,20,12,1,48,12]⟩,⟨[fr501,fr58,fr548,fr536,fr549,fr539,fr16,fr819,fr346,fr39,fr378,fr1545,fr1546,fr555,fr556,fr137,fr229,fr558,fr1644],[6,68,11,6,2,18,32,44,10,44,20,6,24,22,12,15,48,12,2]⟩,⟨[fr73,fr528,fr137,fr1636,fr1637,fr1638,fr223,fr1639,fr63,fr1640,fr6,fr98,fr43,fr1650,fr1642,fr1643,fr522,fr0,fr240,fr1255],[3,12,36,6,4,4,24,6,28,16,12,2,66,12,48,28,6,5,96,24]⟩,⟨[fr73,fr2,fr1651,fr1658,fr1662,fr49,fr1663,fr1659,fr1664,fr226,fr6,fr378,fr227,fr1661,fr522,fr1665,fr0,fr229,fr1666,fr1667],[3,2,3,1,10,22,2,19,26,6,52,4,9,3,6,20,4,24,4,7]⟩,⟨[fr73,fr528,fr529,fr1685,fr153,fr649,fr645,fr1686,fr652,fr16,fr1103,fr63,fr654,fr656,fr532,fr209,fr522,fr146,fr1687,fr1688],[28,6,88,18,36,2,536,12,12,9,3,212,400,24,6,148,56,48,12,124]⟩,⟨[fr73,fr528,fr529,fr1685,fr153,fr1694,fr1695,fr336,fr1686,fr1696,fr1697,fr63,fr666,fr262,fr667,fr209,fr522,fr240,fr1687,fr673],[125,30,380,90,180,1,10,2310,60,70,10,937,1722,118,30,680,250,241,60,530]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr63,fr1012,fr129,fr6,fr29,fr532,fr1643,fr522,fr769,fr49,fr1132,fr1228],[114,16,156,25,114,556,339,234,178,378,228,300,16,150,228,228,600,236,150]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr148,fr1556,fr6,fr29,fr532,fr1643,fr522,fr769,fr49,fr1132,fr1228,fr566],[262,44,532,43,661,1168,1048,16,1596,2918,516,44,258,524,1322,1032,340,258,412]⟩,⟨[fr0,fr1,fr131,fr3,fr831,fr4,fr146,fr187,fr39,fr1713,fr10,fr11,fr352,fr1714,fr14,fr128,fr16,fr1715,fr830],[28,4,2,1,1,10,18,8,8,12,12,12,8,6,8,2,24,6,18]⟩,⟨[fr0,fr1,fr1753,fr129,fr18,fr1789,fr1790,fr58,fr815,fr1811,fr1792,fr623,fr357,fr14,fr1812,fr1793,fr229,fr1616,fr1813,fr1703],[84,6,20,30,40,5,30,48,4,20,15,108,60,12,26,30,120,56,26,20]⟩,⟨[fr0,fr1,fr1753,fr129,fr18,fr1789,fr1790,fr815,fr1792,fr227,fr45,fr332,fr1814,fr14,fr1793,fr312,fr229,fr1616,fr1813,fr1703],[68,2,40,30,80,5,30,28,15,60,40,36,2,4,30,96,120,32,2,40]⟩,⟨[fr0,fr1,fr1753,fr129,fr18,fr1789,fr1790,fr1815,fr1816,fr623,fr227,fr327,fr45,fr1714,fr14,fr1817,fr229,fr1818,fr1819,fr1703],[92,14,20,18,40,3,18,9,4,96,36,60,16,18,28,18,72,36,18,20]⟩,⟨[fr0,fr1,fr2,fr1820,fr195,fr25,fr1821,fr987,fr148,fr1491,fr1822,fr1823,fr378,fr262,fr717,fr493,fr1824,fr209,fr240,fr1825],[28,4,6,4,6,8,1,6,14,6,3,4,16,12,6,8,6,4,24,18]⟩]
private theorem frk29:FQ.allOk 19 frc29=true:=by decide +kernel
private noncomputable def frc30:List FQ.C:=[⟨[fr73,fr74,fr358,fr1628,fr195,fr25,fr1826,fr223,fr259,fr1827,fr1828,fr262,fr332,fr1829,fr522,fr1824,fr235,fr81,fr240,fr1830],[10,28,6,4,6,8,1,6,6,3,4,12,56,6,20,6,40,32,24,4]⟩,⟨[fr0,fr1,fr1753,fr129,fr18,fr1789,fr1790,fr815,fr1811,fr1792,fr623,fr227,fr332,fr14,fr1812,fr1793,fr229,fr1616,fr1813,fr1703],[84,6,20,30,40,5,30,4,20,15,108,60,48,12,26,30,120,56,26,20]⟩,⟨[fr0,fr1,fr2,fr1820,fr195,fr25,fr1821,fr987,fr1491,fr1822,fr262,fr1783,fr1837,fr14,fr717,fr670,fr1824,fr63,fr240],[28,4,10,8,6,16,1,6,10,3,12,8,8,8,10,8,6,10,24]⟩,⟨[fr67,fr40,fr468,fr1931,fr312,fr1906,fr1932,fr1933,fr18,fr1790,fr1934,fr1935,fr1936,fr29,fr1937,fr112,fr174,fr148,fr49,fr1938],[8,36,4,4,18,8,3,3,8,30,24,36,24,36,18,6,56,42,72,18]⟩,⟨[fr73,fr137,fr1856,fr1919,fr1920,fr1921,fr1923,fr1991,fr1988,fr1992,fr623,fr1979,fr1068,fr350,fr79,fr1141,fr1993,fr229,fr1676,fr1994],[1,32,51,15,30,3,27,49,26,18,66,36,60,16,2,49,18,72,5,18]⟩,⟨[fr73,fr528,fr529,fr1685,fr129,fr662,fr664,fr16,fr943,fr944,fr666,fr262,fr532,fr1227,fr79,fr948,fr240,fr1132,fr1255,fr673],[12,31,24,92,184,2,12,83,3,116,19,24,31,12,24,116,48,16,12,11]⟩,⟨[fr73,fr528,fr529,fr1685,fr129,fr662,fr664,fr16,fr943,fr944,fr666,fr262,fr667,fr1227,fr79,fr948,fr240,fr1132,fr1255,fr673],[12,31,24,92,184,2,12,21,3,116,19,24,31,12,24,116,48,16,12,11]⟩,⟨[fr73,fr1856,fr129,fr18,fr2030,fr1790,fr1811,fr387,fr2031,fr227,fr94,fr174,fr2032,fr79,fr1793,fr0,fr229,fr1676,fr1994,fr1862],[3,4,6,8,1,6,4,8,3,12,24,18,6,6,6,3,24,4,6,4]⟩,⟨[fr73,fr528,fr529,fr139,fr928,fr929,fr930,fr63,fr561,fr644,fr1287,fr378,fr29,fr532,fr1227,fr79,fr1288,fr49,fr1233],[150,200,420,10,4,15,130,248,48,620,5,20,172,200,90,300,10,364,90]⟩,⟨[fr0,fr1704,fr1733,fr131,fr1734,fr2006,fr1735,fr2057,fr2067,fr2021,fr2061,fr2062,fr2063,fr2008,fr2068,fr112,fr25,fr49,fr2069,fr2066],[12,36,24,50,1,29,38,12,64,76,16,12,12,16,6,58,2,24,6,12]⟩,⟨[fr73,fr1856,fr129,fr18,fr2030,fr1790,fr1811,fr387,fr2031,fr227,fr94,fr174,fr2032,fr79,fr1793,fr0,fr229,fr1676,fr1994,fr1862],[3,4,6,8,1,6,4,8,3,12,24,18,6,6,6,3,24,4,6,4]⟩,⟨[fr501,fr58,fr2086,fr2087,fr153,fr1904,fr2088,fr2089,fr2090,fr2091,fr2092,fr78,fr2093,fr2094,fr205,fr350,fr2095,fr146,fr2096],[3,36,32,8,18,19,3,18,24,18,9,59,3,36,42,40,18,72,6]⟩,⟨[fr501,fr58,fr1768,fr959,fr1778,fr2123,fr233,fr1779,fr137,fr2124,fr2125,fr2120,fr1139,fr2126,fr262,fr1782,fr2127,fr1069,fr240,fr2128],[64,36,249,64,3,124,150,1,19,254,4,256,250,8,29,64,7,248,81,1]⟩,⟨[fr0,fr34,fr1724,fr139,fr2083,fr2141,fr2142,fr1998,fr2143,fr58,fr2124,fr2144,fr2137,fr2145,fr2146,fr2147,fr2139,fr2148,fr1069,fr240],[168,262,248,8,416,14,113,233,6,390,262,134,282,8,38,168,306,262,226,500]⟩,⟨[fr0,fr1732,fr1913,fr129,fr1914,fr2018,fr2019,fr2033,fr2022,fr2182,fr227,fr2008,fr2183,fr2184,fr496,fr229,fr2111,fr2185,fr2028,fr2186],[12,12,4,14,8,1,6,6,8,3,12,22,6,6,26,24,6,6,8,4]⟩,⟨[fr0,fr1732,fr1913,fr129,fr1914,fr2018,fr2019,fr2187,fr1955,fr2033,fr2022,fr2182,fr227,fr2008,fr2183,fr2184,fr462,fr16,fr229,fr2185],[12,2,5,38,10,1,6,1,6,12,36,1,12,8,6,2,18,14,24,6]⟩,⟨[fr73,fr1856,fr129,fr18,fr2030,fr1790,fr1811,fr387,fr2031,fr227,fr94,fr174,fr2032,fr79,fr1793,fr0,fr229,fr1676,fr1994,fr1862],[3,4,6,8,1,6,4,8,3,12,24,18,6,6,6,3,24,4,6,4]⟩,⟨[fr73,fr528,fr529,fr1685,fr148,fr662,fr663,fr664,fr2190,fr63,fr665,fr666,fr644,fr262,fr667,fr1227,fr79,fr1069,fr240,fr1255],[594,1628,1404,3256,42,81,1557,2266,20,332,3440,264,2660,972,1628,206,1188,3114,2044,206]⟩,⟨[fr73,fr74,fr358,fr2191,fr1629,fr2192,fr1631,fr1632,fr32,fr1668,fr1184,fr1633,fr20,fr227,fr79,fr1829,fr2193,fr229,fr583,fr1635],[374,860,2086,1068,53,1509,1274,356,224,2136,318,884,3018,636,748,2086,3018,1272,368,672]⟩,⟨[fr501,fr58,fr1768,fr1769,fr2202,fr1770,fr1771,fr952,fr137,fr2203,fr1773,fr1774,fr20,fr2204,fr2205,fr78,fr227,fr2206,fr2207,fr229],[4,12,5,1,4,11,1,10,7,10,6,4,8,14,3,5,12,4,8,10]⟩]
private theorem frk30:FQ.allOk 19 frc30=true:=by decide +kernel
private noncomputable def frc31:List FQ.C:=[⟨[fr501,fr58,fr548,fr536,fr549,fr550,fr539,fr40,fr551,fr552,fr346,fr39,fr546,fr378,fr553,fr554,fr555,fr556,fr229,fr557,fr558],[15,76,4,15,5,10,45,42,30,16,20,30,10,87,15,60,8,24,120,14,14]⟩,⟨[fr501,fr58,fr507,fr508,fr608,fr509,fr6,fr18,fr609,fr28,fr20,fr65,fr610,fr611,fr612,fr613,fr32,fr607,fr614,fr615],[5,24,5,2,22,40,4,32,88,32,132,51,5,24,12,44,48,4,12,24]⟩,⟨[fr73,fr528,fr529,fr647,fr662,fr663,fr664,fr665,fr666,fr20,fr322,fr262,fr667,fr668,fr79,fr669,fr670,fr671,fr240,fr672,fr673],[43,57,112,29,5,43,88,116,27,86,24,33,57,27,86,56,52,86,120,56,7]⟩,⟨[fr501,fr58,fr507,fr508,fr608,fr148,fr509,fr18,fr765,fr6,fr65,fr767,fr768,fr612,fr769,fr131,fr32,fr614,fr615],[3,12,3,1,7,16,16,8,28,42,13,3,12,6,14,2,24,6,4]⟩,⟨[fr501,fr58,fr548,fr536,fr549,fr32,fr539,fr40,fr770,fr552,fr346,fr6,fr771,fr378,fr772,fr773,fr555,fr774,fr229,fr557,fr775],[15,76,4,15,5,20,45,42,30,16,10,30,30,87,15,60,8,14,120,14,14]⟩,⟨[fr501,fr58,fr548,fr7,fr25,fr886,fr539,fr40,fr887,fr888,fr821,fr227,fr262,fr906,fr555,fr774,fr890,fr137,fr229,fr907,fr908],[4,16,1,2,4,1,8,6,4,1,4,4,12,4,2,6,2,7,24,6,8]⟩,⟨[fr73,fr528,fr529,fr250,fr195,fr648,fr912,fr913,fr914,fr915,fr916,fr63,fr644,fr227,fr917,fr918,fr919,fr79,fr920,fr229,fr672],[1971,2446,5436,1278,1278,2446,59,204,1814,730,11,5257,8066,2330,2446,9817,1224,3942,730,4955,1224]⟩,⟨[fr73,fr528,fr137,fr921,fr129,fr746,fr922,fr652,fr923,fr924,fr697,fr644,fr125,fr262,fr925,fr926,fr919,fr79,fr927,fr240,fr672],[10,7,8,112,112,7,4,24,52,6,40,32,41,2,7,46,24,20,52,96,24]⟩,⟨[fr73,fr528,fr745,fr139,fr746,fr934,fr748,fr935,fr63,fr936,fr937,fr938,fr153,fr656,fr939,fr940,fr919,fr79,fr941,fr146,fr942],[30,41,33,132,204,10,60,15,84,76,32,40,163,10,41,110,28,60,76,240,28]⟩,⟨[fr73,fr528,fr529,fr647,fr129,fr662,fr664,fr943,fr63,fr944,fr945,fr644,fr946,fr262,fr947,fr668,fr919,fr79,fr948,fr240,fr672],[552,532,1272,469,1876,78,468,117,336,1016,532,176,312,396,532,540,468,1104,1016,1872,468]⟩,⟨[fr73,fr528,fr529,fr536,fr537,fr539,fr540,fr63,fr949,fr542,fr644,fr821,fr227,fr541,fr547,fr919,fr79,fr950,fr229,fr951],[121,154,340,154,12,72,18,350,12,623,460,48,97,154,47,72,242,12,288,72]⟩,⟨[fr73,fr528,fr529,fr647,fr129,fr662,fr664,fr943,fr952,fr63,fr953,fr954,fr955,fr946,fr262,fr956,fr919,fr79,fr957,fr240,fr672],[184,170,376,193,772,30,180,45,66,252,416,96,236,120,360,170,84,368,416,484,84]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr970,fr63,fr561,fr644,fr29,fr971,fr918,fr919,fr79,fr972,fr49,fr951],[4050,5240,11520,5240,94,390,3280,80,115,11798,1278,16360,4492,5240,21305,2340,8100,80,9454,2340]⟩,⟨[fr73,fr528,fr137,fr536,fr928,fr929,fr930,fr969,fr561,fr973,fr644,fr139,fr29,fr971,fr974,fr919,fr79,fr972,fr49,fr951],[88,213,128,516,12,40,360,20,124,560,392,863,164,213,292,240,176,20,972,240]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr970,fr63,fr561,fr918,fr644,fr29,fr971,fr919,fr79,fr972,fr49,fr951],[4050,5240,11520,5240,94,390,3280,80,115,11798,1278,21305,16360,4492,5240,2340,8100,80,9454,2340]⟩,⟨[fr73,fr528,fr529,fr25,fr537,fr1005,fr539,fr1006,fr63,fr1007,fr1008,fr644,fr227,fr1009,fr918,fr811,fr919,fr79,fr207,fr229,fr951],[242,308,668,202,25,21,242,4,348,160,308,884,300,308,924,176,94,484,42,620,94]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr970,fr63,fr918,fr644,fr1019,fr29,fr971,fr919,fr79,fr972,fr49,fr951],[4050,5240,11520,5240,94,390,3280,80,115,11798,21305,16360,1278,4492,5240,2340,8100,80,9454,2340]⟩,⟨[fr73,fr528,fr249,fr1077,fr1078,fr32,fr1079,fr1080,fr1081,fr1082,fr1083,fr1084,fr1085,fr125,fr1086,fr1087,fr352,fr79,fr1088,fr1089,fr39],[3,3,14,1,6,26,1,7,16,14,20,6,1,7,3,12,32,6,14,14,25]⟩,⟨[fr73,fr528,fr745,fr139,fr746,fr934,fr748,fr935,fr63,fr936,fr937,fr938,fr656,fr939,fr940,fr919,fr79,fr941,fr195,fr146,fr942],[30,41,33,132,41,10,60,15,84,76,32,40,10,41,110,28,60,76,163,240,28]⟩,⟨[fr73,fr528,fr529,fr647,fr1104,fr110,fr1105,fr1106,fr1107,fr1108,fr1109,fr1110,fr63,fr1084,fr1111,fr1112,fr656,fr1113,fr79,fr1114,fr146],[1420,300,3280,1045,440,1400,300,92,200,1610,2120,645,904,1200,304,4620,2216,300,2840,3220,4892]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr970,fr63,fr561,fr644,fr29,fr971,fr918,fr919,fr79,fr972,fr49,fr951],[4050,5240,11520,5240,94,390,3280,80,115,11798,1278,16360,4492,5240,21305,2340,8100,80,9454,2340]⟩,⟨[fr73,fr528,fr137,fr536,fr928,fr929,fr930,fr969,fr561,fr973,fr644,fr139,fr29,fr971,fr974,fr919,fr79,fr972,fr49,fr951],[88,213,128,516,12,40,360,20,124,560,392,863,164,213,292,240,176,20,972,240]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr970,fr63,fr561,fr918,fr644,fr29,fr971,fr919,fr79,fr972,fr49,fr951],[4050,5240,11520,5240,94,390,3280,80,115,11798,1278,21305,16360,4492,5240,2340,8100,80,9454,2340]⟩,⟨[fr73,fr528,fr529,fr25,fr537,fr1005,fr539,fr1006,fr63,fr1007,fr1008,fr644,fr227,fr1009,fr918,fr811,fr919,fr79,fr207,fr229,fr951],[242,308,668,202,25,21,242,4,348,160,308,884,300,308,924,176,94,484,42,620,94]⟩,⟨[fr73,fr528,fr529,fr536,fr928,fr929,fr930,fr969,fr970,fr63,fr918,fr644,fr1019,fr29,fr971,fr919,fr79,fr972,fr49,fr951],[4050,5240,11520,5240,94,390,3280,80,115,11798,21305,16360,1278,4492,5240,2340,8100,80,9454,2340]⟩,⟨[fr73,fr74,fr958,fr959,fr960,fr961,fr1181,fr962,fr1182,fr63,fr1183,fr1184,fr965,fr1185,fr967,fr811,fr79,fr1186,fr1187,fr235,fr49],[95,260,70,296,17,10,140,230,60,19,26,60,296,280,86,30,190,60,280,70,553]⟩,⟨[fr73,fr528,fr249,fr1077,fr1078,fr32,fr1079,fr1080,fr1081,fr1082,fr1083,fr1084,fr1085,fr125,fr1086,fr1087,fr352,fr79,fr1088,fr1089,fr39],[3,3,14,1,6,26,1,7,16,14,20,6,1,7,3,12,32,6,14,14,25]⟩,⟨[fr501,fr58,fr1090,fr153,fr1091,fr1188,fr1189,fr1190,fr1191,fr1096,fr1192,fr1193,fr623,fr1098,fr1194,fr1100,fr133,fr1195,fr1076,fr240,fr1196],[159,636,194,1470,701,20,53,41,518,324,154,1470,1089,159,596,940,176,318,82,1446,318]⟩,⟨[fr73,fr528,fr529,fr139,fr984,fr1197,fr1198,fr1199,fr63,fr954,fr1200,fr1201,fr821,fr378,fr1202,fr1203,fr332,fr79,fr1165,fr229],[120,45,120,20,209,8,30,260,536,180,164,10,96,55,45,344,700,240,20,892]⟩,⟨[fr73,fr528,fr529,fr647,fr153,fr1204,fr1205,fr1206,fr1108,fr1207,fr1110,fr63,fr1084,fr654,fr1208,fr378,fr656,fr1209,fr79,fr1210,fr146],[360,90,720,275,200,90,32,60,450,680,155,324,360,144,1100,330,656,90,720,900,1472]⟩,⟨[fr73,fr528,fr529,fr647,fr648,fr649,fr650,fr240,fr652,fr63,fr1217,fr653,fr937,fr655,fr378,fr656,fr657,fr79,fr660,fr146,fr1132],[92,75,80,100,75,24,128,208,344,168,8,400,144,256,301,288,75,184,256,576,244]⟩,⟨[fr73,fr528,fr529,fr25,fr537,fr1005,fr539,fr1234,fr63,fr195,fr346,fr644,fr227,fr1220,fr1235,fr919,fr79,fr1236,fr207,fr229,fr951],[74,68,116,234,15,117,252,264,260,324,60,356,44,68,136,90,148,264,234,360,90]⟩,⟨[fr73,fr528,fr529,fr1237,fr16,fr1238,fr1239,fr1240,fr10,fr1241,fr9,fr1242,fr644,fr656,fr1243,fr1244,fr919,fr79,fr1245,fr146,fr942],[12,21,24,1,4,2,18,4,23,12,6,25,52,8,21,16,12,24,4,48,12]⟩,⟨[fr73,fr528,fr529,fr1237,fr16,fr1238,fr1239,fr1240,fr10,fr1241,fr9,fr1249,fr644,fr656,fr1243,fr1244,fr919,fr79,fr1245,fr146,fr942],[12,21,24,1,4,2,18,4,23,12,6,25,52,8,21,16,12,24,4,48,12]⟩,⟨[fr73,fr528,fr529,fr647,fr1104,fr110,fr1256,fr1212,fr63,fr1257,fr644,fr1258,fr656,fr667,fr919,fr79,fr1076,fr1259,fr146,fr942,fr1260],[79,94,172,33,228,432,12,72,28,66,232,36,144,94,72,158,360,432,288,72,89]⟩,⟨[fr73,fr528,fr529,fr139,fr928,fr929,fr930,fr932,fr63,fr561,fr644,fr1261,fr29,fr1262,fr542,fr919,fr79,fr1263,fr49,fr951],[260,340,740,10,6,25,210,5,422,82,1060,5,288,340,695,150,520,10,606,150]⟩]
private theorem frk31:FQ.allOk 20 frc31=true:=by decide +kernel
private noncomputable def frc32:List FQ.C:=[⟨[fr73,fr528,fr529,fr139,fr148,fr1062,fr1064,fr1270,fr1271,fr1226,fr644,fr1272,fr378,fr262,fr1225,fr1068,fr919,fr79,fr1273,fr240,fr672],[14,40,44,2,4,1,8,4,4,80,144,1,52,12,40,84,6,28,2,24,6]⟩,⟨[fr501,fr58,fr1090,fr1274,fr1275,fr1276,fr1277,fr44,fr749,fr1278,fr1279,fr623,fr262,fr1280,fr1100,fr1281,fr993,fr1069,fr240,fr1282],[16,24,4,2,5,23,14,20,22,28,32,36,24,16,40,12,14,10,20,12]⟩,⟨[fr73,fr528,fr529,fr647,fr1283,fr1204,fr1256,fr1284,fr1212,fr1285,fr1111,fr1286,fr644,fr667,fr658,fr1068,fr919,fr79,fr1076,fr146,fr942],[602,884,1688,505,15,512,60,445,985,1250,210,482,1566,884,720,998,360,1204,890,1922,360]⟩,⟨[fr73,fr528,fr529,fr139,fr928,fr929,fr930,fr63,fr1014,fr561,fr1287,fr29,fr1220,fr974,fr332,fr919,fr79,fr1288,fr49,fr951],[218,116,332,30,12,45,390,764,76,144,15,284,116,232,1008,194,436,30,1092,194]⟩,⟨[fr501,fr58,fr548,fr536,fr549,fr538,fr40,fr16,fr770,fr552,fr346,fr6,fr1345,fr378,fr553,fr554,fr555,fr264,fr1346,fr229,fr557],[6,108,21,6,2,64,14,61,37,12,40,1,18,93,6,24,42,37,1,48,25]⟩,⟨[fr73,fr528,fr137,fr18,fr1010,fr560,fr656,fr1013,fr561,fr1404,fr644,fr1405,fr29,fr1406,fr1407,fr919,fr79,fr264,fr49,fr951],[2,7,4,2,1,8,9,4,4,16,12,1,12,7,12,6,4,2,24,6]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr1408,fr1409,fr63,fr129,fr1045,fr655,fr1410,fr29,fr1411,fr79,fr1412,fr49,fr566],[310,147,64,98,457,1052,1023,158,915,820,870,588,914,1062,1176,147,620,914,1290,134]⟩,⟨[fr501,fr58,fr1090,fr139,fr1274,fr1276,fr44,fr137,fr1434,fr270,fr6,fr1278,fr1279,fr1435,fr623,fr262,fr1098,fr1281,fr264,fr240,fr1282],[19,60,6,58,5,40,39,48,20,8,20,70,16,5,38,60,19,30,10,50,30]⟩,⟨[fr501,fr58,fr548,fr312,fr1437,fr23,fr1438,fr952,fr139,fr28,fr1439,fr1024,fr11,fr29,fr1440,fr1025,fr1441,fr15,fr32,fr1442],[5,36,6,12,1,9,2,15,6,4,20,10,16,12,5,30,6,2,4,6]⟩,⟨[fr501,fr58,fr548,fr312,fr18,fr1448,fr560,fr656,fr1449,fr561,fr1450,fr1024,fr1451,fr29,fr227,fr1452,fr1025,fr1441,fr264,fr49,fr775],[5,36,6,12,2,1,8,15,4,4,20,4,1,16,12,5,24,6,2,4,6]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr560,fr1464,fr58,fr1467,fr27,fr561,fr20,fr1468,fr1469,fr972,fr492,fr703,fr63,fr49],[32,5,4,10,12,1,9,2,2,6,6,4,6,12,12,2,4,24,19,36]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr1470,fr560,fr1471,fr148,fr1472,fr686,fr561,fr146,fr1468,fr1469,fr1473,fr687,fr703,fr63,fr49],[108,18,42,36,36,3,10,27,6,12,30,18,12,30,36,36,6,32,72,60,108]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr539,fr1474,fr40,fr195,fr346,fr1475,fr378,fr772,fr773,fr972,fr774,fr137,fr229,fr775],[5,32,2,4,9,2,18,4,20,12,8,4,7,5,24,4,12,10,52,12]⟩,⟨[fr0,fr1,fr2,fr1488,fr193,fr129,fr746,fr1489,fr1490,fr748,fr1491,fr1492,fr1493,fr1494,fr717,fr1495,fr92,fr63,fr240],[84,12,18,24,24,42,36,3,14,18,18,36,9,36,32,18,72,54,108]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr539,fr1474,fr40,fr195,fr346,fr1475,fr378,fr772,fr773,fr972,fr774,fr137,fr229,fr775],[5,32,2,4,9,2,18,4,20,12,8,4,7,5,24,4,12,10,52,12]⟩,⟨[fr0,fr1,fr2,fr1504,fr193,fr129,fr1505,fr1506,fr748,fr58,fr1510,fr1511,fr1507,fr1512,fr1513,fr1509,fr1514,fr1495,fr99,fr63,fr240],[24,3,6,2,6,14,18,1,8,2,4,6,14,4,1,12,6,2,28,19,38]⟩,⟨[fr0,fr1,fr2,fr1504,fr193,fr110,fr1505,fr1516,fr1517,fr58,fr357,fr1518,fr1519,fr1112,fr1520,fr1521,fr1514,fr1495,fr99,fr63,fr146],[20,2,6,2,4,18,18,1,8,4,4,6,14,18,1,12,6,2,28,18,38]⟩,⟨[fr0,fr1,fr2,fr1504,fr193,fr110,fr1505,fr1516,fr1517,fr58,fr1522,fr1518,fr1519,fr1112,fr1520,fr1521,fr1514,fr1495,fr99,fr63,fr146],[24,3,6,2,6,14,18,1,8,2,4,6,14,18,1,12,6,2,28,19,38]⟩,⟨[fr0,fr1,fr2,fr1504,fr193,fr110,fr1505,fr1516,fr1517,fr58,fr1523,fr1518,fr1519,fr1112,fr1520,fr1521,fr1514,fr1495,fr99,fr63,fr146],[24,3,10,2,6,14,18,1,8,2,4,6,14,14,1,12,10,2,28,19,38]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr560,fr1464,fr58,fr1467,fr27,fr561,fr20,fr1468,fr1469,fr972,fr492,fr703,fr63,fr49],[32,5,4,10,12,1,9,2,2,6,6,4,6,12,12,2,4,24,19,36]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr560,fr58,fr1524,fr27,fr561,fr6,fr1465,fr771,fr1525,fr1466,fr492,fr1495,fr703,fr63,fr49],[32,5,10,10,12,1,8,2,4,6,4,2,12,2,1,12,10,2,24,19,36]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr539,fr1474,fr40,fr195,fr346,fr1475,fr378,fr772,fr773,fr972,fr774,fr137,fr229,fr775],[5,32,2,4,9,2,18,4,20,12,8,4,7,5,24,4,12,10,52,12]⟩,⟨[fr501,fr58,fr548,fr1526,fr312,fr1527,fr1528,fr1212,fr40,fr1529,fr750,fr215,fr1530,fr44,fr1531,fr1532,fr774,fr264,fr146,fr1533,fr1534],[245,1264,76,20,152,285,80,640,768,320,64,280,80,1443,245,960,416,160,1920,236,416]⟩,⟨[fr0,fr1,fr2,fr193,fr617,fr1463,fr16,fr560,fr1535,fr1467,fr27,fr20,fr1468,fr1469,fr729,fr492,fr703,fr63,fr49],[28,4,8,8,12,1,8,9,2,6,6,6,12,12,2,8,24,18,36]⟩,⟨[fr73,fr528,fr529,fr647,fr129,fr648,fr649,fr652,fr63,fr229,fr953,fr937,fr654,fr1548,fr1289,fr657,fr658,fr79,fr957,fr1495,fr146],[257,322,596,347,1838,507,36,99,252,234,1072,216,144,185,225,322,432,514,1072,450,1049]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr1556,fr6,fr644,fr29,fr1220,fr974,fr919,fr79,fr769,fr49,fr1557,fr566],[6,4,12,1,13,24,22,32,58,4,4,4,8,6,12,26,24,6,8]⟩,⟨[fr73,fr528,fr529,fr1237,fr195,fr648,fr1238,fr1239,fr63,fr357,fr644,fr1567,fr378,fr656,fr1243,fr1244,fr919,fr79,fr264,fr146,fr942],[4,6,4,2,18,4,1,8,10,4,12,1,10,2,6,10,6,8,2,24,6]⟩,⟨[fr73,fr528,fr529,fr1237,fr195,fr1238,fr1239,fr10,fr1241,fr9,fr1242,fr644,fr1567,fr656,fr1243,fr1244,fr919,fr79,fr264,fr146,fr942],[12,21,24,1,4,2,16,23,8,6,25,52,2,8,21,16,12,24,4,48,12]⟩,⟨[fr73,fr528,fr137,fr1568,fr1569,fr1212,fr10,fr63,fr1241,fr215,fr1575,fr644,fr1576,fr44,fr656,fr1572,fr919,fr79,fr264,fr146,fr942],[19,76,68,3,12,96,143,100,48,42,149,112,12,95,144,76,72,38,24,139,72]⟩,⟨[fr73,fr528,fr529,fr1237,fr195,fr648,fr1238,fr1239,fr63,fr1241,fr1577,fr644,fr1567,fr378,fr1243,fr1244,fr919,fr79,fr264,fr146,fr942],[10,19,4,6,42,16,3,24,25,12,4,28,3,45,19,36,18,20,6,76,18]⟩,⟨[fr73,fr528,fr137,fr1400,fr23,fr1223,fr63,fr1579,fr28,fr6,fr644,fr11,fr1560,fr1561,fr919,fr79,fr15,fr32,fr1557,fr1580],[4,19,20,3,27,6,25,18,12,18,46,61,19,36,18,8,6,72,18,2]⟩,⟨[fr73,fr528,fr137,fr921,fr195,fr1588,fr1589,fr664,fr63,fr644,fr1590,fr227,fr1591,fr1592,fr933,fr79,fr264,fr229,fr1593],[6,18,12,24,42,3,14,18,18,36,9,54,18,36,4,12,18,72,18]⟩,⟨[fr73,fr528,fr137,fr1568,fr1527,fr1569,fr1212,fr63,fr1241,fr215,fr644,fr1576,fr153,fr1572,fr1573,fr919,fr79,fr264,fr146,fr942,fr1594],[19,76,68,3,244,12,96,100,48,42,112,12,238,76,144,72,38,24,288,72,5]⟩,⟨[fr73,fr528,fr137,fr1568,fr1527,fr1569,fr1212,fr63,fr1241,fr644,fr1576,fr787,fr44,fr1572,fr1573,fr919,fr79,fr264,fr146,fr942,fr1594],[19,76,68,3,6,12,96,100,48,112,12,42,238,76,144,72,38,24,288,72,5]⟩,⟨[fr73,fr528,fr137,fr1400,fr1595,fr23,fr63,fr1596,fr28,fr146,fr644,fr1597,fr1598,fr11,fr1599,fr1600,fr79,fr264,fr32,fr646,fr1601],[4,19,20,3,18,24,25,12,12,6,28,60,3,61,19,36,8,6,72,18,2]⟩,⟨[fr73,fr528,fr529,fr1685,fr153,fr1204,fr1211,fr1689,fr1690,fr1212,fr1691,fr63,fr1213,fr952,fr1209,fr209,fr522,fr39,fr1132,fr1692,fr1693],[52,9,112,72,144,9,8,644,48,48,12,377,475,96,9,352,104,192,60,48,121]⟩]
private theorem frk32:FQ.allOk 20 frc32=true:=by decide +kernel
private noncomputable def frc33:List FQ.C:=[⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr229,fr664,fr16,fr49,fr665,fr20,fr262,fr532,fr669,fr522,fr671,fr240,fr1132,fr672,fr673],[226,440,532,798,31,625,508,904,798,160,1596,1250,372,440,186,452,1250,744,208,186,130]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr63,fr1012,fr129,fr6,fr29,fr1220,fr669,fr522,fr769,fr49,fr1132,fr1557,fr1221],[58,16,76,13,58,284,175,114,90,194,116,156,16,78,116,116,312,92,78,32]⟩,⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr229,fr1700,fr664,fr1701,fr20,fr378,fr262,fr667,fr669,fr522,fr671,fr240,fr1132,fr672,fr673],[78,12,132,24,15,225,384,16,360,540,942,48,180,12,74,156,450,360,132,90,132]⟩,⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr229,fr1700,fr664,fr49,fr665,fr20,fr262,fr667,fr669,fr522,fr671,fr240,fr1132,fr672,fr673],[348,708,780,1416,51,1056,804,82,1515,168,2586,1866,612,708,224,696,2112,1224,366,306,198]⟩,⟨[fr501,fr58,fr548,fr1838,fr153,fr148,fr1647,fr748,fr938,fr1839,fr43,fr656,fr1840,fr1841,fr555,fr774,fr1842,fr1843,fr137,fr146,fr1534],[10,16,1,4,6,8,1,6,4,3,18,12,10,4,2,20,28,6,11,24,20]⟩,⟨[fr501,fr58,fr548,fr1838,fr153,fr148,fr1647,fr748,fr40,fr938,fr1839,fr43,fr656,fr1851,fr1841,fr555,fr774,fr1842,fr1843,fr146,fr1534],[11,32,2,8,12,16,2,12,9,8,6,53,24,11,30,4,22,20,12,48,22]⟩,⟨[fr73,fr137,fr1115,fr139,fr1482,fr2011,fr987,fr2012,fr1935,fr1120,fr2013,fr227,fr2014,fr69,fr2015,fr79,fr2016,fr0,fr229,fr2017],[2,4,8,14,12,1,6,12,12,8,3,12,12,24,6,4,6,12,24,6]⟩,⟨[fr0,fr1732,fr1913,fr129,fr1914,fr2018,fr2019,fr2020,fr2021,fr2022,fr2023,fr227,fr2024,fr2008,fr2025,fr2026,fr16,fr229,fr2027,fr2028],[12,4,2,14,12,1,6,8,12,8,3,12,8,24,6,6,12,24,6,2]⟩,⟨[fr73,fr528,fr2050,fr1646,fr2051,fr2052,fr748,fr2053,fr720,fr751,fr656,fr2054,fr2055,fr69,fr919,fr79,fr1076,fr0,fr146,fr942,fr2056],[6,6,68,36,2,68,86,15,148,44,8,21,16,172,12,12,136,6,48,12,36]⟩,⟨[fr0,fr1704,fr1733,fr1734,fr2006,fr1735,fr2057,fr2058,fr6,fr2059,fr2060,fr2061,fr2062,fr2063,fr2008,fr2064,fr112,fr25,fr49,fr2065,fr2066],[12,36,24,1,29,38,12,64,50,12,14,16,12,12,16,6,58,2,24,6,12]⟩,⟨[fr501,fr58,fr2086,fr2087,fr153,fr1904,fr2088,fr2089,fr137,fr2091,fr2103,fr2104,fr2105,fr2092,fr195,fr656,fr2093,fr2106,fr2095,fr146,fr2107],[14,60,20,6,38,38,5,30,48,4,8,70,8,15,82,60,14,26,30,50,26]⟩,⟨[fr501,fr58,fr1768,fr129,fr1904,fr2115,fr2116,fr2117,fr2118,fr137,fr720,fr2119,fr2120,fr1682,fr2121,fr2093,fr2122,fr2106,fr1076,fr146,fr2107],[186,648,902,1006,992,54,399,881,4,1414,1090,806,208,1006,204,186,648,268,798,1316,268]⟩,⟨[fr501,fr58,fr2086,fr2087,fr153,fr1904,fr2088,fr2089,fr137,fr2105,fr2092,fr78,fr2093,fr2094,fr2149,fr2150,fr2095,fr146,fr2096,fr2107],[5,24,8,4,28,13,2,12,16,16,6,35,5,24,8,12,12,48,4,12]⟩,⟨[fr0,fr2167,fr312,fr536,fr2168,fr1424,fr2169,fr2033,fr2170,fr2171,fr29,fr2172,fr2173,fr2174,fr2175,fr81,fr148,fr49,fr2176],[12,8,14,4,1,6,4,12,8,3,4,4,8,6,6,4,6,24,6]⟩,⟨[fr73,fr528,fr529,fr1685,fr153,fr649,fr650,fr652,fr2188,fr63,fr720,fr654,fr644,fr1208,fr656,fr667,fr919,fr79,fr1076,fr146,fr942],[1766,2292,3236,4584,5122,319,2023,4794,100,4068,5160,976,8140,5122,3828,2292,514,3532,4046,8156,514]⟩,⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr664,fr49,fr1701,fr666,fr20,fr644,fr2189,fr262,fr667,fr919,fr79,fr1069,fr240,fr1132,fr672],[42,144,108,288,5,139,184,48,356,20,58,544,298,60,144,30,84,278,120,28,30]⟩,⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr664,fr943,fr49,fr665,fr666,fr20,fr262,fr532,fr79,fr669,fr671,fr240,fr1132,fr672,fr673],[502,601,1540,990,39,997,688,330,1072,1980,367,1994,468,601,1004,234,1994,936,44,234,211]⟩,⟨[fr501,fr58,fr1768,fr959,fr1778,fr2123,fr2208,fr233,fr137,fr2209,fr1781,fr2210,fr2125,fr2211,fr2205,fr78,fr1782,fr2127,fr2212,fr240,fr2213],[29,96,60,69,8,32,12,104,48,84,8,18,28,40,6,143,29,96,64,260,12]⟩,⟨[fr73,fr528,fr529,fr1685,fr648,fr649,fr650,fr652,fr63,fr653,fr937,fr654,fr655,fr378,fr656,fr657,fr332,fr79,fr660,fr146,fr1132],[4,1,4,4,1,1,1,10,20,8,6,4,2,1,12,1,26,8,2,24,10]⟩,⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr664,fr49,fr665,fr666,fr20,fr262,fr667,fr79,fr669,fr1069,fr671,fr240,fr672,fr1260,fr673],[42,97,108,166,5,125,170,48,328,67,246,60,97,84,30,4,246,120,30,28,47]⟩]
private theorem frk33:FQ.allOk 20 frc33=true:=by decide +kernel
private noncomputable def frc34:List FQ.C:=[⟨[fr73,fr528,fr529,fr647,fr648,fr649,fr650,fr645,fr651,fr652,fr63,fr653,fr654,fr655,fr656,fr657,fr658,fr79,fr659,fr660,fr146,fr661],[177,210,384,213,210,27,177,36,112,420,270,516,126,18,123,210,201,354,50,354,648,162]⟩,⟨[fr501,fr58,fr548,fr536,fr549,fr539,fr16,fr819,fr39,fr820,fr821,fr378,fr553,fr554,fr555,fr822,fr823,fr137,fr229,fr824],[3,36,6,3,1,8,16,20,18,1,4,9,3,12,12,6,2,8,24,6]⟩,⟨[fr501,fr58,fr548,fr7,fr895,fr16,fr896,fr897,fr40,fr898,fr750,fr899,fr900,fr43,fr901,fr902,fr555,fr822,fr903,fr146,fr904,fr905],[15,84,6,10,15,20,5,40,48,20,4,5,20,93,15,60,12,26,10,120,16,26]⟩,⟨[fr73,fr528,fr745,fr746,fr25,fr934,fr1070,fr748,fr1071,fr1072,fr655,fr1073,fr644,fr125,fr939,fr940,fr1074,fr1075,fr79,fr1076,fr146,fr661],[6,7,2,9,24,2,16,34,24,44,44,2,4,17,7,24,64,12,12,32,50,12]⟩,⟨[fr73,fr528,fr529,fr647,fr1104,fr110,fr1105,fr1126,fr1127,fr63,fr146,fr1128,fr1084,fr1112,fr1129,fr952,fr1113,fr79,fr1130,fr1131,fr39,fr1132],[30,30,72,40,32,258,30,4,3,12,42,122,24,192,33,48,30,60,122,66,96,26]⟩,⟨[fr73,fr528,fr137,fr7,fr25,fr1143,fr539,fr952,fr1007,fr1144,fr1145,fr644,fr1146,fr821,fr262,fr1147,fr1075,fr79,fr1148,fr229,fr1149],[2,7,4,2,4,1,8,21,4,12,16,12,1,4,12,7,6,4,2,12,6]⟩,⟨[fr73,fr528,fr137,fr7,fr25,fr1143,fr539,fr952,fr1007,fr1144,fr1161,fr644,fr1146,fr821,fr262,fr1147,fr1075,fr79,fr1148,fr229,fr1149],[2,7,4,2,4,1,8,21,4,12,16,12,1,4,12,7,6,4,2,12,6]⟩,⟨[fr73,fr528,fr529,fr139,fr928,fr929,fr930,fr656,fr63,fr1014,fr1162,fr1163,fr1019,fr29,fr1164,fr332,fr1075,fr79,fr1165,fr49,fr1166],[320,145,200,60,24,90,780,435,1528,500,580,30,288,1032,145,1900,40,640,60,1604,40]⟩,⟨[fr73,fr528,fr745,fr746,fr25,fr934,fr1070,fr748,fr1071,fr1072,fr655,fr1073,fr644,fr125,fr939,fr940,fr1074,fr1075,fr79,fr1076,fr146,fr661],[6,7,2,9,24,2,16,34,24,44,44,2,4,17,7,24,64,12,12,32,50,12]⟩,⟨[fr73,fr528,fr529,fr647,fr153,fr1204,fr1211,fr1212,fr63,fr240,fr1128,fr1084,fr1213,fr1208,fr1214,fr952,fr1209,fr79,fr1130,fr1215,fr39,fr1132],[30,30,72,40,210,30,4,11,28,26,122,24,16,160,25,48,30,60,122,50,96,26]⟩,⟨[fr73,fr528,fr529,fr1237,fr720,fr1264,fr1081,fr10,fr1265,fr9,fr1242,fr644,fr1266,fr952,fr1243,fr1267,fr1075,fr79,fr1268,fr39,fr1269],[12,21,24,1,4,2,16,23,8,6,25,52,2,8,21,16,12,24,4,48,12]⟩,⟨[fr73,fr528,fr529,fr647,fr153,fr649,fr240,fr229,fr953,fr654,fr644,fr1289,fr656,fr667,fr1075,fr79,fr957,fr1089,fr1290,fr146,fr661,fr1260],[81,114,216,61,406,9,68,108,300,2,48,81,108,114,54,162,300,244,406,216,54,45]⟩,⟨[fr73,fr528,fr529,fr559,fr1218,fr16,fr560,fr952,fr148,fr1413,fr1045,fr20,fr1414,fr29,fr1415,fr1075,fr79,fr613,fr49,fr1416,fr566],[8,5,8,2,26,48,44,15,4,68,4,120,20,24,5,8,16,52,28,8,16]⟩,⟨[fr501,fr58,fr548,fr312,fr1437,fr23,fr1438,fr952,fr1443,fr28,fr20,fr1444,fr1024,fr11,fr29,fr1445,fr1025,fr1446,fr15,fr32,fr1447],[5,36,6,12,1,9,2,15,6,4,6,20,10,16,12,5,24,6,2,4,6]⟩,⟨[fr73,fr528,fr529,fr139,fr928,fr929,fr930,fr656,fr63,fr1014,fr561,fr1162,fr1163,fr29,fr1164,fr332,fr1075,fr79,fr1165,fr49,fr1166],[320,145,200,60,24,90,780,435,1528,500,288,580,30,1032,145,1900,40,640,60,1604,40]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr539,fr1474,fr40,fr1476,fr346,fr20,fr1477,fr378,fr553,fr554,fr972,fr822,fr137,fr229,fr824],[5,44,5,10,9,2,18,4,14,12,8,12,4,7,5,24,4,12,13,52,12]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr550,fr539,fr1478,fr40,fr551,fr346,fr39,fr378,fr1479,fr1480,fr1025,fr1481,fr556,fr229,fr557,fr558],[3,20,2,4,3,1,2,9,2,8,6,4,6,21,3,12,4,2,8,24,4,6]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr539,fr1474,fr40,fr1476,fr346,fr20,fr1477,fr378,fr553,fr554,fr972,fr822,fr137,fr229,fr824],[5,44,5,10,9,2,18,4,14,12,8,12,4,7,5,24,4,12,13,52,12]⟩,⟨[fr501,fr58,fr548,fr1496,fr312,fr746,fr1497,fr652,fr1498,fr40,fr1499,fr215,fr1500,fr125,fr1501,fr1502,fr927,fr822,fr264,fr240,fr595,fr1503],[3,16,1,2,2,3,1,8,1,9,4,3,1,18,3,12,1,6,2,24,3,6]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr539,fr1474,fr40,fr1476,fr346,fr20,fr1477,fr378,fr553,fr554,fr972,fr822,fr137,fr229,fr824],[5,44,5,10,9,2,18,4,14,12,8,12,4,7,5,24,4,12,13,52,12]⟩,⟨[fr501,fr58,fr548,fr249,fr312,fr895,fr1536,fr49,fr1064,fr32,fr1537,fr1538,fr1539,fr1540,fr1541,fr901,fr1542,fr950,fr1543,fr1544,fr137,fr240],[48,616,88,308,176,120,22,176,117,192,206,162,132,72,81,48,264,206,308,162,204,600]⟩,⟨[fr501,fr58,fr548,fr312,fr536,fr549,fr550,fr539,fr40,fr551,fr552,fr346,fr39,fr1547,fr378,fr1479,fr1480,fr556,fr1495,fr229,fr557,fr558],[45,252,18,36,45,15,10,120,144,60,12,60,30,15,279,45,180,88,30,360,48,78]⟩,⟨[fr73,fr528,fr1568,fr195,fr1527,fr1569,fr1212,fr63,fr240,fr1570,fr20,fr644,fr1571,fr44,fr656,fr1572,fr1573,fr1075,fr79,fr1495,fr146,fr661],[6,13,4,36,8,2,16,15,4,12,12,28,2,35,2,13,22,12,12,4,48,12]⟩,⟨[fr73,fr528,fr137,fr7,fr1010,fr16,fr560,fr63,fr1602,fr644,fr1603,fr29,fr1604,fr1605,fr1075,fr79,fr729,fr1606,fr49,fr1166],[2,6,4,6,1,8,6,6,8,4,3,18,6,12,6,4,8,6,24,6]⟩,⟨[fr73,fr528,fr529,fr1685,fr648,fr649,fr650,fr240,fr651,fr652,fr63,fr1217,fr720,fr655,fr656,fr657,fr659,fr522,fr660,fr146,fr1132,fr661],[366,48,420,192,48,87,462,1812,128,1245,870,558,1446,540,1044,48,394,732,924,2088,852,522]⟩,⟨[fr73,fr528,fr529,fr1685,fr648,fr649,fr650,fr240,fr651,fr652,fr1072,fr655,fr378,fr656,fr657,fr659,fr522,fr660,fr146,fr1132,fr661,fr1688],[20,3,32,12,3,4,64,104,8,100,152,256,13,48,3,16,40,128,96,36,24,36]⟩,⟨[fr501,fr58,fr548,fr1645,fr1646,fr1647,fr1698,fr1699,fr748,fr40,fr1499,fr750,fr938,fr655,fr43,fr656,fr1648,fr555,fr660,fr146,fr904,fr905],[49,168,12,196,49,10,88,52,178,96,236,8,40,20,167,120,49,24,176,240,152,52]⟩,⟨[fr501,fr58,fr548,fr1838,fr153,fr1844,fr148,fr1845,fr1517,fr40,fr1846,fr1847,fr1848,fr43,fr952,fr1849,fr1841,fr555,fr822,fr1290,fr39,fr1850],[14,84,6,20,30,14,40,5,30,48,4,20,15,94,60,14,76,12,26,30,120,26]⟩,⟨[fr73,fr528,fr137,fr2050,fr2070,fr110,fr2071,fr2072,fr2073,fr2074,fr644,fr1112,fr2075,fr43,fr952,fr2076,fr1075,fr79,fr2077,fr39,fr2078,fr1269],[2,3,4,12,32,62,3,1,6,12,12,56,3,9,12,3,6,4,6,24,12,6]⟩,⟨[fr73,fr528,fr529,fr2079,fr153,fr1204,fr148,fr1211,fr1212,fr2080,fr63,fr1213,fr644,fr2081,fr952,fr1209,fr195,fr1075,fr79,fr1290,fr39,fr1269],[1798,2316,5188,528,842,2316,1056,167,1062,20,5400,608,7820,421,2004,2316,9792,722,3596,842,4108,722]⟩,⟨[fr73,fr528,fr1636,fr153,fr1844,fr148,fr2097,fr1517,fr1847,fr2098,fr644,fr2099,fr110,fr952,fr2100,fr2101,fr94,fr1075,fr79,fr1290,fr39,fr1269],[12,25,16,24,36,32,4,24,16,72,52,12,83,4,25,44,12,24,24,24,96,24]⟩,⟨[fr73,fr528,fr529,fr2079,fr153,fr1204,fr148,fr1211,fr1212,fr63,fr1213,fr195,fr644,fr2081,fr952,fr1209,fr2102,fr1075,fr79,fr1290,fr39,fr1269],[32,44,92,12,18,44,24,3,18,100,12,178,140,9,26,44,10,18,64,18,72,18]⟩,⟨[fr73,fr528,fr529,fr2079,fr153,fr148,fr649,fr652,fr1409,fr945,fr644,fr1289,fr2113,fr656,fr947,fr658,fr94,fr1075,fr79,fr1290,fr146,fr661],[30,46,36,28,42,56,7,42,98,144,100,21,28,16,46,68,48,42,60,42,168,42]⟩,⟨[fr73,fr528,fr529,fr2079,fr153,fr1204,fr148,fr1211,fr1212,fr63,fr195,fr644,fr2081,fr2114,fr952,fr1209,fr2102,fr1075,fr79,fr1290,fr39,fr1269],[32,44,92,12,18,44,24,3,18,100,178,140,9,12,26,44,10,18,64,18,72,18]⟩,⟨[fr73,fr528,fr529,fr139,fr984,fr16,fr2151,fr897,fr63,fr2152,fr937,fr2153,fr900,fr656,fr2154,fr2155,fr332,fr79,fr659,fr2156,fr146,fr661],[106,68,100,54,68,108,27,216,536,108,160,27,108,52,68,272,692,212,2,54,648,2]⟩,⟨[fr73,fr528,fr529,fr2079,fr153,fr148,fr649,fr652,fr1409,fr2157,fr644,fr1289,fr2113,fr656,fr947,fr658,fr94,fr1075,fr79,fr1290,fr146,fr661],[30,46,36,28,42,56,7,42,98,144,100,21,28,16,46,68,48,42,60,42,168,42]⟩]
private theorem frk34:FQ.allOk 21 frc34=true:=by decide +kernel
private noncomputable def frc35:List FQ.C:=[⟨[fr73,fr1856,fr129,fr1920,fr18,fr2158,fr1923,fr2159,fr2160,fr2161,fr2162,fr262,fr2163,fr139,fr69,fr2164,fr79,fr2165,fr81,fr0,fr240,fr2166],[3,4,6,10,8,1,6,10,4,12,3,12,10,24,12,6,6,6,8,11,24,6]⟩,⟨[fr73,fr528,fr529,fr1685,fr648,fr649,fr650,fr652,fr653,fr654,fr655,fr322,fr656,fr657,fr195,fr1068,fr79,fr659,fr660,fr146,fr661,fr1688],[42,112,132,206,112,3,197,224,412,86,394,46,36,112,242,208,84,18,394,72,18,74]⟩,⟨[fr73,fr528,fr529,fr1685,fr662,fr663,fr1700,fr664,fr2199,fr665,fr666,fr20,fr2200,fr378,fr262,fr2201,fr668,fr79,fr671,fr240,fr672,fr673],[7,28,4,62,2,38,12,56,1,88,17,40,29,20,3,28,21,14,76,48,12,9]⟩,⟨[fr73,fr528,fr529,fr1685,fr648,fr649,fr650,fr652,fr653,fr654,fr655,fr195,fr322,fr656,fr657,fr1068,fr79,fr659,fr660,fr146,fr661,fr1688],[42,112,132,206,112,3,197,224,412,86,394,242,46,36,112,208,84,18,394,72,18,74]⟩]
private theorem frk35:FQ.allOk 21 frc35=true:=by decide +kernel
private noncomputable def frc36:List FQ.C:=[⟨[fr501,fr58,fr548,fr312,fr7,fr1448,fr16,fr560,fr656,fr1453,fr552,fr1454,fr1455,fr29,fr227,fr1456,fr1025,fr1457,fr950,fr1458,fr49,fr1459],[9,56,8,16,12,2,16,12,27,16,4,36,6,24,24,9,36,8,16,12,12,8]⟩,⟨[fr501,fr58,fr548,fr312,fr7,fr895,fr1536,fr1549,fr1064,fr40,fr32,fr1550,fr1539,fr1271,fr1541,fr43,fr1551,fr1552,fr1553,fr1544,fr240,fr904,fr891],[51,324,30,60,150,51,17,50,78,144,48,116,52,68,75,345,51,204,116,150,408,64,50]⟩]
private theorem frk36:FQ.allOk 22 frc36=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67EbFlat {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a7:0≤ -i+e)
 (d7:0≤ 1-e)
 (J:0≤ H)
 (E:0≤ 1-i-H)
 (d8:0≤ a)
 (d3:0≤ m)
 (V:0≤ 2*o+4*g-m)
 (w:0≤ k+2*i-m)
 (e0:0≤ -2*d+o)
 (j:0≤ 1+2*d-o)
 (y:0≤ -a-2*d+3*o+i)
 (a9:0≤ g)
 (d9:0≤ s)
 (p:0≤ yy)
 (a5:0≤ -g∨0≤ -yy)
 (d0:0≤ -l+2*s-o)
 (r:0≤ k+3*i+T)
 (d4:0≤ 1+4*R-e+π₀)
 (C:0≤ 1+4*T+π₀)
 (d5:0≤ -2*l+4*i+3*m)
 (G:0≤ 2*a+2*i+4*R+m)
 (W:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (f:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (rowX63:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (L:0≤ -k+2*a+4*R-4*H+2*xr)
 (B:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (e1:0≤ a-o+2*R-T-2*g+uu)
 (d2:0≤ -a+o-2*R+T+2*g-uu)
 (a2:0≤ -xr∨0≤ -yr)
 (h:0≤ 2-R-T+2*v)
 (b1:0≤ 15*k-20*s+3*a+6*d+2*o-z+50*i-2*b)
 (u:0≤ 3*k-4*s+2*a+2*d-4*z+12*i)
 (d1:0≤ 27*k-l-6*s+9*a+6*d-3*o-5*z+86*i+28*v)
 (Q:0≤ 2-rA)
 (t:0≤ -R-T+2*v+rA)
 (c4:0≤ -1-d∨0≤ d)
 (c5:0≤ -8-3*yy-R+T+3*g+rA∨0≤ 4+3*yy+R-T-3*g-rA)
 (old62:0≤ 2*k-s+a+d-z+7*i+yy+2*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusadv14:0≤ a+e-i-m∨0≤ -m∨0≤ (m-a-e+i-(0))-2∨0≤ 0-(m-a-e+i-(0)))
 (plusaug104:0≤ -(R-T)+(0)∨0≤ (R-T)-(2))
 (plusaug107:0≤ -(g-yy)+(0)∨0≤ (g-yy)-(2))
 (plusaug14:0≤ 1+o)
 (plusaug18:0≤ -2*a-4*R-2*yr-l+o+2*g)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug26:0≤ 1-i)
 (plusaug29:0≤ 1-b)
 (plusaug33:0≤ -π₀+3*i+a∨0≤ -π₀+4*m+4*i-e∨0≤ -π₀+2*m+a+2*i+i)
 (plusaug35:0≤ -m∨0≤ k+2*i-m-b)
 (plusaug55:0≤ -(R)+(-1)∨0≤ (R)-(0))
 (plusaug56:0≤ -(R)+(0)∨0≤ (R)-(1))
 (plusaug57:0≤ -(R)+(1)∨0≤ (R)-(2))
 (plusaug75:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusboost62:0≤ b-2∨0≤ -b∨0≤ a-1∨0≤ k+2*i-m-1)
 (pluscut0:0≤ (-4)-(R-T-rA)∨0≤ (R-T-rA)-(0))
 (pluscut1:0≤ (-4)-(xr)∨0≤ (xr)-(0))
 (pluscut10:0≤ (0)-(2*g-1*uu)∨0≤ (2*g-1*uu)-(2))
 (pluscut12:0≤ (0)-(v)∨0≤ (v)-(1))
 (pluscut15:0≤ (0)-(R-T-rA)∨0≤ (R-T-rA)-(4))
 (pluscut16:0≤ (-1)-(v)∨0≤ (v)-(0))
 (pluscut19:0≤ (-8)-(xr)∨0≤ (xr)-(-4))
 (pluscut20:0≤ (0)-(yr)∨0≤ (yr)-(4))
 (pluscut25:0≤ (-4)-(yy-1*g+yr)∨0≤ (yy-1*g+yr)-(0))
 (plusintI:0≤ -i∨0≤ i-1)
 (plusparA:0≤ -a∨0≤ a-2∨0≤ z-1)
 (plusparK:0≤ -k-2∨0≤ k)
 (plusyz:0≤ z):
 0≤14*k-9*l+12*s+10*a+8*d-11*o+24*z+24*i-12*b+12*H+12*v:=by
 by_contra! bad62
 rcases pluscut0 with pluscut0|pluscut0
 ·rcases pluscut20 with pluscut20|pluscut20
  ·rcases plusparK with plusparK|plusparK
   ·rcases pluscut1 with pluscut1|pluscut1
    ·rcases pluscut10 with pluscut10|pluscut10
     ·rcases plusaug57 with plusaug57|plusaug57
      ·rcases f with f|f|f
       ·exact FQ.f18 frk25 0 ⟨J,L,Q,bad62,d0,d2,d3,f,h,j,plusaug26,plusaug29,plusaug57,pluscut0,pluscut1,pluscut10,plusyz,w,trivial⟩
       ·exact FQ.f19 frk28 0 ⟨J,L,Q,bad62,d0,d2,d3,d9,f,h,j,p,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,w,trivial⟩
       ·exact FQ.f18 frk25 1 ⟨J,L,Q,a9,bad62,d0,d2,d3,d9,f,h,j,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,w,trivial⟩
      ·exact FQ.f17 frk22 0 ⟨J,Q,b1,bad62,d0,d2,d3,d8,h,j,plusaug26,plusaug29,plusaug57,pluscut0,pluscut10,plusyz,w,trivial⟩
     ·exact FQ.f17 frk22 1 ⟨J,Q,b1,bad62,d0,d3,e1,h,j,plusaug14,plusaug26,plusaug29,pluscut0,pluscut10,plusyz,w,y,trivial⟩
    ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
     ·exact FQ.f4 frk5 0 ⟨a7,d3,plusaug2,plusparK,w,trivial⟩
     ·rcases c4 with c4|c4
      ·exact FQ.f4 frk5 1 ⟨c4,d8,plusaug2,plusaug26,y,trivial⟩
      ·rcases plusaug55 with plusaug55|plusaug55
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·exact FQ.f5 frk6 0 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
        ·exact FQ.f12 frk14 0 ⟨B,E,a9,c2,d5,plusaug2,plusaug26,pluscut1,pluscut20,plusparA,plusparK,w,y,trivial⟩
        ·exact FQ.f15 frk17 0 ⟨G,J,Q,b1,bad62,c4,d0,d1,h,plusaug2,plusaug26,plusaug29,plusaug55,pluscut0,plusparA,w,trivial⟩
       ·exact FQ.f7 frk8 0 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
     ·exact FQ.f11 frk13 0 ⟨B,E,c2,d5,plusaug14,plusaug2,plusaug26,pluscut1,pluscut20,plusparK,w,trivial⟩
   ·rcases rowX63 with rowX63|rowX63
    ·rcases plusintI with plusintI|plusintI
     ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
      ·exact FQ.f1 frk0 0 ⟨plusaug29,plusboost62,trivial⟩
      ·exact FQ.f17 frk22 2 ⟨G,J,Q,V,rowX63,b1,bad62,c2,d0,d9,h,j,plusboost62,pluscut0,pluscut20,plusintI,plusyz,u,trivial⟩
      ·rcases plusparA with plusparA|plusparA|plusparA
       ·exact FQ.f1 frk0 1 ⟨plusboost62,plusparA,trivial⟩
       ·rcases c4 with c4|c4
        ·exact FQ.f4 frk5 2 ⟨c4,j,plusintI,plusparA,y,trivial⟩
        ·rcases plusaug55 with plusaug55|plusaug55
         ·exact FQ.f16 frk19 0 ⟨J,Q,a9,b1,bad62,c2,c4,d0,d1,h,plusaug29,plusaug55,pluscut0,pluscut20,plusintI,plusparA,plusyz,trivial⟩
         ·exact FQ.f15 frk17 1 ⟨J,Q,b1,bad62,c4,d0,d3,h,j,plusaug29,plusaug55,pluscut0,plusparA,plusparK,plusyz,w,trivial⟩
       ·exact FQ.f11 frk13 1 ⟨J,bad62,d0,d1,d9,j,plusaug29,plusboost62,plusintI,plusparA,u,y,trivial⟩
      ·exact FQ.f17 frk22 3 ⟨J,Q,rowX63,bad62,c2,d0,d3,d5,d8,d9,h,j,plusaug29,plusboost62,pluscut0,pluscut20,plusintI,plusyz,trivial⟩
     ·rcases pluscut25 with pluscut25|pluscut25
      ·exact FQ.f17 frk22 4 ⟨J,Q,b1,bad62,c2,d0,d8,h,j,p,plusaug14,plusaug26,plusaug29,pluscut0,pluscut25,plusparK,plusyz,trivial⟩
      ·rcases f with f|f|f
       ·exact FQ.f17 frk22 5 ⟨J,Q,V,bad62,c2,d0,d3,d8,f,h,j,plusaug14,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,trivial⟩
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·exact FQ.f2 frk3 0 ⟨a7,plusaug2,plusintI,trivial⟩
        ·exact FQ.f18 frk25 2 ⟨G,J,Q,V,a9,bad62,c2,d0,f,h,p,plusaug2,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y,trivial⟩
        ·exact FQ.f17 frk22 6 ⟨J,Q,bad62,c2,d0,d9,f,h,j,plusaug2,plusaug29,pluscut0,pluscut20,pluscut25,plusintI,plusparK,plusyz,y,trivial⟩
       ·exact FQ.f17 frk22 7 ⟨J,Q,V,a9,bad62,c2,d0,d3,f,h,j,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y,trivial⟩
    ·rcases c4 with c4|c4
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·exact FQ.f5 frk6 1 ⟨a7,c4,d8,j,plusaug2,y,trivial⟩
      ·exact FQ.f4 frk5 3 ⟨c4,d8,plusaug2,plusaug26,y,trivial⟩
      ·rcases f with f|f|f
       ·exact FQ.f16 frk19 1 ⟨J,Q,bad62,c2,c4,d0,d8,f,h,j,plusaug2,plusaug29,pluscut0,pluscut20,plusparK,plusyz,y,trivial⟩
       ·exact FQ.f17 frk22 8 ⟨J,Q,bad62,c2,c4,d0,d8,f,h,j,p,plusaug2,plusaug29,pluscut0,pluscut20,plusparK,plusyz,y,trivial⟩
       ·exact FQ.f16 frk19 2 ⟨J,Q,bad62,c2,c4,d0,d9,f,h,j,plusaug2,plusaug29,pluscut0,pluscut20,plusparK,plusyz,y,trivial⟩
     ·rcases plusintI with plusintI|plusintI
      ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
       ·exact FQ.f1 frk0 2 ⟨plusaug29,plusboost62,trivial⟩
       ·exact FQ.f16 frk19 3 ⟨J,Q,a9,b1,bad62,c2,c4,d0,d1,d8,h,plusboost62,pluscut0,pluscut20,plusintI,plusparK,plusyz,trivial⟩
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·exact FQ.f1 frk0 3 ⟨plusboost62,plusparA,trivial⟩
        ·rcases plusaug55 with plusaug55|plusaug55
         ·exact FQ.f18 frk25 3 ⟨J,Q,rowX63,a7,b1,bad62,c2,c4,d0,d1,d5,h,plusaug29,plusaug55,pluscut0,pluscut20,plusintI,plusparA,plusyz,trivial⟩
         ·exact FQ.f15 frk17 2 ⟨J,Q,b1,bad62,c4,d0,d3,h,j,plusaug29,plusaug55,pluscut0,plusparA,plusparK,plusyz,w,trivial⟩
        ·exact FQ.f11 frk13 2 ⟨J,bad62,c4,d0,d1,j,plusaug29,plusboost62,plusintI,plusparA,plusparK,u,trivial⟩
       ·exact FQ.f17 frk22 9 ⟨J,Q,a9,bad62,c2,c4,d0,d3,d5,d8,h,j,plusaug29,plusboost62,pluscut0,pluscut20,plusintI,plusyz,trivial⟩
      ·rcases f with f|f|f
       ·exact FQ.f17 frk22 10 ⟨J,Q,V,bad62,c2,c4,d0,d3,d8,e0,f,h,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,trivial⟩
       ·exact FQ.f19 frk28 1 ⟨G,J,Q,rowX63,a7,bad62,c2,c4,d0,d5,f,h,p,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y,trivial⟩
       ·exact FQ.f18 frk25 4 ⟨J,Q,rowX63,a7,bad62,c2,c4,d0,d3,d9,f,h,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,y,trivial⟩
  ·rcases pluscut1 with pluscut1|pluscut1
   ·rcases plusparA with plusparA|plusparA|plusparA
    ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
     ·exact FQ.f1 frk0 4 ⟨plusaug29,plusboost62,trivial⟩
     ·exact FQ.f16 frk19 4 ⟨J,L,Q,b1,bad62,d0,d3,d5,d8,h,j,plusaug26,plusboost62,pluscut0,pluscut1,plusyz,w,trivial⟩
     ·exact FQ.f1 frk0 5 ⟨plusboost62,plusparA,trivial⟩
     ·exact FQ.f16 frk19 5 ⟨J,L,Q,b1,bad62,d0,d3,d5,d8,h,j,plusaug26,plusaug29,plusboost62,pluscut0,pluscut1,plusyz,trivial⟩
    ·exact FQ.f16 frk19 6 ⟨J,L,Q,b1,bad62,d0,d3,d5,h,j,plusaug26,plusaug29,pluscut0,pluscut1,plusparA,plusyz,w,trivial⟩
    ·exact FQ.f16 frk19 7 ⟨J,L,Q,bad62,d0,d3,d8,h,j,plusaug14,plusaug26,plusaug29,pluscut0,pluscut1,plusparA,u,w,trivial⟩
   ·rcases rowX63 with rowX63|rowX63
    ·rcases plusaug107 with plusaug107|plusaug107
     ·rcases a5 with a5|a5
      ·exact FQ.f18 frk25 5 ⟨B,G,Q,rowX63,a5,bad62,d0,d3,h,plusaug18,plusaug26,plusaug29,pluscut0,pluscut1,pluscut20,plusyz,w,trivial⟩
      ·exact FQ.f19 frk28 2 ⟨B,G,Q,rowX63,a5,bad62,d0,d3,h,plusaug107,plusaug18,plusaug26,plusaug29,pluscut0,pluscut1,pluscut20,plusyz,w,trivial⟩
     ·rcases plusparK with plusparK|plusparK
      ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·exact FQ.f5 frk6 2 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
         ·exact FQ.f9 frk11 0 ⟨B,E,a7,d3,d4,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
         ·rcases c4 with c4|c4
          ·exact FQ.f7 frk8 1 ⟨G,c4,j,plusaug26,plusaug55,plusparK,w,y,trivial⟩
          ·rcases pluscut16 with pluscut16|pluscut16
           ·exact FQ.f13 frk15 0 ⟨G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f14 frk16 0 ⟨B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w,trivial⟩
        ·exact FQ.f7 frk8 2 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
       ·rcases plusaug55 with plusaug55|plusaug55
        ·exact FQ.f6 frk7 0 ⟨a7,d4,plusaug26,plusaug33,plusaug55,plusparK,w,trivial⟩
        ·exact FQ.f7 frk8 3 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·exact FQ.f5 frk6 3 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
         ·exact FQ.f9 frk11 1 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
         ·rcases c4 with c4|c4
          ·exact FQ.f7 frk8 4 ⟨G,c4,j,plusaug26,plusaug55,plusparK,w,y,trivial⟩
          ·rcases pluscut16 with pluscut16|pluscut16
           ·exact FQ.f13 frk15 1 ⟨G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f14 frk16 1 ⟨B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w,trivial⟩
        ·exact FQ.f7 frk8 5 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
      ·rcases plusintI with plusintI|plusintI
       ·rcases pluscut12 with pluscut12|pluscut12
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·rcases a2 with a2|a2
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·exact FQ.f1 frk0 6 ⟨plusaug29,plusboost62,trivial⟩
           ·exact FQ.f15 frk17 3 ⟨J,L,Q,a2,bad62,d0,d1,d9,h,plusboost62,pluscut0,pluscut12,plusintI,plusparA,plusyz,u,trivial⟩
           ·exact FQ.f1 frk0 7 ⟨plusboost62,plusparA,trivial⟩
           ·exact FQ.f10 frk12 0 ⟨J,L,Q,a2,d3,h,plusboost62,pluscut0,pluscut12,plusintI,plusparA,trivial⟩
          ·exact FQ.f1 frk0 8 ⟨a2,pluscut20,trivial⟩
         ·rcases c4 with c4|c4
          ·exact FQ.f4 frk5 4 ⟨c4,j,plusintI,plusparA,y,trivial⟩
          ·rcases pluscut16 with pluscut16|pluscut16
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f12 frk14 1 ⟨J,bad62,c4,d0,d1,d5,j,plusaug29,plusaug35,pluscut16,plusintI,plusparA,plusyz,trivial⟩
            ·exact FQ.f15 frk17 4 ⟨G,J,Q,b1,bad62,d0,d3,d5,h,j,plusaug29,plusaug35,pluscut0,plusintI,plusparA,plusyz,trivial⟩
           ·exact FQ.f14 frk16 2 ⟨B,G,J,b1,bad62,c4,d0,j,plusaug29,pluscut1,pluscut16,plusparA,plusparK,plusyz,w,trivial⟩
         ·exact FQ.f15 frk17 5 ⟨G,J,Q,bad62,d0,d1,d8,d9,h,j,plusaug29,pluscut0,plusintI,plusparA,u,w,trivial⟩
        ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
         ·exact FQ.f1 frk0 9 ⟨plusaug29,plusboost62,trivial⟩
         ·exact FQ.f14 frk16 3 ⟨B,G,J,b1,bad62,d0,d8,d9,j,plusboost62,pluscut1,pluscut12,plusparK,plusyz,w,trivial⟩
         ·exact FQ.f14 frk16 4 ⟨B,G,J,b1,bad62,d0,d9,j,plusaug29,plusboost62,pluscut1,pluscut12,plusparK,plusyz,w,trivial⟩
         ·exact FQ.f12 frk14 2 ⟨J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz,trivial⟩
       ·rcases a2 with a2|a2
        ·rcases f with f|f|f
         ·exact FQ.f15 frk17 6 ⟨J,L,Q,a2,bad62,d0,d8,f,h,j,plusaug29,pluscut0,plusintI,plusparK,plusyz,y,trivial⟩
         ·exact FQ.f16 frk19 8 ⟨J,L,Q,a2,bad62,d0,d8,f,h,j,p,plusaug29,pluscut0,plusintI,plusparK,plusyz,y,trivial⟩
         ·exact FQ.f17 frk22 11 ⟨J,L,Q,a2,bad62,d0,d9,f,h,j,p,plusaug107,plusaug29,pluscut0,plusintI,plusparK,plusyz,y,trivial⟩
        ·exact FQ.f1 frk0 10 ⟨a2,pluscut20,trivial⟩
    ·rcases plusaug75 with plusaug75|plusaug75
     ·rcases plusparK with plusparK|plusparK
      ·rcases plusaug55 with plusaug55|plusaug55
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·exact FQ.f5 frk6 4 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
         ·exact FQ.f9 frk11 2 ⟨B,E,a7,d3,d4,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
         ·rcases c4 with c4|c4
          ·exact FQ.f7 frk8 6 ⟨G,c4,j,plusaug26,plusaug55,plusparK,w,y,trivial⟩
          ·rcases pluscut16 with pluscut16|pluscut16
           ·exact FQ.f13 frk15 2 ⟨G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f14 frk16 5 ⟨B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w,trivial⟩
        ·exact FQ.f6 frk7 1 ⟨a7,d4,plusaug26,plusaug33,plusaug55,plusparK,w,trivial⟩
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·exact FQ.f5 frk6 5 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
         ·exact FQ.f9 frk11 3 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
         ·rcases c4 with c4|c4
          ·exact FQ.f7 frk8 7 ⟨G,c4,j,plusaug26,plusaug55,plusparK,w,y,trivial⟩
          ·rcases pluscut16 with pluscut16|pluscut16
           ·exact FQ.f13 frk15 3 ⟨G,J,bad62,c4,d0,d1,j,plusaug26,plusaug29,plusaug55,pluscut16,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f14 frk16 6 ⟨B,G,bad62,c4,d0,j,plusaug26,plusaug29,plusaug55,pluscut1,pluscut16,plusparA,u,w,trivial⟩
       ·exact FQ.f7 frk8 8 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
      ·rcases a2 with a2|a2
       ·rcases c5 with c5|c5
        ·rcases plusaug107 with plusaug107|plusaug107
         ·exact FQ.f18 frk25 6 ⟨G,J,L,Q,a2,b1,bad62,c5,d0,d8,d9,h,j,plusaug107,plusaug29,plusparK,plusyz,w,trivial⟩
         ·rcases pluscut25 with pluscut25|pluscut25
          ·exact FQ.f18 frk25 7 ⟨B,J,Q,b1,bad62,c2,d0,d8,h,j,p,plusaug14,plusaug26,plusaug29,pluscut0,pluscut1,pluscut25,plusyz,trivial⟩
          ·rcases plusintI with plusintI|plusintI
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·exact FQ.f1 frk0 11 ⟨plusaug29,plusboost62,trivial⟩
              ·rcases pluscut12 with pluscut12|pluscut12
               ·exact FQ.f13 frk15 4 ⟨J,L,a2,bad62,d0,d1,d9,plusaug56,plusboost62,pluscut12,plusintI,plusparA,plusyz,u,trivial⟩
               ·exact FQ.f14 frk16 7 ⟨B,G,J,b1,bad62,d0,d8,d9,j,plusboost62,pluscut1,pluscut12,plusparK,plusyz,w,trivial⟩
              ·exact FQ.f1 frk0 12 ⟨plusboost62,plusparA,trivial⟩
              ·exact FQ.f7 frk8 9 ⟨J,L,a2,d3,plusaug56,plusboost62,plusintI,plusparA,trivial⟩
             ·exact FQ.f16 frk19 9 ⟨B,Q,b1,bad62,d0,d3,d8,d9,h,j,plusaug29,plusaug56,pluscut0,pluscut1,plusparK,plusyz,w,trivial⟩
            ·rcases pluscut16 with pluscut16|pluscut16
             ·exact FQ.f15 frk17 7 ⟨J,L,Q,a2,b1,bad62,d0,d1,h,j,plusaug29,pluscut0,pluscut16,plusintI,plusyz,y,trivial⟩
             ·exact FQ.f14 frk16 8 ⟨B,G,J,b1,bad62,d0,j,plusaug29,pluscut1,pluscut16,plusparA,plusparK,plusyz,w,y,trivial⟩
            ·exact FQ.f15 frk17 8 ⟨J,L,Q,a2,bad62,d0,d1,d8,d9,h,j,plusaug29,pluscut0,plusintI,plusparA,u,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f15 frk17 9 ⟨J,L,Q,a2,bad62,d0,d8,f,h,j,plusaug14,plusaug29,pluscut0,plusintI,plusparK,plusyz,trivial⟩
            ·exact FQ.f18 frk25 8 ⟨J,L,Q,a2,bad62,d0,d8,f,h,j,p,plusaug18,plusaug29,pluscut0,pluscut25,plusintI,plusparK,plusyz,trivial⟩
            ·exact FQ.f17 frk22 12 ⟨J,L,Q,a2,bad62,d0,d9,f,h,j,p,plusaug107,plusaug29,pluscut0,plusintI,plusparK,plusyz,y,trivial⟩
        ·rcases a5 with a5|a5
         ·exact FQ.f18 frk25 9 ⟨G,J,Q,rowX63,a5,a7,bad62,d8,d9,h,j,plusaug18,plusaug29,plusaug75,pluscut0,pluscut20,plusparK,plusyz,w,trivial⟩
         ·exact FQ.f19 frk28 3 ⟨G,J,L,Q,a2,a5,bad62,c5,d8,d9,h,j,plusaug18,plusaug29,plusaug75,pluscut0,pluscut20,plusparK,plusyz,w,trivial⟩
       ·exact FQ.f1 frk0 13 ⟨a2,pluscut20,trivial⟩
     ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
      ·exact FQ.f1 frk0 14 ⟨plusaug29,plusboost62,trivial⟩
      ·rcases plusintI with plusintI|plusintI
       ·exact FQ.f14 frk16 9 ⟨B,G,J,bad62,d0,d1,d8,j,plusaug75,plusboost62,pluscut1,plusintI,plusyz,u,w,trivial⟩
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·exact FQ.f5 frk6 6 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f8 frk10 0 ⟨B,E,a7,d4,plusaug33,pluscut1,plusintI,plusparA,plusparK,trivial⟩
           ·exact FQ.f13 frk15 5 ⟨G,J,bad62,d0,d1,j,plusaug26,plusaug55,plusaug75,plusboost62,plusparA,plusparK,u,w,trivial⟩
          ·exact FQ.f6 frk7 2 ⟨a7,d4,plusaug26,plusaug33,plusaug55,plusparK,w,trivial⟩
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·exact FQ.f5 frk6 7 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f9 frk11 4 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
           ·exact FQ.f13 frk15 6 ⟨G,J,bad62,d0,d1,j,plusaug26,plusaug55,plusaug75,plusboost62,plusparA,plusparK,u,w,trivial⟩
         ·rcases f with f|f|f
          ·exact FQ.f15 frk17 10 ⟨G,J,Q,bad62,d0,f,h,j,plusaug55,plusaug75,plusboost62,pluscut0,plusintI,plusparK,plusyz,w,trivial⟩
          ·exact FQ.f16 frk19 10 ⟨G,J,Q,bad62,d0,f,h,j,p,plusaug55,plusaug75,plusboost62,pluscut0,plusintI,plusparK,plusyz,w,trivial⟩
          ·exact FQ.f17 frk22 13 ⟨G,J,Q,rowX63,a7,bad62,d0,d9,f,h,plusaug75,plusboost62,pluscut0,plusintI,plusparK,plusyz,w,trivial⟩
        ·exact FQ.f15 frk17 11 ⟨B,E,Q,b1,bad62,d0,d8,h,j,plusaug55,plusaug75,plusboost62,pluscut0,pluscut1,plusintI,plusyz,trivial⟩
      ·rcases plusparA with plusparA|plusparA|plusparA
       ·exact FQ.f1 frk0 15 ⟨plusboost62,plusparA,trivial⟩
       ·rcases plusintI with plusintI|plusintI
        ·exact FQ.f14 frk16 10 ⟨B,G,J,b1,bad62,d0,d1,j,plusaug29,plusaug75,pluscut1,plusintI,plusparA,plusyz,w,trivial⟩
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·exact FQ.f8 frk10 1 ⟨B,E,a7,d4,plusaug33,pluscut1,plusintI,plusparA,plusparK,trivial⟩
          ·exact FQ.f9 frk11 5 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
          ·exact FQ.f9 frk11 6 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
         ·rcases f with f|f|f
          ·exact FQ.f15 frk17 12 ⟨G,J,Q,bad62,d0,f,h,j,plusaug29,plusaug75,pluscut0,plusintI,plusparA,plusparK,plusyz,w,trivial⟩
          ·exact FQ.f16 frk19 11 ⟨G,J,Q,bad62,d0,f,h,j,p,plusaug29,plusaug75,pluscut0,plusintI,plusparA,plusparK,plusyz,w,trivial⟩
          ·exact FQ.f17 frk22 14 ⟨G,J,Q,rowX63,a7,bad62,d0,d9,f,h,plusaug29,plusaug75,pluscut0,plusintI,plusparK,plusyz,w,trivial⟩
       ·exact FQ.f14 frk16 11 ⟨B,G,J,bad62,d0,d1,j,plusaug26,plusaug29,plusaug75,plusboost62,pluscut1,plusparA,u,w,trivial⟩
      ·rcases plusparK with plusparK|plusparK
       ·exact FQ.f3 frk4 0 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
       ·rcases f with f|f|f
        ·exact FQ.f15 frk17 13 ⟨G,J,Q,bad62,d0,d3,d8,f,h,j,plusaug29,plusaug75,plusboost62,pluscut0,plusparK,plusyz,trivial⟩
        ·exact FQ.f16 frk19 12 ⟨G,J,Q,bad62,d0,d3,d8,f,h,j,p,plusaug29,plusaug75,plusboost62,pluscut0,plusparK,plusyz,trivial⟩
        ·exact FQ.f17 frk22 15 ⟨G,J,Q,rowX63,a7,bad62,d0,d3,d9,f,h,plusaug29,plusaug75,plusboost62,pluscut0,plusparK,plusyz,trivial⟩
 ·rcases W with W|W
  ·rcases pluscut20 with pluscut20|pluscut20
   ·rcases plusaug104 with plusaug104|plusaug104
    ·rcases plusparK with plusparK|plusparK
     ·rcases pluscut1 with pluscut1|pluscut1
      ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
       ·exact FQ.f1 frk0 16 ⟨plusaug29,plusboost62,trivial⟩
       ·exact FQ.f16 frk19 13 ⟨J,L,b1,bad62,d0,d3,d5,d8,j,plusaug104,plusaug26,plusboost62,pluscut0,pluscut1,plusyz,t,w,trivial⟩
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·exact FQ.f1 frk0 17 ⟨plusboost62,plusparA,trivial⟩
        ·exact FQ.f16 frk19 14 ⟨J,L,b1,bad62,d0,d3,d5,j,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,plusparA,plusyz,t,w,trivial⟩
        ·exact FQ.f16 frk19 15 ⟨J,L,b1,bad62,d0,d3,j,plusaug104,plusaug26,plusaug29,plusboost62,pluscut0,pluscut1,plusparA,t,w,y,trivial⟩
       ·exact FQ.f3 frk4 1 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
      ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
       ·exact FQ.f4 frk5 5 ⟨a7,d3,plusaug2,plusparK,w,trivial⟩
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusaug55 with plusaug55|plusaug55
         ·exact FQ.f8 frk10 2 ⟨W,c2,d5,plusaug26,plusaug55,pluscut20,plusparA,trivial⟩
         ·exact FQ.f7 frk8 10 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
        ·exact FQ.f12 frk14 3 ⟨B,E,a9,c2,d5,plusaug2,plusaug26,pluscut1,pluscut20,plusparA,plusparK,w,y,trivial⟩
        ·exact FQ.f18 frk25 10 ⟨B,G,V,W,bad62,c2,d0,d1,plusaug104,plusaug2,plusaug26,plusaug29,pluscut0,pluscut1,pluscut20,plusparA,t,u,y,trivial⟩
       ·exact FQ.f11 frk13 3 ⟨B,E,c2,d5,plusaug14,plusaug2,plusaug26,pluscut1,pluscut20,plusparK,w,trivial⟩
     ·rcases pluscut10 with pluscut10|pluscut10
      ·rcases pluscut25 with pluscut25|pluscut25
       ·exact FQ.f18 frk25 11 ⟨J,b1,bad62,c2,d0,d2,d8,j,p,plusaug104,plusaug26,plusaug29,pluscut0,pluscut10,pluscut25,plusparK,plusyz,t,trivial⟩
       ·rcases a5 with a5|a5
        ·rcases c4 with c4|c4
         ·exact FQ.f4 frk5 6 ⟨V,a5,c4,d3,j,trivial⟩
         ·rcases plusintI with plusintI|plusintI
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·exact FQ.f1 frk0 18 ⟨plusaug29,plusboost62,trivial⟩
           ·exact FQ.f16 frk19 16 ⟨J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusboost62,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·exact FQ.f1 frk0 19 ⟨plusboost62,plusparA,trivial⟩
            ·exact FQ.f17 frk22 16 ⟨J,W,a5,b1,bad62,c2,d0,d5,j,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparA,plusyz,r,t,trivial⟩
            ·exact FQ.f11 frk13 4 ⟨J,bad62,c4,d0,d1,j,plusaug29,plusboost62,plusintI,plusparA,plusparK,u,trivial⟩
           ·exact FQ.f17 frk22 17 ⟨J,a9,bad62,c2,c4,d0,d3,d5,d8,j,plusaug104,plusaug29,plusboost62,pluscut0,pluscut20,plusintI,plusyz,t,trivial⟩
          ·rcases f with f|f|f
           ·exact FQ.f17 frk22 18 ⟨J,V,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
           ·exact FQ.f18 frk25 12 ⟨J,W,a9,bad62,c2,c4,d0,d5,f,p,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
           ·exact FQ.f17 frk22 19 ⟨J,W,a9,bad62,c2,c4,d0,d5,f,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
        ·rcases plusintI with plusintI|plusintI
         ·rcases pluscut12 with pluscut12|pluscut12
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·exact FQ.f1 frk0 20 ⟨plusaug29,plusboost62,trivial⟩
           ·exact FQ.f17 frk22 20 ⟨J,a5,a9,bad62,c2,d0,d9,old62,plusaug104,plusboost62,pluscut0,pluscut20,plusintI,plusyz,t,u,trivial⟩
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·exact FQ.f1 frk0 21 ⟨plusboost62,plusparA,trivial⟩
            ·exact FQ.f18 frk25 13 ⟨J,W,a5,b1,bad62,c2,d0,d5,j,plusaug104,plusaug29,pluscut0,pluscut20,pluscut25,plusintI,plusparA,plusyz,r,t,trivial⟩
            ·exact FQ.f12 frk14 4 ⟨J,a5,bad62,d0,d1,d9,j,old62,plusaug29,plusboost62,plusintI,plusparA,u,trivial⟩
           ·rcases c4 with c4|c4
            ·exact FQ.f13 frk15 7 ⟨G,W,a5,c4,d2,j,pluscut0,pluscut10,pluscut12,pluscut20,pluscut25,plusintI,t,trivial⟩
            ·exact FQ.f17 frk22 21 ⟨J,a9,bad62,c2,c4,d0,d3,d5,plusaug104,plusaug29,plusboost62,pluscut0,pluscut12,pluscut20,plusintI,plusyz,t,trivial⟩
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·exact FQ.f1 frk0 22 ⟨plusaug29,plusboost62,trivial⟩
           ·exact FQ.f11 frk13 5 ⟨J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u,trivial⟩
           ·exact FQ.f12 frk14 5 ⟨J,b1,bad62,d0,d3,d9,j,plusaug29,plusboost62,pluscut12,plusparK,plusyz,w,trivial⟩
           ·exact FQ.f12 frk14 6 ⟨J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz,trivial⟩
         ·rcases f with f|f|f
          ·exact FQ.f18 frk25 14 ⟨J,V,bad62,c2,d0,d2,d3,d8,f,j,plusaug104,plusaug29,pluscut0,pluscut10,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
          ·exact FQ.f18 frk25 15 ⟨G,J,V,W,bad62,c2,d0,f,j,p,plusaug104,plusaug29,pluscut0,pluscut20,pluscut25,plusintI,plusparK,plusyz,t,trivial⟩
          ·exact FQ.f17 frk22 22 ⟨G,J,V,W,a9,bad62,c2,d0,f,j,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
      ·exact FQ.f16 frk19 17 ⟨J,b1,bad62,d0,d8,d9,e1,j,plusaug104,plusaug29,pluscut0,pluscut10,plusparK,plusyz,t,y,trivial⟩
    ·rcases c4 with c4|c4
     ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
      ·exact FQ.f5 frk6 8 ⟨a7,c4,d8,j,plusaug2,y,trivial⟩
      ·exact FQ.f4 frk5 7 ⟨c4,d8,plusaug2,plusaug26,y,trivial⟩
      ·rcases plusaug107 with plusaug107|plusaug107
       ·rcases a5 with a5|a5
        ·exact FQ.f1 frk0 23 ⟨a5,plusaug2,trivial⟩
        ·exact FQ.f2 frk3 1 ⟨a5,plusaug107,plusaug2,trivial⟩
       ·rcases pluscut25 with pluscut25|pluscut25
        ·rcases c5 with c5|c5
         ·rcases pluscut1 with pluscut1|pluscut1
          ·rcases plusaug57 with plusaug57|plusaug57
           ·exact FQ.f9 frk11 7 ⟨J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y,trivial⟩
           ·rcases pluscut19 with pluscut19|pluscut19
            ·rcases f with f|f|f
             ·rcases pluscut15 with pluscut15|pluscut15
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·exact FQ.f1 frk0 24 ⟨plusaug29,plusboost62,trivial⟩
               ·exact FQ.f16 frk19 18 ⟨J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w,trivial⟩
               ·exact FQ.f4 frk5 8 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
               ·exact FQ.f16 frk19 19 ⟨J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,trivial⟩
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·exact FQ.f1 frk0 25 ⟨plusaug29,plusboost62,trivial⟩
               ·exact FQ.f15 frk17 14 ⟨J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
               ·exact FQ.f4 frk5 9 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
               ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                ·exact FQ.f16 frk19 20 ⟨C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
                ·exact FQ.f17 frk22 23 ⟨C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
                ·exact FQ.f16 frk19 21 ⟨C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
             ·exact FQ.f3 frk4 2 ⟨d9,f,p,plusaug57,trivial⟩
             ·exact FQ.f17 frk22 24 ⟨J,L,Q,bad62,c5,d0,d8,d9,f,h,j,p,plusaug14,plusaug26,plusaug29,pluscut19,plusyz,r,trivial⟩
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases f with f|f|f
              ·exact FQ.f15 frk17 15 ⟨B,E,Q,bad62,c4,d0,d8,f,h,j,plusaug29,plusaug57,pluscut15,pluscut19,plusyz,y,trivial⟩
              ·exact FQ.f3 frk4 3 ⟨d9,f,p,plusaug57,trivial⟩
              ·exact FQ.f6 frk7 3 ⟨Q,c5,d9,f,p,plusaug57,pluscut15,trivial⟩
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·exact FQ.f16 frk19 22 ⟨B,C,E,b1,bad62,c4,d0,d8,j,plusaug29,plusaug33,plusaug57,pluscut15,pluscut19,plusyz,t,y,trivial⟩
              ·rcases plusaug35 with plusaug35|plusaug35
               ·exact FQ.f18 frk25 16 ⟨B,C,E,a7,bad62,c4,d0,d5,d8,j,plusaug29,plusaug33,plusaug35,plusaug57,pluscut15,pluscut19,plusyz,t,y,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f18 frk25 17 ⟨B,C,J,a7,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,plusaug57,pluscut15,pluscut19,plusyz,t,trivial⟩
                ·exact FQ.f3 frk4 4 ⟨d9,f,p,plusaug57,trivial⟩
                ·exact FQ.f20 frk31 0 ⟨C,J,L,a7,bad62,c5,d0,d8,f,h,j,p,plusaug14,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f17 frk22 25 ⟨B,C,E,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,plusaug57,pluscut15,pluscut19,plusyz,t,w,y,trivial⟩
               ·exact FQ.f3 frk4 5 ⟨d9,f,p,plusaug57,trivial⟩
               ·exact FQ.f18 frk25 18 ⟨C,J,bad62,c5,d0,d8,d9,f,j,p,plusaug14,plusaug26,plusaug29,plusaug33,pluscut15,plusyz,t,w,trivial⟩
          ·rcases f with f|f|f
           ·exact FQ.f17 frk22 26 ⟨B,E,bad62,c2,c4,d0,d8,f,h,j,p,plusaug29,pluscut1,pluscut25,plusyz,r,y,trivial⟩
           ·exact FQ.f18 frk25 19 ⟨B,E,Q,bad62,c2,c5,d0,d9,f,h,j,p,plusaug29,pluscut1,pluscut20,pluscut25,plusyz,r,y,trivial⟩
           ·rcases plusaug56 with plusaug56|plusaug56
            ·exact FQ.f17 frk22 27 ⟨J,Q,bad62,c2,c5,d0,f,h,j,p,plusaug14,plusaug26,plusaug29,plusaug56,pluscut20,plusyz,r,y,trivial⟩
            ·exact FQ.f17 frk22 28 ⟨B,E,Q,bad62,c5,d0,d8,f,h,j,p,plusaug14,plusaug26,plusaug29,plusaug56,pluscut1,plusyz,r,trivial⟩
         ·rcases pluscut15 with pluscut15|pluscut15
          ·exact FQ.f5 frk6 9 ⟨c5,plusaug107,pluscut15,trivial⟩
          ·rcases pluscut1 with pluscut1|pluscut1
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·rcases plusaug57 with plusaug57|plusaug57
             ·exact FQ.f9 frk11 8 ⟨J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y,trivial⟩
             ·rcases plusparK with plusparK|plusparK
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·exact FQ.f1 frk0 26 ⟨plusaug29,plusboost62,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f15 frk17 16 ⟨J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
                ·exact FQ.f3 frk4 6 ⟨d9,f,p,plusaug57,trivial⟩
                ·exact FQ.f17 frk22 29 ⟨C,J,bad62,d0,d9,f,j,p,plusaug107,plusaug26,plusaug33,plusboost62,pluscut15,plusyz,r,t,y,trivial⟩
               ·exact FQ.f4 frk5 10 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
               ·exact FQ.f3 frk4 7 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
              ·exact FQ.f15 frk17 17 ⟨C,J,b1,bad62,d0,d8,j,plusaug14,plusaug29,plusaug33,pluscut15,plusparK,plusyz,t,trivial⟩
            ·rcases plusaug35 with plusaug35|plusaug35
             ·rcases plusaug57 with plusaug57|plusaug57
              ·exact FQ.f9 frk11 9 ⟨J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y,trivial⟩
              ·rcases f with f|f|f
               ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
                ·exact FQ.f1 frk0 27 ⟨plusaug29,plusboost62,trivial⟩
                ·exact FQ.f15 frk17 18 ⟨J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
                ·exact FQ.f4 frk5 11 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
                ·exact FQ.f17 frk22 30 ⟨C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
               ·exact FQ.f3 frk4 8 ⟨d9,f,p,plusaug57,trivial⟩
               ·exact FQ.f8 frk10 3 ⟨C,a7,d9,f,p,plusaug107,plusaug26,plusaug33,plusaug35,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f17 frk22 31 ⟨C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,plusyz,r,t,trivial⟩
              ·exact FQ.f20 frk31 1 ⟨C,J,a7,bad62,c2,d0,d3,d9,f,j,p,plusaug26,plusaug33,plusaug35,pluscut15,pluscut25,plusyz,r,t,y,trivial⟩
              ·exact FQ.f19 frk28 4 ⟨C,J,W,a7,bad62,c4,d0,d8,f,j,p,plusaug107,plusaug26,plusaug33,plusaug35,pluscut15,plusyz,r,t,trivial⟩
            ·rcases plusaug57 with plusaug57|plusaug57
             ·exact FQ.f9 frk11 10 ⟨J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y,trivial⟩
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·exact FQ.f1 frk0 28 ⟨plusaug29,plusboost62,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f15 frk17 19 ⟨J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
               ·exact FQ.f3 frk4 9 ⟨d9,f,p,plusaug57,trivial⟩
               ·exact FQ.f18 frk25 20 ⟨C,J,bad62,d0,d8,d9,f,j,p,plusaug107,plusaug14,plusaug26,plusaug33,plusboost62,pluscut15,plusyz,t,w,trivial⟩
              ·exact FQ.f4 frk5 12 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
              ·exact FQ.f16 frk19 23 ⟨C,J,bad62,c4,d0,d3,d5,d8,j,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
           ·rcases pluscut16 with pluscut16|pluscut16
            ·rcases plusaug35 with plusaug35|plusaug35
             ·exact FQ.f18 frk25 21 ⟨B,E,bad62,c2,d0,d5,d8,h,j,p,plusaug14,plusaug29,plusaug35,pluscut1,pluscut25,plusyz,r,y,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f18 frk25 22 ⟨B,E,bad62,c2,d0,d8,f,h,j,p,plusaug29,pluscut1,pluscut15,pluscut25,plusyz,r,t,y,trivial⟩
              ·exact FQ.f17 frk22 32 ⟨B,E,bad62,c2,d0,d9,f,h,j,p,plusaug26,plusaug29,pluscut1,pluscut25,plusyz,r,y,trivial⟩
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·exact FQ.f18 frk25 23 ⟨B,C,E,bad62,d0,f,j,p,plusaug104,plusaug107,plusaug26,plusaug29,plusaug33,pluscut1,pluscut15,pluscut16,plusyz,t,y,trivial⟩
               ·exact FQ.f21 frk34 0 ⟨B,C,E,W,a7,bad62,c2,c4,c5,d0,d8,f,j,p,plusaug29,plusaug33,plusaug35,pluscut1,pluscut15,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f20 frk31 2 ⟨B,C,E,W,bad62,c2,d0,f,j,p,plusaug14,plusaug29,plusaug33,plusaug35,pluscut1,pluscut15,pluscut16,pluscut25,plusyz,t,y,trivial⟩
            ·exact FQ.f16 frk19 24 ⟨B,E,b1,bad62,c2,d0,d8,j,p,plusaug14,plusaug26,plusaug29,pluscut1,pluscut16,pluscut25,plusyz,trivial⟩
        ·exact FQ.f3 frk4 10 ⟨plusaug107,pluscut20,pluscut25,trivial⟩
     ·rcases pluscut1 with pluscut1|pluscut1
      ·rcases pluscut25 with pluscut25|pluscut25
       ·rcases plusparK with plusparK|plusparK
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases pluscut19 with pluscut19|pluscut19
          ·rcases f with f|f|f
           ·exact FQ.f16 frk19 25 ⟨J,L,Q,bad62,c4,d0,d3,d8,f,h,j,plusaug26,plusaug29,pluscut15,pluscut19,plusyz,w,trivial⟩
           ·exact FQ.f16 frk19 26 ⟨J,L,bad62,d0,d9,f,j,p,plusaug104,plusaug26,plusaug29,pluscut0,pluscut19,plusyz,r,t,y,trivial⟩
           ·exact FQ.f17 frk22 33 ⟨J,L,Q,a9,bad62,c4,d0,d3,d9,f,h,j,plusaug26,plusaug29,pluscut15,pluscut19,plusyz,w,trivial⟩
          ·rcases plusaug57 with plusaug57|plusaug57
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·exact FQ.f13 frk15 8 ⟨J,L,c2,c4,d5,e0,p,plusaug26,plusaug57,pluscut1,pluscut25,plusparA,w,trivial⟩
            ·exact FQ.f7 frk8 11 ⟨B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r,trivial⟩
            ·exact FQ.f16 frk19 27 ⟨J,L,bad62,c2,c4,d0,d1,e0,old62,plusaug26,plusaug29,plusaug57,pluscut1,pluscut25,plusparA,u,trivial⟩
           ·exact FQ.f7 frk8 12 ⟨B,E,d3,d8,plusaug57,pluscut19,plusparK,w,trivial⟩
         ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
          ·exact FQ.f1 frk0 29 ⟨plusaug29,plusboost62,trivial⟩
          ·exact FQ.f14 frk16 12 ⟨J,b1,bad62,c4,d0,d8,j,plusaug26,plusboost62,pluscut15,plusparK,plusyz,r,t,trivial⟩
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·exact FQ.f1 frk0 30 ⟨plusboost62,plusparA,trivial⟩
           ·exact FQ.f14 frk16 13 ⟨J,b1,bad62,c4,d0,j,plusaug26,plusaug29,pluscut15,plusparA,plusparK,plusyz,r,t,trivial⟩
           ·exact FQ.f14 frk16 14 ⟨J,b1,bad62,c4,d0,j,plusaug26,plusaug29,plusboost62,pluscut15,plusparA,plusparK,r,t,trivial⟩
          ·exact FQ.f3 frk4 11 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
        ·rcases plusintI with plusintI|plusintI
         ·rcases pluscut16 with pluscut16|pluscut16
          ·exact FQ.f14 frk16 15 ⟨J,L,b1,bad62,c4,d0,d8,h,j,plusaug29,pluscut1,pluscut16,plusintI,plusyz,r,trivial⟩
          ·rcases pluscut15 with pluscut15|pluscut15
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk0 31 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f17 frk22 34 ⟨J,Q,b1,bad62,c2,c4,d0,d1,d8,h,p,plusboost62,pluscut15,pluscut25,plusintI,plusparK,plusyz,trivial⟩
             ·exact FQ.f1 frk0 32 ⟨plusboost62,plusparA,trivial⟩
             ·exact FQ.f18 frk25 24 ⟨J,Q,bad62,c2,c4,d0,d3,d5,d8,h,j,p,plusaug29,plusboost62,pluscut15,pluscut25,plusintI,plusyz,trivial⟩
            ·exact FQ.f14 frk16 16 ⟨J,b1,bad62,c4,d0,j,plusaug29,pluscut0,pluscut16,plusparA,plusparK,plusyz,r,t,trivial⟩
            ·exact FQ.f17 frk22 35 ⟨J,Q,bad62,c2,d0,d9,h,p,plusaug29,pluscut15,pluscut16,pluscut25,plusintI,plusparA,plusparK,u,trivial⟩
           ·exact FQ.f14 frk16 17 ⟨J,b1,bad62,c4,d0,d8,j,plusaug29,pluscut15,pluscut16,plusintI,plusyz,r,t,trivial⟩
         ·rcases pluscut10 with pluscut10|pluscut10
          ·exact FQ.f18 frk25 25 ⟨J,b1,bad62,c2,d0,d2,d8,h,j,p,plusaug26,plusaug29,pluscut0,pluscut10,pluscut25,plusparK,plusyz,t,trivial⟩
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f2 frk3 2 ⟨a7,plusaug2,plusintI,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·rcases pluscut15 with pluscut15|pluscut15
             ·exact FQ.f19 frk28 5 ⟨J,L,Q,bad62,c2,d0,d5,d8,h,p,plusaug2,plusaug29,plusaug35,pluscut1,pluscut15,pluscut25,plusintI,plusparK,plusyz,trivial⟩
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·exact FQ.f16 frk19 28 ⟨C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
              ·exact FQ.f17 frk23 0 ⟨C,J,a7,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
              ·exact FQ.f16 frk19 29 ⟨C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
            ·rcases pluscut15 with pluscut15|pluscut15
             ·exact FQ.f18 frk25 26 ⟨J,L,Q,bad62,d0,d5,d8,e1,h,plusaug2,plusaug29,plusaug35,pluscut1,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f14 frk16 18 ⟨J,bad62,c4,d0,d8,f,plusaug2,plusaug26,plusaug29,pluscut15,plusparK,plusyz,r,t,trivial⟩
              ·exact FQ.f17 frk23 1 ⟨J,bad62,c2,d0,d9,f,p,plusaug2,plusaug26,plusaug29,pluscut15,pluscut25,plusparK,plusyz,r,t,y,trivial⟩
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·exact FQ.f17 frk23 2 ⟨C,J,W,a9,bad62,d0,d5,d8,f,plusaug2,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
               ·exact FQ.f19 frk28 6 ⟨C,J,L,W,a7,a9,bad62,d0,d8,f,h,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t,trivial⟩
               ·exact FQ.f17 frk23 3 ⟨C,J,W,a9,bad62,d0,d8,f,plusaug2,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
           ·rcases plusaug107 with plusaug107|plusaug107
            ·rcases a5 with a5|a5
             ·exact FQ.f1 frk0 33 ⟨a5,plusaug2,trivial⟩
             ·exact FQ.f2 frk3 3 ⟨a5,plusaug107,plusaug2,trivial⟩
            ·rcases c5 with c5|c5
             ·rcases pluscut15 with pluscut15|pluscut15
              ·rcases f with f|f|f
               ·exact FQ.f18 frk25 27 ⟨J,L,Q,bad62,c2,c4,d0,d8,f,h,p,plusaug29,pluscut1,pluscut15,pluscut25,plusintI,plusparK,plusyz,trivial⟩
               ·exact FQ.f17 frk23 4 ⟨J,Q,bad62,c2,c4,d0,f,h,j,p,plusaug29,pluscut15,pluscut25,plusintI,plusparK,plusyz,y,trivial⟩
               ·exact FQ.f17 frk23 5 ⟨J,Q,bad62,c2,c4,c5,d0,f,h,j,p,plusaug29,pluscut15,pluscut25,plusintI,plusparK,plusyz,y,trivial⟩
              ·rcases f with f|f|f
               ·rcases pluscut19 with pluscut19|pluscut19
                ·exact FQ.f14 frk16 19 ⟨J,L,bad62,c4,d0,d8,f,h,j,plusaug29,pluscut19,plusintI,plusparK,plusyz,r,trivial⟩
                ·exact FQ.f18 frk25 28 ⟨B,J,bad62,c2,c4,d0,d8,f,p,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusparK,plusyz,r,t,trivial⟩
               ·exact FQ.f17 frk23 6 ⟨J,bad62,c2,c4,d0,d9,f,p,plusaug26,plusaug29,pluscut15,pluscut25,plusparK,plusyz,r,t,y,trivial⟩
               ·exact FQ.f18 frk25 29 ⟨J,L,Q,bad62,c2,c4,c5,d0,d8,d9,f,h,p,plusaug26,plusaug29,pluscut1,pluscut20,plusyz,r,trivial⟩
             ·rcases pluscut15 with pluscut15|pluscut15
              ·exact FQ.f5 frk6 10 ⟨c5,plusaug107,pluscut15,trivial⟩
              ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
               ·exact FQ.f15 frk17 20 ⟨C,J,b1,bad62,c4,d0,d8,j,plusaug29,plusaug33,pluscut15,plusparK,plusyz,t,trivial⟩
               ·rcases plusaug35 with plusaug35|plusaug35
                ·exact FQ.f17 frk23 7 ⟨C,J,a7,b1,bad62,d0,d5,d8,j,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
                ·rcases f with f|f|f
                 ·exact FQ.f17 frk23 8 ⟨C,J,a7,bad62,c4,d0,d8,f,j,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
                 ·exact FQ.f20 frk31 3 ⟨C,J,a7,bad62,c2,c4,d0,d9,f,p,plusaug26,plusaug33,plusaug35,pluscut15,pluscut25,plusparK,plusyz,t,y,trivial⟩
                 ·exact FQ.f20 frk31 4 ⟨C,J,L,a7,bad62,c4,d0,d8,f,h,j,p,plusaug107,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f16 frk19 30 ⟨C,J,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t,w,trivial⟩
                ·exact FQ.f19 frk28 7 ⟨C,J,bad62,c2,c4,d0,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut25,plusintI,plusparK,plusyz,t,w,y,trivial⟩
                ·exact FQ.f18 frk25 30 ⟨C,J,bad62,c4,d0,d8,f,j,p,plusaug107,plusaug26,plusaug29,plusaug33,pluscut15,plusparK,plusyz,t,w,trivial⟩
       ·rcases a5 with a5|a5
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug57 with plusaug57|plusaug57
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f5 frk6 11 ⟨a7,plusaug104,plusaug2,plusaug57,plusparK,r,trivial⟩
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·exact FQ.f7 frk8 13 ⟨J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w,trivial⟩
            ·rcases pluscut19 with pluscut19|pluscut19
             ·exact FQ.f15 frk17 21 ⟨J,L,b1,bad62,d0,d3,d5,h,plusaug2,plusaug26,plusaug29,plusaug57,pluscut19,plusyz,r,w,trivial⟩
             ·exact FQ.f7 frk8 14 ⟨B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r,trivial⟩
            ·exact FQ.f14 frk16 20 ⟨J,L,bad62,c4,d0,d1,d3,plusaug2,plusaug26,plusaug29,plusaug57,pluscut1,plusparA,u,w,trivial⟩
           ·exact FQ.f1 frk0 34 ⟨a5,plusaug2,trivial⟩
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f4 frk5 13 ⟨a7,d3,plusaug2,plusparK,w,trivial⟩
           ·rcases pluscut19 with pluscut19|pluscut19
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·exact FQ.f1 frk0 35 ⟨plusaug29,plusboost62,trivial⟩
              ·exact FQ.f16 frk19 31 ⟨J,L,Q,b1,bad62,c4,d0,d3,d8,h,plusaug2,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w,trivial⟩
              ·exact FQ.f16 frk19 32 ⟨J,L,Q,b1,bad62,d0,d3,d5,h,plusaug2,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,w,trivial⟩
              ·exact FQ.f3 frk4 12 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·exact FQ.f1 frk1 0 ⟨plusaug29,plusboost62,trivial⟩
              ·exact FQ.f16 frk19 33 ⟨J,W,a5,b1,bad62,d0,d5,d8,plusaug2,plusaug26,plusboost62,pluscut15,plusparK,plusyz,r,t,trivial⟩
              ·exact FQ.f15 frk17 22 ⟨J,b1,bad62,d0,d5,plusaug2,plusaug26,plusaug29,plusboost62,pluscut15,plusparK,plusyz,r,t,w,trivial⟩
              ·exact FQ.f3 frk4 13 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
            ·exact FQ.f7 frk8 15 ⟨B,E,d3,d8,plusaug57,pluscut19,plusparK,w,trivial⟩
           ·exact FQ.f1 frk1 1 ⟨a5,plusaug2,trivial⟩
         ·rcases plusintI with plusintI|plusintI
          ·rcases plusaug57 with plusaug57|plusaug57
           ·exact FQ.f15 frk17 23 ⟨J,L,b1,bad62,c4,d0,j,plusaug104,plusaug29,plusaug57,pluscut0,pluscut1,plusintI,plusyz,r,t,trivial⟩
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·exact FQ.f1 frk1 2 ⟨plusaug29,plusboost62,trivial⟩
              ·rcases pluscut12 with pluscut12|pluscut12
               ·exact FQ.f15 frk17 24 ⟨J,L,Q,bad62,c4,d0,d1,d9,h,plusboost62,pluscut1,pluscut12,pluscut15,plusintI,plusparA,plusyz,trivial⟩
               ·exact FQ.f11 frk13 6 ⟨J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u,trivial⟩
              ·exact FQ.f1 frk1 3 ⟨plusboost62,plusparA,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f16 frk19 34 ⟨J,L,Q,bad62,c4,d0,d3,d8,f,h,j,plusaug29,plusboost62,pluscut1,pluscut15,plusintI,plusyz,trivial⟩
               ·exact FQ.f3 frk4 14 ⟨d9,f,p,plusaug57,trivial⟩
               ·exact FQ.f11 frk13 7 ⟨J,L,Q,a9,d3,d9,f,plusboost62,pluscut1,pluscut15,plusintI,plusparA,trivial⟩
             ·exact FQ.f17 frk23 9 ⟨J,L,W,a5,b1,bad62,d0,d5,d8,h,j,plusaug29,pluscut1,pluscut15,plusintI,plusyz,r,t,trivial⟩
            ·exact FQ.f13 frk15 9 ⟨J,b1,bad62,c4,d0,h,j,plusaug29,plusaug57,plusintI,plusparA,plusparK,plusyz,r,trivial⟩
            ·exact FQ.f11 frk13 8 ⟨J,bad62,c4,d0,d1,d8,d9,j,plusaug29,plusintI,plusparA,u,trivial⟩
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f2 frk3 4 ⟨a7,plusaug2,plusintI,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·rcases pluscut15 with pluscut15|pluscut15
             ·exact FQ.f16 frk19 35 ⟨J,L,Q,b1,bad62,d0,d5,d8,h,plusaug2,plusaug29,plusaug35,pluscut1,pluscut15,plusintI,plusparK,plusyz,trivial⟩
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·exact FQ.f16 frk20 0 ⟨C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
              ·exact FQ.f17 frk23 10 ⟨C,J,a7,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
              ·exact FQ.f16 frk20 1 ⟨C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
            ·rcases pluscut15 with pluscut15|pluscut15
             ·rcases f with f|f|f
              ·exact FQ.f15 frk17 25 ⟨J,L,Q,bad62,c4,d0,d8,f,h,plusaug2,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz,trivial⟩
              ·exact FQ.f18 frk25 31 ⟨J,L,Q,bad62,d0,d9,f,h,p,plusaug18,plusaug2,plusaug29,pluscut1,pluscut15,pluscut25,plusintI,plusparK,plusyz,trivial⟩
              ·exact FQ.f17 frk23 11 ⟨J,L,Q,V,a9,bad62,d0,d3,d8,f,h,plusaug2,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz,trivial⟩
             ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
              ·exact FQ.f16 frk20 2 ⟨C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f18 frk25 32 ⟨C,J,W,a5,a7,bad62,d0,d8,f,plusaug2,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
               ·exact FQ.f21 frk34 1 ⟨C,J,L,a7,bad62,d0,d9,f,p,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,pluscut25,plusparK,plusyz,t,trivial⟩
               ·exact FQ.f19 frk28 8 ⟨C,J,L,W,a7,a9,bad62,d0,d8,f,h,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusyz,r,t,trivial⟩
              ·exact FQ.f16 frk20 3 ⟨C,J,b1,bad62,d0,d5,d8,plusaug2,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
           ·exact FQ.f1 frk1 4 ⟨a5,plusaug2,trivial⟩
        ·rcases plusparK with plusparK|plusparK
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·exact FQ.f4 frk5 14 ⟨a7,d3,plusaug2,plusparK,w,trivial⟩
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases pluscut19 with pluscut19|pluscut19
            ·rcases pluscut15 with pluscut15|pluscut15
             ·exact FQ.f19 frk28 9 ⟨J,L,Q,a5,b1,bad62,d0,d3,d8,h,plusaug18,plusaug2,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusyz,w,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f19 frk28 10 ⟨J,L,a9,bad62,c2,d0,d2,d3,d8,f,plusaug2,plusaug26,plusaug29,pluscut10,pluscut15,pluscut19,pluscut20,plusyz,t,w,trivial⟩
              ·exact FQ.f19 frk28 11 ⟨J,L,bad62,d0,d2,d3,d9,f,p,plusaug2,plusaug26,plusaug29,pluscut10,pluscut15,pluscut19,plusyz,r,t,w,trivial⟩
              ·exact FQ.f18 frk25 33 ⟨J,L,a5,a9,bad62,d0,d8,f,plusaug18,plusaug2,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusparK,plusyz,r,t,trivial⟩
            ·rcases plusaug57 with plusaug57|plusaug57
             ·rcases plusparA with plusparA|plusparA|plusparA
              ·exact FQ.f7 frk8 16 ⟨J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w,trivial⟩
              ·exact FQ.f7 frk8 17 ⟨B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r,trivial⟩
              ·exact FQ.f17 frk23 12 ⟨J,L,a5,bad62,d0,d1,d3,plusaug18,plusaug2,plusaug26,plusaug29,plusaug57,pluscut1,pluscut25,plusparA,u,w,trivial⟩
             ·exact FQ.f7 frk8 18 ⟨B,E,d3,d8,plusaug57,pluscut19,plusparK,w,trivial⟩
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·exact FQ.f1 frk1 5 ⟨plusaug29,plusboost62,trivial⟩
            ·exact FQ.f18 frk25 34 ⟨J,L,a5,bad62,d8,d9,e1,h,plusaug18,plusaug2,plusaug26,plusboost62,pluscut1,pluscut10,pluscut25,plusparK,plusyz,r,trivial⟩
            ·exact FQ.f18 frk25 35 ⟨J,L,a5,bad62,d9,e1,h,plusaug18,plusaug2,plusaug26,plusaug29,plusboost62,pluscut1,pluscut10,pluscut25,plusparK,plusyz,r,trivial⟩
            ·exact FQ.f3 frk4 15 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
          ·exact FQ.f3 frk4 16 ⟨a5,plusaug2,pluscut20,pluscut25,trivial⟩
         ·rcases plusaug75 with plusaug75|plusaug75
          ·exact FQ.f17 frk23 13 ⟨J,L,a5,bad62,d1,d8,d9,h,j,plusaug18,plusaug29,plusaug75,pluscut1,pluscut25,plusparK,plusyz,r,trivial⟩
          ·rcases pluscut12 with pluscut12|pluscut12
           ·rcases pluscut15 with pluscut15|pluscut15
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
              ·exact FQ.f1 frk1 6 ⟨plusaug29,plusboost62,trivial⟩
              ·exact FQ.f18 frk26 0 ⟨J,L,Q,a5,bad62,d0,d1,d8,h,j,plusaug18,plusboost62,pluscut1,pluscut15,pluscut25,plusparK,plusyz,u,trivial⟩
              ·exact FQ.f1 frk1 7 ⟨plusboost62,plusparA,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f18 frk26 1 ⟨J,L,Q,a9,bad62,c2,d0,d3,d8,f,h,plusaug29,plusaug75,plusboost62,pluscut1,pluscut15,pluscut20,plusparK,plusyz,trivial⟩
               ·exact FQ.f7 frk8 19 ⟨J,L,d9,f,p,pluscut1,plusparA,plusparK,trivial⟩
               ·exact FQ.f18 frk26 2 ⟨J,L,Q,a9,bad62,c2,d0,d3,f,h,plusaug29,plusaug75,plusboost62,pluscut1,pluscut15,pluscut20,plusparK,plusyz,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f16 frk20 4 ⟨J,a9,bad62,c2,d0,f,h,plusaug29,plusaug75,pluscut0,pluscut20,plusparA,plusparK,plusyz,r,t,trivial⟩
              ·exact FQ.f18 frk26 3 ⟨J,L,a9,bad62,c2,d0,d9,f,h,p,plusaug29,plusaug75,pluscut0,pluscut1,pluscut20,plusparK,plusyz,r,t,trivial⟩
              ·exact FQ.f18 frk26 4 ⟨J,L,Q,a5,a9,bad62,d0,f,h,j,plusaug18,plusaug29,pluscut1,pluscut15,pluscut25,plusparA,plusparK,plusyz,r,trivial⟩
             ·exact FQ.f15 frk17 26 ⟨J,L,Q,bad62,d0,d1,d8,h,j,plusaug29,plusaug75,pluscut1,pluscut15,plusparA,plusparK,u,trivial⟩
            ·rcases plusintI with plusintI|plusintI
             ·exact FQ.f18 frk26 5 ⟨J,L,a5,b1,bad62,d0,d8,h,j,plusaug18,plusaug29,pluscut1,pluscut15,pluscut25,plusintI,plusyz,r,t,trivial⟩
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·exact FQ.f2 frk3 5 ⟨a7,plusaug2,plusintI,trivial⟩
              ·rcases pluscut10 with pluscut10|pluscut10
               ·rcases f with f|f|f
                ·exact FQ.f11 frk13 9 ⟨a9,c2,d0,d2,f,pluscut10,pluscut12,pluscut15,pluscut20,t,trivial⟩
                ·exact FQ.f19 frk28 12 ⟨J,L,a9,bad62,c2,d0,d2,f,p,plusaug29,plusaug75,pluscut1,pluscut10,pluscut15,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
                ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
                 ·exact FQ.f19 frk28 13 ⟨C,J,L,a5,a9,bad62,d0,f,plusaug18,plusaug2,plusaug26,plusaug29,plusaug33,pluscut1,pluscut12,pluscut15,pluscut25,plusparK,plusyz,t,trivial⟩
                 ·rcases plusaug35 with plusaug35|plusaug35
                  ·exact FQ.f8 frk10 4 ⟨C,a7,plusaug26,plusaug33,plusaug35,pluscut12,pluscut15,t,trivial⟩
                  ·exact FQ.f21 frk34 2 ⟨C,J,L,a5,a7,a9,bad62,d0,d8,f,h,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,pluscut25,plusyz,r,t,trivial⟩
                 ·exact FQ.f20 frk31 5 ⟨C,J,L,a5,a9,bad62,d0,d8,f,plusaug18,plusaug2,plusaug26,plusaug29,plusaug33,pluscut1,pluscut15,pluscut25,plusparK,plusyz,t,w,trivial⟩
               ·exact FQ.f19 frk28 14 ⟨J,L,a5,bad62,d0,d8,e1,h,plusaug18,plusaug2,plusaug26,plusaug29,pluscut1,pluscut10,pluscut15,pluscut25,plusyz,r,t,trivial⟩
              ·exact FQ.f3 frk4 17 ⟨a5,plusaug2,pluscut20,pluscut25,trivial⟩
           ·exact FQ.f12 frk14 7 ⟨J,b1,bad62,d0,d3,d8,j,plusaug29,plusaug75,pluscut12,plusparK,plusyz,w,trivial⟩
      ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
       ·exact FQ.f16 frk20 5 ⟨B,C,E,b1,bad62,c4,d0,d8,j,plusaug104,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,plusyz,t,trivial⟩
       ·rcases plusaug107 with plusaug107|plusaug107
        ·rcases a5 with a5|a5
         ·rcases rowX63 with rowX63|rowX63
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f20 frk31 6 ⟨B,C,E,rowX63,a5,a7,b1,bad62,d0,d2,d5,d8,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
            ·exact FQ.f20 frk31 7 ⟨B,C,J,rowX63,a5,a7,bad62,d0,d2,d5,e0,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f18 frk26 6 ⟨B,C,E,a7,b1,bad62,d0,d1,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t,trivial⟩
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·exact FQ.f20 frk31 8 ⟨B,C,W,a5,a7,bad62,d0,d5,d8,e1,h,j,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·exact FQ.f20 frk31 9 ⟨B,C,E,W,a5,bad62,d0,d5,d8,e1,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f20 frk31 10 ⟨B,C,E,a7,bad62,d0,d5,d8,e1,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f20 frk31 11 ⟨B,C,E,W,a5,bad62,d0,d5,d7,d8,e1,h,plusadv12,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f18 frk26 7 ⟨B,E,W,a5,a7,b1,bad62,d0,d1,d8,e1,plusadv12,plusaug104,plusaug2,plusaug35,pluscut1,pluscut10,plusyz,r,trivial⟩
             ·exact FQ.f1 frk1 8 ⟨a5,plusaug2,trivial⟩
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases plusaug35 with plusaug35|plusaug35
             ·exact FQ.f20 frk31 12 ⟨B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·exact FQ.f20 frk31 13 ⟨B,C,J,a7,b1,bad62,d0,d2,j,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f20 frk31 14 ⟨B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f19 frk28 15 ⟨C,J,a7,a9,bad62,c2,d0,d5,d8,h,j,plusadv12,plusaug2,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f19 frk28 16 ⟨B,J,rowX63,a7,bad62,c2,d0,d1,d2,d8,j,plusadv12,plusaug104,plusaug2,plusaug35,pluscut1,pluscut10,pluscut20,plusyz,u,trivial⟩
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·rcases plusaug75 with plusaug75|plusaug75
              ·exact FQ.f11 frk13 10 ⟨C,d2,d7,plusadv12,plusaug104,plusaug2,plusaug33,plusaug75,pluscut10,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f16 frk20 6 ⟨B,E,a9,bad62,c2,d0,d1,d8,e0,f,h,plusaug29,plusaug75,pluscut1,pluscut20,plusyz,r,trivial⟩
               ·exact FQ.f10 frk12 1 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
               ·rcases plusaug35 with plusaug35|plusaug35
                ·exact FQ.f20 frk31 15 ⟨B,C,E,a9,bad62,c2,d0,d1,d8,f,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
                ·exact FQ.f19 frk28 17 ⟨B,C,J,a9,bad62,c2,d0,d7,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut20,plusyz,trivial⟩
             ·exact FQ.f20 frk31 16 ⟨B,C,E,a7,b1,bad62,d0,d2,d5,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
             ·rcases plusaug56 with plusaug56|plusaug56
              ·rcases f with f|f|f
               ·exact FQ.f9 frk11 11 ⟨a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20,trivial⟩
               ·exact FQ.f10 frk12 2 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
               ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
                ·exact FQ.f19 frk28 18 ⟨B,C,J,a9,bad62,d0,d2,d7,f,h,plusadv12,plusadv14,plusaug104,plusaug2,plusaug29,plusaug33,pluscut1,pluscut10,plusyz,trivial⟩
                ·exact FQ.f6 frk7 4 ⟨C,a7,plusadv14,plusaug104,plusaug26,plusaug33,plusaug56,trivial⟩
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·exact FQ.f12 frk14 8 ⟨Q,W,a7,c2,d0,d8,f,plusadv14,plusaug56,pluscut15,pluscut20,trivial⟩
                 ·exact FQ.f18 frk26 8 ⟨C,J,W,rowX63,a5,bad62,d0,d7,d8,f,plusadv12,plusaug2,plusaug26,plusaug29,plusaug33,plusaug56,pluscut15,plusyz,t,trivial⟩
                ·exact FQ.f19 frk28 19 ⟨B,C,J,a9,bad62,d0,d2,d7,f,h,plusadv12,plusadv14,plusaug104,plusaug2,plusaug29,plusaug33,pluscut1,pluscut10,plusyz,trivial⟩
              ·exact FQ.f17 frk23 14 ⟨B,C,E,b1,bad62,d0,d5,d7,d8,h,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug56,pluscut1,plusyz,trivial⟩
             ·rcases plusaug35 with plusaug35|plusaug35
              ·exact FQ.f19 frk28 20 ⟨B,C,E,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut1,pluscut10,plusyz,trivial⟩
              ·rcases plusparK with plusparK|plusparK
               ·exact FQ.f7 frk8 20 ⟨B,E,d8,plusaug104,plusaug26,pluscut1,plusparK,r,trivial⟩
               ·rcases plusintI with plusintI|plusintI
                ·exact FQ.f17 frk23 15 ⟨J,W,a5,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug2,plusaug35,pluscut10,plusintI,plusyz,r,trivial⟩
                ·rcases plusaug75 with plusaug75|plusaug75
                 ·exact FQ.f8 frk10 5 ⟨W,a5,a7,plusadv12,plusaug2,plusaug75,plusintI,plusparK,plusyz,trivial⟩
                 ·rcases plusaug56 with plusaug56|plusaug56
                  ·rcases pluscut15 with pluscut15|pluscut15
                   ·rcases f with f|f|f
                    ·exact FQ.f19 frk28 21 ⟨B,C,E,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug33,plusaug35,plusaug56,plusaug75,pluscut1,pluscut20,plusintI,plusyz,trivial⟩
                    ·exact FQ.f21 frk34 3 ⟨B,C,W,a7,a9,bad62,c2,d0,e0,f,p,plusadv12,plusaug104,plusaug26,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
                    ·exact FQ.f20 frk31 17 ⟨B,C,Q,rowX63,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut15,pluscut20,plusyz,trivial⟩
                   ·exact FQ.f19 frk28 22 ⟨C,J,rowX63,a5,a7,b1,bad62,c2,d0,e0,plusadv12,plusaug26,plusaug33,plusaug35,plusaug56,plusaug75,pluscut15,pluscut20,plusyz,t,trivial⟩
                  ·exact FQ.f19 frk28 23 ⟨B,C,E,a7,b1,bad62,d0,d2,d8,h,plusadv12,plusaug2,plusaug26,plusaug33,plusaug35,plusaug56,pluscut1,pluscut10,plusyz,trivial⟩
            ·exact FQ.f1 frk1 9 ⟨a5,plusaug2,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f18 frk26 9 ⟨B,C,E,a7,b1,bad62,d0,d1,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t,trivial⟩
            ·rcases plusintI with plusintI|plusintI
             ·exact FQ.f20 frk31 18 ⟨B,C,W,a5,a7,bad62,d0,d5,d8,e1,h,j,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusintI,plusyz,t,trivial⟩
             ·exact FQ.f19 frk28 24 ⟨B,C,E,W,a5,a7,bad62,c4,d0,d5,d8,e1,h,j,plusaug29,plusaug33,pluscut1,pluscut10,plusintI,plusyz,trivial⟩
         ·rcases rowX63 with rowX63|rowX63
          ·rcases pluscut25 with pluscut25|pluscut25
           ·exact FQ.f20 frk31 19 ⟨B,C,E,W,rowX63,a5,a7,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,trivial⟩
           ·rcases pluscut10 with pluscut10|pluscut10
            ·exact FQ.f19 frk28 25 ⟨B,J,rowX63,a5,bad62,d0,d2,e0,plusaug104,plusaug107,plusaug18,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,pluscut25,plusyz,r,t,trivial⟩
            ·exact FQ.f21 frk34 4 ⟨B,C,E,W,rowX63,a5,a7,bad62,d0,d8,d9,e1,h,plusaug107,plusaug18,plusaug29,plusaug33,pluscut1,pluscut10,pluscut25,plusyz,r,trivial⟩
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·rcases plusaug35 with plusaug35|plusaug35
             ·exact FQ.f20 frk31 20 ⟨B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
             ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
              ·exact FQ.f20 frk31 21 ⟨B,C,J,a7,b1,bad62,d0,d2,j,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f20 frk31 22 ⟨B,C,E,a7,b1,bad62,d0,d2,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f19 frk28 26 ⟨C,J,a7,a9,bad62,c2,d0,d5,d8,h,j,plusadv12,plusaug2,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f19 frk28 27 ⟨B,J,rowX63,a7,bad62,c2,d0,d1,d2,d8,j,plusadv12,plusaug104,plusaug2,plusaug35,pluscut1,pluscut10,pluscut20,plusyz,u,trivial⟩
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·rcases plusaug75 with plusaug75|plusaug75
              ·exact FQ.f11 frk13 11 ⟨C,d2,d7,plusadv12,plusaug104,plusaug2,plusaug33,plusaug75,pluscut10,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f16 frk20 7 ⟨B,E,a9,bad62,c2,d0,d1,d8,e0,f,h,plusaug29,plusaug75,pluscut1,pluscut20,plusyz,r,trivial⟩
               ·exact FQ.f10 frk12 3 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
               ·rcases plusaug35 with plusaug35|plusaug35
                ·exact FQ.f20 frk31 23 ⟨B,C,E,a9,bad62,c2,d0,d1,d8,f,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
                ·exact FQ.f19 frk28 28 ⟨B,C,J,a9,bad62,c2,d0,d7,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut20,plusyz,trivial⟩
             ·exact FQ.f20 frk31 24 ⟨B,C,E,a7,b1,bad62,d0,d2,d5,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
             ·rcases pluscut25 with pluscut25|pluscut25
              ·exact FQ.f19 frk28 29 ⟨B,E,W,b1,bad62,c2,d0,d2,d5,d8,h,p,plusaug107,plusaug2,plusaug26,plusaug29,pluscut1,pluscut10,pluscut25,plusyz,trivial⟩
              ·rcases plusaug56 with plusaug56|plusaug56
               ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
                ·rcases f with f|f|f
                 ·exact FQ.f9 frk11 12 ⟨a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20,trivial⟩
                 ·exact FQ.f10 frk12 4 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
                 ·exact FQ.f21 frk34 5 ⟨B,C,J,a5,a9,bad62,d0,d7,f,plusadv12,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
                ·exact FQ.f6 frk7 5 ⟨C,a7,plusadv14,plusaug104,plusaug26,plusaug33,plusaug56,trivial⟩
                ·rcases f with f|f|f
                 ·exact FQ.f12 frk14 9 ⟨W,a7,c2,d0,d2,d8,f,plusadv14,plusaug104,plusaug56,pluscut10,pluscut20,trivial⟩
                 ·exact FQ.f11 frk13 12 ⟨W,a7,c2,d0,d8,f,plusadv14,plusaug107,plusaug56,pluscut20,trivial⟩
                 ·rcases pluscut15 with pluscut15|pluscut15
                  ·exact FQ.f12 frk14 10 ⟨Q,W,a7,c2,d0,d8,f,plusadv14,plusaug56,pluscut15,pluscut20,trivial⟩
                  ·exact FQ.f19 frk28 30 ⟨C,J,W,rowX63,bad62,c2,d0,d7,d8,f,plusadv12,plusaug2,plusaug26,plusaug29,plusaug33,plusaug56,pluscut15,pluscut20,plusyz,t,trivial⟩
                ·rcases f with f|f|f
                 ·exact FQ.f9 frk11 13 ⟨a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20,trivial⟩
                 ·exact FQ.f10 frk12 5 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
                 ·exact FQ.f21 frk34 6 ⟨B,C,J,a5,a9,bad62,d0,d7,f,plusadv12,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f21 frk34 7 ⟨B,C,E,a5,b1,bad62,d0,d7,d8,h,plusadv12,plusaug18,plusaug2,plusaug29,plusaug33,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
             ·rcases plusaug35 with plusaug35|plusaug35
              ·exact FQ.f19 frk28 31 ⟨B,C,E,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug2,plusaug29,plusaug33,plusaug35,pluscut1,pluscut10,plusyz,trivial⟩
              ·rcases plusparK with plusparK|plusparK
               ·exact FQ.f7 frk8 21 ⟨B,E,d8,plusaug104,plusaug26,pluscut1,plusparK,r,trivial⟩
               ·rcases plusintI with plusintI|plusintI
                ·exact FQ.f18 frk26 10 ⟨J,W,a5,a7,b1,bad62,d0,d1,d2,d8,plusadv12,plusaug104,plusaug107,plusaug2,plusaug35,pluscut10,plusintI,plusyz,r,trivial⟩
                ·rcases plusaug75 with plusaug75|plusaug75
                 ·exact FQ.f9 frk11 14 ⟨W,a5,a7,plusadv12,plusaug107,plusaug2,plusaug75,plusintI,plusparK,plusyz,trivial⟩
                 ·rcases pluscut25 with pluscut25|pluscut25
                  ·exact FQ.f20 frk31 25 ⟨B,E,W,a7,b1,bad62,c2,d0,d2,d8,e0,h,plusadv12,plusaug107,plusaug35,plusaug75,pluscut1,pluscut10,pluscut25,plusintI,plusyz,trivial⟩
                  ·rcases plusaug56 with plusaug56|plusaug56
                   ·rcases pluscut15 with pluscut15|pluscut15
                    ·rcases f with f|f|f
                     ·exact FQ.f19 frk28 32 ⟨B,C,E,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug33,plusaug35,plusaug56,plusaug75,pluscut1,pluscut20,plusintI,plusyz,trivial⟩
                     ·exact FQ.f21 frk34 8 ⟨B,C,W,a7,a9,bad62,c2,d0,e0,f,p,plusadv12,plusaug104,plusaug26,plusaug33,plusaug35,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
                     ·exact FQ.f20 frk31 26 ⟨B,C,Q,rowX63,a7,a9,bad62,c2,d0,e0,f,h,plusadv12,plusaug26,plusaug33,plusaug35,plusaug75,pluscut1,pluscut15,pluscut20,plusyz,trivial⟩
                    ·exact FQ.f20 frk31 27 ⟨C,J,rowX63,a5,a7,b1,bad62,c2,d0,e0,plusadv12,plusaug107,plusaug26,plusaug33,plusaug35,plusaug56,plusaug75,pluscut15,pluscut20,plusyz,t,trivial⟩
                   ·exact FQ.f20 frk31 28 ⟨B,C,E,a5,a7,b1,bad62,d0,d8,h,plusadv12,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,plusaug56,pluscut1,pluscut25,plusyz,trivial⟩
            ·exact FQ.f2 frk3 6 ⟨a5,plusaug107,plusaug2,trivial⟩
           ·rcases pluscut25 with pluscut25|pluscut25
            ·exact FQ.f20 frk31 29 ⟨B,C,E,W,a5,a7,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug26,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,trivial⟩
            ·exact FQ.f21 frk34 9 ⟨B,C,E,W,a5,a7,bad62,d0,d8,d9,e1,h,j,plusaug107,plusaug18,plusaug29,plusaug33,pluscut1,pluscut10,pluscut25,plusyz,r,trivial⟩
        ·rcases pluscut25 with pluscut25|pluscut25
         ·rcases f with f|f|f
          ·exact FQ.f17 frk23 16 ⟨B,E,bad62,c2,c4,d0,d8,f,h,old62,p,plusaug29,pluscut1,pluscut25,plusyz,r,y,trivial⟩
          ·exact FQ.f18 frk26 11 ⟨B,E,bad62,c2,c4,d0,f,h,j,p,plusaug29,pluscut0,pluscut1,pluscut25,plusyz,r,t,y,trivial⟩
          ·exact FQ.f20 frk31 30 ⟨B,C,E,W,a7,bad62,c2,c4,d0,d8,e0,f,h,p,plusaug26,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,r,trivial⟩
         ·exact FQ.f3 frk4 18 ⟨plusaug107,pluscut20,pluscut25,trivial⟩
       ·rcases pluscut25 with pluscut25|pluscut25
        ·rcases f with f|f|f
         ·exact FQ.f19 frk28 33 ⟨B,C,E,bad62,c2,c4,d0,d8,f,h,old62,p,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,w,y,trivial⟩
         ·exact FQ.f18 frk26 12 ⟨B,E,bad62,c2,c4,d0,f,h,j,p,plusaug29,pluscut0,pluscut1,pluscut25,plusyz,r,t,y,trivial⟩
         ·exact FQ.f19 frk28 34 ⟨B,C,E,W,bad62,c2,c4,d0,d5,d8,f,h,old62,p,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,y,trivial⟩
        ·rcases a5 with a5|a5
         ·rcases pluscut10 with pluscut10|pluscut10
          ·rcases plusaug35 with plusaug35|plusaug35
           ·exact FQ.f19 frk28 35 ⟨B,C,E,b1,bad62,d0,d2,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
           ·rcases rowX63 with rowX63|rowX63
            ·exact FQ.f19 frk29 0 ⟨B,C,E,rowX63,a5,bad62,d0,d2,d5,e0,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
            ·rcases f with f|f|f
             ·exact FQ.f20 frk31 31 ⟨B,C,E,a9,bad62,c2,d0,d2,d8,f,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,pluscut20,plusyz,t,trivial⟩
             ·exact FQ.f10 frk12 6 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
             ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
              ·exact FQ.f20 frk31 32 ⟨B,C,E,rowX63,a9,bad62,d0,d2,d7,f,j,plusadv14,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f19 frk29 1 ⟨B,C,E,a9,bad62,d0,d2,d8,f,j,plusadv14,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f19 frk29 2 ⟨B,C,E,W,a7,a9,bad62,c2,d0,d8,f,h,j,plusadv14,plusaug29,plusaug33,plusaug35,pluscut1,pluscut20,plusyz,trivial⟩
              ·exact FQ.f20 frk31 33 ⟨B,C,E,rowX63,a9,bad62,d0,d2,d7,f,j,plusadv14,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
          ·exact FQ.f19 frk29 3 ⟨B,C,E,W,a5,b1,bad62,d0,d1,d8,e1,j,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
         ·rcases rowX63 with rowX63|rowX63
          ·exact FQ.f20 frk31 34 ⟨B,C,E,W,rowX63,a5,bad62,d0,d8,e0,plusaug104,plusaug18,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,pluscut25,plusyz,t,w,trivial⟩
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f20 frk31 35 ⟨B,C,E,a5,b1,bad62,d0,d5,d8,j,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases f with f|f|f
              ·exact FQ.f9 frk11 15 ⟨a9,c2,d0,d2,f,plusaug104,plusaug56,pluscut10,pluscut20,trivial⟩
              ·exact FQ.f10 frk12 7 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·exact FQ.f21 frk34 10 ⟨B,C,E,rowX63,a5,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f20 frk32 0 ⟨B,C,E,a5,a9,bad62,d0,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f20 frk32 1 ⟨C,J,rowX63,bad62,c2,d0,d2,d7,f,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,pluscut20,plusyz,t,trivial⟩
               ·exact FQ.f20 frk32 2 ⟨B,C,E,W,rowX63,a7,bad62,c2,d0,f,j,plusadv12,plusaug104,plusaug33,plusaug35,plusaug56,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
             ·exact FQ.f20 frk32 3 ⟨B,C,E,a5,b1,bad62,d0,d8,h,j,plusaug18,plusaug29,plusaug33,plusaug35,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
           ·exact FQ.f21 frk34 11 ⟨B,C,E,W,a5,bad62,c4,d9,e1,j,plusaug104,plusaug18,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,pluscut20,pluscut25,plusyz,t,w,trivial⟩
   ·rcases plusaug104 with plusaug104|plusaug104
    ·rcases plusparK with plusparK|plusparK
     ·rcases pluscut10 with pluscut10|pluscut10
      ·rcases c4 with c4|c4
       ·rcases plusaug55 with plusaug55|plusaug55
        ·exact FQ.f7 frk8 22 ⟨G,c4,j,plusaug26,plusaug55,plusparK,w,y,trivial⟩
        ·rcases pluscut1 with pluscut1|pluscut1
         ·exact FQ.f18 frk26 13 ⟨J,L,b1,bad62,c4,d0,d2,d3,d8,j,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,t,w,trivial⟩
         ·exact FQ.f7 frk8 23 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusaug55 with plusaug55|plusaug55
         ·exact FQ.f5 frk6 12 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
         ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
          ·exact FQ.f1 frk1 10 ⟨plusaug29,plusboost62,trivial⟩
          ·rcases pluscut1 with pluscut1|pluscut1
           ·exact FQ.f18 frk26 14 ⟨J,L,b1,bad62,d0,d2,d3,d8,j,plusaug104,plusaug26,plusboost62,pluscut0,pluscut1,pluscut10,plusyz,t,w,trivial⟩
           ·exact FQ.f7 frk8 24 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
          ·exact FQ.f1 frk1 11 ⟨plusboost62,plusparA,trivial⟩
          ·exact FQ.f3 frk4 19 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
        ·rcases pluscut1 with pluscut1|pluscut1
         ·exact FQ.f18 frk26 15 ⟨J,L,b1,bad62,d0,d2,d3,j,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusparA,plusyz,t,w,trivial⟩
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·exact FQ.f9 frk11 16 ⟨B,E,a7,d3,d4,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
          ·exact FQ.f9 frk11 17 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
          ·exact FQ.f9 frk11 18 ⟨B,E,a7,d4,plusaug26,plusaug33,pluscut1,plusparA,plusparK,w,trivial⟩
        ·rcases pluscut16 with pluscut16|pluscut16
         ·exact FQ.f15 frk17 27 ⟨G,J,bad62,c4,d0,d1,j,plusaug104,plusaug26,plusaug29,pluscut0,pluscut16,plusparA,plusparK,t,w,trivial⟩
         ·exact FQ.f12 frk14 11 ⟨J,bad62,c4,d0,d3,d8,j,plusaug26,plusaug29,pluscut16,plusparA,u,w,trivial⟩
      ·rcases pluscut1 with pluscut1|pluscut1
       ·rcases c4 with c4|c4
        ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
         ·exact FQ.f1 frk1 12 ⟨plusaug29,plusboost62,trivial⟩
         ·exact FQ.f16 frk20 8 ⟨J,L,bad62,c4,d0,d3,d5,d8,j,plusaug104,plusaug26,plusboost62,pluscut0,pluscut1,plusyz,t,w,trivial⟩
         ·exact FQ.f4 frk5 15 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
         ·exact FQ.f3 frk4 20 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
        ·exact FQ.f18 frk26 16 ⟨J,L,bad62,c4,d0,d3,d5,e0,e1,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,t,w,trivial⟩
       ·exact FQ.f12 frk14 12 ⟨B,E,d3,e1,j,plusaug104,pluscut1,pluscut10,plusparK,w,y,trivial⟩
     ·rcases pluscut10 with pluscut10|pluscut10
      ·rcases a2 with a2|a2
       ·rcases c4 with c4|c4
        ·exact FQ.f17 frk23 17 ⟨J,L,a2,b1,bad62,c4,d0,d2,d8,j,plusaug29,pluscut0,pluscut10,plusparK,plusyz,t,y,trivial⟩
        ·rcases plusintI with plusintI|plusintI
         ·rcases plusaug55 with plusaug55|plusaug55
          ·exact FQ.f16 frk20 9 ⟨G,J,L,a2,b1,bad62,c4,d0,j,plusaug29,plusaug55,pluscut0,plusintI,plusyz,r,t,w,trivial⟩
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·rcases pluscut12 with pluscut12|pluscut12
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk1 13 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f15 frk17 28 ⟨J,L,a2,bad62,c4,d0,d1,d9,plusaug104,plusboost62,pluscut0,pluscut12,plusintI,plusparA,plusyz,t,trivial⟩
             ·exact FQ.f1 frk1 14 ⟨plusboost62,plusparA,trivial⟩
             ·exact FQ.f10 frk12 8 ⟨J,L,a2,d3,plusaug104,plusboost62,pluscut0,pluscut12,plusintI,plusparA,t,trivial⟩
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk1 15 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f11 frk13 13 ⟨J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u,trivial⟩
             ·exact FQ.f1 frk1 16 ⟨plusboost62,plusparA,trivial⟩
             ·exact FQ.f12 frk14 13 ⟨J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz,trivial⟩
           ·exact FQ.f16 frk20 10 ⟨J,b1,bad62,d0,d2,j,plusaug104,plusaug29,plusaug55,pluscut0,pluscut10,plusparA,plusparK,plusyz,r,t,trivial⟩
           ·exact FQ.f15 frk17 29 ⟨J,L,a2,bad62,d0,d1,d8,d9,j,plusaug104,plusaug29,pluscut0,plusintI,plusparA,t,u,trivial⟩
         ·rcases f with f|f|f
          ·exact FQ.f15 frk17 30 ⟨J,L,a2,bad62,c4,d0,d8,f,j,plusaug104,plusaug29,pluscut0,plusintI,plusparK,plusyz,t,trivial⟩
          ·exact FQ.f16 frk20 11 ⟨J,L,a2,bad62,c4,d0,d8,f,j,p,plusaug104,plusaug29,pluscut0,plusintI,plusparK,plusyz,t,trivial⟩
          ·exact FQ.f17 frk23 18 ⟨J,L,a2,a9,bad62,d0,d8,f,j,plusaug104,plusaug18,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
       ·exact FQ.f1 frk1 17 ⟨a2,pluscut20,trivial⟩
      ·exact FQ.f16 frk20 12 ⟨J,b1,bad62,d0,d8,d9,e1,j,plusaug104,plusaug29,pluscut0,pluscut10,plusparK,plusyz,t,y,trivial⟩
    ·rcases c4 with c4|c4
     ·rcases a2 with a2|a2
      ·rcases pluscut25 with pluscut25|pluscut25
       ·rcases plusaug57 with plusaug57|plusaug57
        ·rcases f with f|f|f
         ·exact FQ.f10 frk12 9 ⟨c2,c4,d0,f,j,p,plusaug26,plusaug57,pluscut25,y,trivial⟩
         ·exact FQ.f10 frk12 10 ⟨c2,c4,d0,d9,f,j,p,plusaug26,pluscut25,y,trivial⟩
         ·exact FQ.f17 frk23 19 ⟨J,L,a2,bad62,c2,d0,d8,f,h,j,p,plusaug14,plusaug26,plusaug29,pluscut20,pluscut25,plusyz,r,trivial⟩
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases pluscut19 with pluscut19|pluscut19
          ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
           ·exact FQ.f1 frk1 18 ⟨plusaug29,plusboost62,trivial⟩
           ·exact FQ.f16 frk20 13 ⟨J,L,Q,bad62,c4,d0,d3,d5,d8,h,j,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w,trivial⟩
           ·exact FQ.f4 frk5 16 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
           ·exact FQ.f16 frk20 14 ⟨J,L,Q,bad62,c4,d0,d3,d5,d8,h,j,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,trivial⟩
          ·rcases f with f|f|f
           ·exact FQ.f15 frk17 31 ⟨B,E,Q,bad62,c4,d0,d8,f,h,j,plusaug29,plusaug57,pluscut15,pluscut19,plusyz,y,trivial⟩
           ·exact FQ.f3 frk4 21 ⟨d9,f,p,plusaug57,trivial⟩
           ·exact FQ.f7 frk8 25 ⟨Q,d9,f,p,plusaug57,pluscut15,pluscut20,pluscut25,trivial⟩
         ·rcases pluscut1 with pluscut1|pluscut1
          ·rcases pluscut16 with pluscut16|pluscut16
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·exact FQ.f9 frk11 19 ⟨C,c4,j,plusaug26,plusaug33,pluscut15,pluscut16,t,y,trivial⟩
            ·rcases plusaug35 with plusaug35|plusaug35
             ·exact FQ.f8 frk10 6 ⟨C,a7,plusaug26,plusaug33,plusaug35,pluscut15,pluscut16,t,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f17 frk23 20 ⟨C,J,a7,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,pluscut16,plusyz,r,t,trivial⟩
              ·exact FQ.f3 frk4 22 ⟨d9,f,p,plusaug57,trivial⟩
              ·exact FQ.f20 frk32 4 ⟨C,J,L,a7,bad62,c4,d8,d9,f,h,j,p,plusaug18,plusaug26,plusaug33,plusaug35,pluscut1,pluscut20,pluscut25,plusyz,r,trivial⟩
            ·exact FQ.f16 frk20 15 ⟨C,J,b1,bad62,d0,d8,j,plusaug14,plusaug26,plusaug29,plusaug33,pluscut15,pluscut16,plusyz,t,w,trivial⟩
           ·rcases plusparK with plusparK|plusparK
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk1 19 ⟨plusaug29,plusboost62,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f15 frk17 32 ⟨J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
              ·exact FQ.f3 frk4 23 ⟨d9,f,p,plusaug57,trivial⟩
              ·exact FQ.f7 frk8 26 ⟨d9,f,p,plusaug26,pluscut20,pluscut25,plusparK,r,trivial⟩
             ·exact FQ.f4 frk5 17 ⟨c4,j,plusaug26,plusboost62,y,trivial⟩
             ·exact FQ.f3 frk4 24 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
            ·rcases f with f|f|f
             ·exact FQ.f11 frk13 14 ⟨J,bad62,c4,d0,d8,f,j,plusaug29,pluscut16,plusparK,plusyz,y,trivial⟩
             ·exact FQ.f3 frk4 25 ⟨d9,f,p,plusaug57,trivial⟩
             ·exact FQ.f17 frk23 21 ⟨J,L,bad62,d0,d8,d9,f,j,p,plusaug18,plusaug26,plusaug29,pluscut1,pluscut16,pluscut20,pluscut25,plusyz,r,trivial⟩
          ·exact FQ.f14 frk16 21 ⟨B,E,b1,bad62,d0,d8,h,j,plusaug14,plusaug26,plusaug29,plusaug57,pluscut1,plusyz,r,trivial⟩
       ·rcases a5 with a5|a5
        ·exact FQ.f16 frk20 16 ⟨G,J,W,a5,bad62,c4,d1,d8,d9,j,plusaug104,plusaug18,plusaug26,plusaug29,pluscut20,plusyz,r,trivial⟩
        ·rcases plusaug55 with plusaug55|plusaug55
         ·exact FQ.f9 frk11 20 ⟨J,L,a2,c4,j,plusaug104,plusaug26,plusaug55,r,y,trivial⟩
         ·rcases plusparK with plusparK|plusparK
          ·exact FQ.f17 frk23 22 ⟨J,a5,bad62,c4,d8,d9,j,plusaug104,plusaug18,plusaug26,plusaug29,pluscut0,pluscut25,plusparK,plusyz,r,t,trivial⟩
          ·rcases pluscut15 with pluscut15|pluscut15
           ·exact FQ.f17 frk23 23 ⟨J,Q,a5,bad62,c4,d8,d9,h,j,plusaug18,plusaug29,plusaug55,pluscut15,pluscut25,plusparK,plusyz,y,trivial⟩
           ·exact FQ.f17 frk23 24 ⟨J,a5,bad62,c4,d8,d9,j,plusaug18,plusaug26,plusaug29,plusaug55,pluscut15,pluscut25,plusparK,plusyz,r,t,trivial⟩
      ·exact FQ.f1 frk1 20 ⟨a2,pluscut20,trivial⟩
     ·rcases pluscut1 with pluscut1|pluscut1
      ·rcases plusparK with plusparK|plusparK
       ·rcases plusaug57 with plusaug57|plusaug57
        ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
         ·exact FQ.f5 frk6 13 ⟨a7,plusaug104,plusaug2,plusaug57,plusparK,r,trivial⟩
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·exact FQ.f7 frk8 27 ⟨J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w,trivial⟩
          ·rcases pluscut19 with pluscut19|pluscut19
           ·exact FQ.f15 frk17 33 ⟨J,L,b1,bad62,d0,d3,d5,h,plusaug2,plusaug26,plusaug29,plusaug57,pluscut19,plusyz,r,w,trivial⟩
           ·exact FQ.f7 frk8 28 ⟨B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r,trivial⟩
          ·exact FQ.f14 frk16 22 ⟨J,L,bad62,c4,d0,d1,d3,plusaug2,plusaug26,plusaug29,plusaug57,pluscut1,plusparA,u,w,trivial⟩
         ·rcases plusaug107 with plusaug107|plusaug107
          ·rcases a5 with a5|a5
           ·exact FQ.f1 frk1 21 ⟨a5,plusaug2,trivial⟩
           ·exact FQ.f2 frk3 7 ⟨a5,plusaug107,plusaug2,trivial⟩
          ·rcases a5 with a5|a5
           ·exact FQ.f2 frk3 8 ⟨a5,p,plusaug107,trivial⟩
           ·rcases pluscut25 with pluscut25|pluscut25
            ·rcases pluscut19 with pluscut19|pluscut19
             ·exact FQ.f15 frk17 34 ⟨J,L,b1,bad62,d0,d3,d5,h,j,plusaug26,plusaug29,plusaug57,pluscut19,plusyz,r,w,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f14 frk16 23 ⟨B,E,c2,c4,d0,f,p,plusaug104,plusaug57,pluscut19,pluscut25,plusparK,r,y,trivial⟩
              ·exact FQ.f14 frk16 24 ⟨B,E,c2,c4,d0,f,p,plusaug104,pluscut19,pluscut25,plusparK,r,y,trivial⟩
              ·exact FQ.f7 frk8 29 ⟨d9,f,p,plusaug26,pluscut20,pluscut25,plusparK,r,trivial⟩
            ·rcases pluscut10 with pluscut10|pluscut10
             ·rcases plusaug75 with plusaug75|plusaug75
              ·exact FQ.f12 frk14 14 ⟨J,L,d2,d3,j,plusaug104,plusaug26,plusaug57,plusaug75,pluscut1,pluscut10,w,trivial⟩
              ·rcases plusparA with plusparA|plusparA|plusparA
               ·exact FQ.f7 frk8 30 ⟨J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w,trivial⟩
               ·rcases pluscut19 with pluscut19|pluscut19
                ·exact FQ.f18 frk26 17 ⟨J,L,a5,b1,bad62,d0,d3,h,j,plusaug18,plusaug26,plusaug29,plusaug57,pluscut19,pluscut25,plusyz,r,w,trivial⟩
                ·exact FQ.f7 frk8 31 ⟨B,E,plusaug104,plusaug26,pluscut19,plusparA,plusparK,r,trivial⟩
               ·exact FQ.f14 frk16 25 ⟨J,L,bad62,d0,d1,d3,j,plusaug26,plusaug29,plusaug57,plusaug75,pluscut1,plusparA,u,w,trivial⟩
             ·exact FQ.f18 frk26 18 ⟨J,L,a5,bad62,d9,e1,h,j,plusaug18,plusaug26,plusaug29,plusaug57,pluscut1,pluscut10,pluscut25,plusparK,plusyz,r,trivial⟩
        ·rcases pluscut19 with pluscut19|pluscut19
         ·rcases f with f|f|f
          ·rcases pluscut15 with pluscut15|pluscut15
           ·exact FQ.f16 frk20 17 ⟨J,L,Q,bad62,c4,d0,d3,d8,f,h,j,plusaug26,plusaug29,pluscut15,pluscut19,plusyz,w,trivial⟩
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·exact FQ.f1 frk1 22 ⟨plusaug29,plusboost62,trivial⟩
            ·exact FQ.f15 frk17 35 ⟨J,bad62,c4,d0,d3,d8,f,j,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
            ·exact FQ.f15 frk18 0 ⟨J,bad62,c4,d0,d3,f,j,plusaug26,plusaug29,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
            ·exact FQ.f3 frk4 26 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
          ·exact FQ.f3 frk4 27 ⟨d9,f,p,plusaug57,trivial⟩
          ·exact FQ.f17 frk23 25 ⟨J,L,a9,bad62,d0,d3,d8,f,h,j,plusaug18,plusaug26,plusaug29,pluscut19,pluscut20,plusyz,r,w,trivial⟩
         ·exact FQ.f7 frk8 32 ⟨B,E,d3,d8,plusaug57,pluscut19,plusparK,w,trivial⟩
       ·rcases plusintI with plusintI|plusintI
        ·rcases pluscut16 with pluscut16|pluscut16
         ·exact FQ.f14 frk16 26 ⟨J,L,b1,bad62,c4,d0,d8,h,j,plusaug29,pluscut1,pluscut16,plusintI,plusyz,r,trivial⟩
         ·rcases plusparA with plusparA|plusparA|plusparA
          ·rcases pluscut15 with pluscut15|pluscut15
           ·rcases pluscut12 with pluscut12|pluscut12
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk1 23 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f15 frk18 1 ⟨J,L,Q,bad62,c4,d0,d1,d9,h,plusboost62,pluscut1,pluscut12,pluscut15,plusintI,plusparA,plusyz,trivial⟩
             ·exact FQ.f1 frk1 24 ⟨plusboost62,plusparA,trivial⟩
             ·exact FQ.f10 frk12 11 ⟨J,L,Q,d3,h,plusboost62,pluscut1,pluscut12,pluscut15,plusintI,plusparA,trivial⟩
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk1 25 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f11 frk13 15 ⟨J,bad62,d0,d8,d9,j,plusboost62,pluscut12,plusparK,plusyz,u,trivial⟩
             ·exact FQ.f1 frk1 26 ⟨plusboost62,plusparA,trivial⟩
             ·exact FQ.f12 frk14 15 ⟨J,b1,bad62,d0,d3,d5,d8,j,plusaug29,plusboost62,pluscut12,plusintI,plusyz,trivial⟩
           ·exact FQ.f14 frk16 27 ⟨J,b1,bad62,c4,d0,d8,j,plusaug29,pluscut15,pluscut16,plusintI,plusyz,r,t,trivial⟩
          ·exact FQ.f14 frk16 28 ⟨J,b1,bad62,c4,d0,j,plusaug29,pluscut0,pluscut16,plusparA,plusparK,plusyz,r,t,trivial⟩
          ·exact FQ.f11 frk13 16 ⟨J,bad62,d0,d8,d9,j,plusaug29,pluscut16,plusparA,plusparK,u,trivial⟩
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases f with f|f|f
          ·exact FQ.f15 frk18 2 ⟨J,L,Q,bad62,c4,d0,d8,f,h,j,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz,trivial⟩
          ·exact FQ.f16 frk20 18 ⟨J,L,Q,bad62,c4,d0,d9,f,h,j,p,plusaug29,pluscut1,pluscut15,plusintI,plusparK,plusyz,trivial⟩
          ·exact FQ.f17 frk23 26 ⟨J,L,Q,a9,bad62,d0,d8,f,h,j,plusaug18,plusaug29,pluscut1,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
         ·rcases f with f|f|f
          ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
           ·exact FQ.f15 frk18 3 ⟨C,J,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f17 frk23 27 ⟨C,J,a7,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,plusaug35,pluscut15,plusintI,plusparK,plusyz,t,trivial⟩
            ·exact FQ.f17 frk23 28 ⟨C,J,a7,bad62,c4,d0,d8,f,j,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
           ·exact FQ.f16 frk20 19 ⟨C,J,bad62,c4,d0,d8,f,j,plusaug29,plusaug33,pluscut15,plusintI,plusparK,plusyz,t,w,trivial⟩
          ·exact FQ.f16 frk20 20 ⟨J,L,bad62,c4,d0,d9,f,j,p,plusaug26,plusaug29,pluscut1,pluscut15,plusparK,plusyz,r,t,trivial⟩
          ·exact FQ.f17 frk23 29 ⟨J,L,a9,bad62,d0,d8,f,h,j,plusaug18,plusaug26,plusaug29,pluscut1,pluscut15,pluscut20,plusyz,r,t,trivial⟩
      ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
       ·exact FQ.f16 frk20 21 ⟨B,C,E,b1,bad62,c4,d0,d8,j,plusaug104,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,plusyz,t,trivial⟩
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·rcases plusaug35 with plusaug35|plusaug35
         ·exact FQ.f18 frk26 19 ⟨B,C,E,b1,bad62,d0,d1,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t,trivial⟩
         ·rcases f with f|f|f
          ·exact FQ.f18 frk26 20 ⟨B,C,E,bad62,c4,d0,d7,f,j,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t,trivial⟩
          ·exact FQ.f19 frk29 4 ⟨B,C,J,bad62,c4,d0,d7,f,j,p,plusadv12,plusaug104,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t,trivial⟩
          ·exact FQ.f20 frk32 5 ⟨B,C,J,a9,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
        ·exact FQ.f18 frk26 21 ⟨B,C,E,a7,b1,bad62,d0,d1,d5,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,plusyz,t,trivial⟩
        ·rcases pluscut25 with pluscut25|pluscut25
         ·rcases f with f|f|f
          ·exact FQ.f20 frk32 6 ⟨B,C,E,bad62,c2,c4,d0,d5,d7,d8,f,h,p,plusadv12,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,y,trivial⟩
          ·exact FQ.f21 frk34 12 ⟨B,C,E,bad62,c2,c4,d0,d7,d9,f,h,p,plusadv12,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t,y,trivial⟩
          ·exact FQ.f19 frk29 5 ⟨C,J,W,bad62,c2,c4,d0,d7,d8,f,h,p,plusadv12,plusaug26,plusaug29,plusaug33,pluscut20,pluscut25,plusyz,y,trivial⟩
         ·rcases a5 with a5|a5
          ·rcases rowX63 with rowX63|rowX63
           ·exact FQ.f19 frk29 6 ⟨C,J,W,rowX63,a5,bad62,d0,d7,d9,e0,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f19 frk29 7 ⟨C,J,rowX63,a5,bad62,d0,d7,d8,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t,trivial⟩
            ·exact FQ.f20 frk32 7 ⟨C,J,rowX63,a5,bad62,d0,d7,d8,f,j,p,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t,trivial⟩
            ·exact FQ.f19 frk29 8 ⟨C,J,rowX63,a5,bad62,d0,d7,d8,f,h,j,plusadv12,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut20,plusyz,t,trivial⟩
          ·rcases plusaug56 with plusaug56|plusaug56
           ·rcases pluscut10 with pluscut10|pluscut10
            ·rcases a2 with a2|a2
             ·rcases f with f|f|f
              ·exact FQ.f20 frk32 8 ⟨C,J,L,a2,bad62,d0,d2,d7,f,j,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f21 frk34 13 ⟨C,J,L,a2,bad62,d0,d2,d7,f,j,p,plusadv12,plusaug104,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,plusyz,t,trivial⟩
              ·exact FQ.f20 frk32 9 ⟨C,J,L,a2,a9,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut20,plusyz,t,trivial⟩
             ·exact FQ.f1 frk1 27 ⟨a2,pluscut20,trivial⟩
            ·rcases a2 with a2|a2
             ·exact FQ.f22 frk36 0 ⟨C,J,L,a2,a5,bad62,c4,d0,d7,e1,h,plusadv12,plusaug18,plusaug26,plusaug29,plusaug33,plusaug56,pluscut0,pluscut10,pluscut25,plusyz,t,trivial⟩
             ·exact FQ.f1 frk1 28 ⟨a2,pluscut20,trivial⟩
           ·exact FQ.f21 frk34 14 ⟨B,C,E,a5,b1,bad62,d0,d7,d8,h,j,plusadv12,plusaug18,plusaug29,plusaug33,plusaug56,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
        ·rcases plusparK with plusparK|plusparK
         ·exact FQ.f7 frk8 33 ⟨B,E,d8,plusaug104,plusaug26,pluscut1,plusparK,r,trivial⟩
         ·rcases plusaug35 with plusaug35|plusaug35
          ·exact FQ.f17 frk23 30 ⟨B,C,E,a7,b1,bad62,c4,d0,d1,d8,j,plusadv12,plusaug104,plusaug29,plusaug33,plusaug35,pluscut1,plusyz,trivial⟩
          ·rcases plusintI with plusintI|plusintI
           ·exact FQ.f16 frk20 22 ⟨B,J,a7,bad62,c4,d0,d1,d8,j,plusadv12,plusaug104,plusaug35,pluscut1,plusintI,plusyz,r,u,trivial⟩
           ·rcases pluscut10 with pluscut10|pluscut10
            ·rcases a2 with a2|a2
             ·rcases rowX63 with rowX63|rowX63
              ·rcases c5 with c5|c5
               ·rcases plusaug56 with plusaug56|plusaug56
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·rcases f with f|f|f
                  ·exact FQ.f19 frk29 9 ⟨J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                  ·exact FQ.f20 frk32 10 ⟨J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                  ·exact FQ.f20 frk32 11 ⟨J,L,Q,a2,a7,bad62,c5,d0,d2,d9,f,h,j,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                 ·rcases f with f|f|f
                  ·exact FQ.f20 frk32 12 ⟨C,J,L,a2,a7,bad62,d0,d2,d8,f,j,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t,trivial⟩
                  ·exact FQ.f21 frk34 15 ⟨C,J,L,a2,a7,bad62,d0,d2,d8,f,j,p,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t,trivial⟩
                  ·exact FQ.f21 frk34 16 ⟨C,J,L,a2,a7,bad62,c5,d0,d2,d8,f,j,p,plusaug26,plusaug33,plusaug35,plusaug56,pluscut10,pluscut15,plusyz,r,t,trivial⟩
                ·exact FQ.f19 frk29 10 ⟨B,C,E,a7,b1,bad62,d0,d2,d8,h,j,plusadv12,plusaug26,plusaug33,plusaug35,plusaug56,pluscut1,pluscut10,plusyz,trivial⟩
               ·rcases a5 with a5|a5
                ·exact FQ.f19 frk29 11 ⟨C,J,W,rowX63,a5,a7,bad62,d0,d9,e0,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut20,plusparK,plusyz,t,trivial⟩
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·exact FQ.f20 frk32 13 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,c5,d0,h,plusadv12,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                 ·rcases f with f|f|f
                  ·exact FQ.f20 frk32 14 ⟨C,J,L,a2,a7,bad62,d0,d2,d8,f,j,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t,trivial⟩
                  ·exact FQ.f21 frk34 17 ⟨C,J,L,a2,a7,bad62,d0,d2,d8,f,j,p,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t,trivial⟩
                  ·exact FQ.f21 frk34 18 ⟨C,J,L,rowX63,a2,a7,bad62,d0,d2,d8,f,j,plusaug18,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,pluscut20,plusyz,r,t,trivial⟩
              ·rcases pluscut15 with pluscut15|pluscut15
               ·rcases plusaug107 with plusaug107|plusaug107
                ·rcases a5 with a5|a5
                 ·rcases f with f|f|f
                  ·exact FQ.f19 frk29 12 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                  ·exact FQ.f20 frk32 15 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                  ·exact FQ.f19 frk29 13 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                 ·rcases f with f|f|f
                  ·exact FQ.f20 frk32 16 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                  ·exact FQ.f20 frk32 17 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                  ·exact FQ.f20 frk32 18 ⟨J,L,Q,rowX63,a2,a5,a7,bad62,d0,d8,f,h,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
                ·rcases f with f|f|f
                 ·exact FQ.f19 frk29 14 ⟨J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                 ·exact FQ.f20 frk32 19 ⟨J,L,Q,a2,a7,bad62,d0,d2,d8,f,h,j,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                 ·exact FQ.f20 frk32 20 ⟨J,L,Q,a2,a7,bad62,d0,d8,f,h,j,p,plusadv12,plusaug107,plusaug18,plusaug35,pluscut15,pluscut20,plusintI,plusparK,plusyz,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f20 frk32 21 ⟨C,J,L,a2,a7,bad62,d0,d2,d8,f,j,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t,trivial⟩
                ·exact FQ.f21 frk34 19 ⟨C,J,L,a2,a7,bad62,d0,d2,d8,f,j,p,plusadv12,plusaug26,plusaug33,plusaug35,pluscut10,pluscut15,plusparK,plusyz,t,trivial⟩
                ·exact FQ.f20 frk32 22 ⟨C,J,L,rowX63,a2,a7,bad62,d0,d8,f,h,j,plusaug18,plusaug26,plusaug33,plusaug35,pluscut15,pluscut20,plusyz,r,t,trivial⟩
             ·exact FQ.f1 frk1 29 ⟨a2,pluscut20,trivial⟩
            ·rcases a2 with a2|a2
             ·rcases c5 with c5|c5
              ·rcases pluscut15 with pluscut15|pluscut15
               ·rcases f with f|f|f
                ·exact FQ.f19 frk29 15 ⟨J,L,Q,a2,a7,bad62,c4,d0,d8,e1,f,h,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                ·exact FQ.f20 frk32 23 ⟨J,L,Q,a2,a7,bad62,c4,d0,e1,f,h,p,plusadv12,plusaug35,pluscut10,pluscut15,plusintI,plusparK,plusyz,trivial⟩
                ·exact FQ.f21 frk34 20 ⟨C,J,L,Q,a2,a7,bad62,c4,d0,d9,e1,f,h,plusadv12,plusaug18,plusaug33,plusaug35,pluscut10,pluscut15,pluscut20,plusparK,plusyz,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f17 frk23 31 ⟨C,J,a7,bad62,c4,d0,d8,f,j,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
                ·exact FQ.f19 frk29 16 ⟨C,J,L,a2,a7,bad62,c4,d0,d8,f,j,p,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
                ·exact FQ.f21 frk34 21 ⟨C,J,L,a2,a7,bad62,c5,d0,d8,f,h,j,p,plusaug18,plusaug26,plusaug33,plusaug35,pluscut15,pluscut20,plusyz,r,t,trivial⟩
              ·rcases a5 with a5|a5
               ·exact FQ.f20 frk32 24 ⟨B,C,E,W,a5,a7,bad62,d0,d8,d9,e1,h,j,plusadv12,plusaug18,plusaug33,plusaug35,pluscut1,pluscut10,pluscut20,plusyz,trivial⟩
               ·exact FQ.f22 frk36 1 ⟨C,J,L,a2,a5,a7,bad62,c5,d0,d8,d9,e1,h,j,plusaug18,plusaug26,plusaug33,plusaug35,pluscut10,pluscut20,plusyz,r,t,trivial⟩
             ·exact FQ.f1 frk1 30 ⟨a2,pluscut20,trivial⟩
       ·rcases plusaug35 with plusaug35|plusaug35
        ·exact FQ.f17 frk23 32 ⟨B,C,E,b1,bad62,c4,d0,d5,d8,j,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,plusyz,t,trivial⟩
        ·rcases pluscut25 with pluscut25|pluscut25
         ·rcases f with f|f|f
          ·exact FQ.f19 frk29 17 ⟨B,C,E,bad62,c2,c4,d0,d5,d8,f,h,p,plusaug29,plusaug33,plusaug35,pluscut1,pluscut25,plusyz,y,trivial⟩
          ·exact FQ.f20 frk32 25 ⟨B,C,E,bad62,c2,c4,d0,f,p,plusaug104,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,y,trivial⟩
          ·exact FQ.f19 frk29 18 ⟨B,C,J,bad62,c2,c4,d0,d8,d9,f,h,p,plusaug26,plusaug33,plusaug35,pluscut1,pluscut20,pluscut25,plusyz,y,trivial⟩
         ·rcases a5 with a5|a5
          ·rcases rowX63 with rowX63|rowX63
           ·exact FQ.f19 frk29 19 ⟨B,C,J,rowX63,a5,bad62,d0,d9,e0,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f20 frk32 26 ⟨B,C,E,rowX63,a5,a7,bad62,d0,d8,f,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
            ·exact FQ.f21 frk34 22 ⟨B,C,rowX63,a5,a7,bad62,d0,d8,d9,f,p,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·exact FQ.f20 frk32 27 ⟨B,C,E,rowX63,a5,bad62,d0,d7,f,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
             ·exact FQ.f19 frk29 20 ⟨B,C,E,a9,bad62,d0,d8,f,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
             ·exact FQ.f20 frk32 28 ⟨B,C,J,rowX63,bad62,d0,d7,d8,f,j,plusadv12,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
             ·exact FQ.f20 frk32 29 ⟨B,C,E,rowX63,a5,a7,bad62,d0,d8,f,plusadv12,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
          ·rcases pluscut10 with pluscut10|pluscut10
           ·rcases f with f|f|f
            ·exact FQ.f19 frk29 21 ⟨B,C,J,bad62,d0,d2,d8,f,j,plusaug104,plusaug26,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
            ·exact FQ.f20 frk32 30 ⟨B,C,J,bad62,d0,d2,d8,f,j,p,plusaug104,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,plusyz,t,w,trivial⟩
            ·rcases c5 with c5|c5
             ·exact FQ.f19 frk29 22 ⟨C,J,bad62,c5,d0,d2,d8,d9,f,j,p,plusaug104,plusaug26,plusaug33,plusaug35,pluscut0,pluscut10,plusyz,t,w,trivial⟩
             ·rcases rowX63 with rowX63|rowX63
              ·exact FQ.f20 frk32 31 ⟨B,C,J,rowX63,a5,bad62,c5,d0,d8,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
              ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
               ·exact FQ.f20 frk32 32 ⟨B,C,J,rowX63,a7,bad62,d0,d8,f,j,plusaug104,plusaug18,plusaug2,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,w,trivial⟩
               ·exact FQ.f20 frk32 33 ⟨B,C,J,rowX63,a7,bad62,d0,d8,f,plusaug104,plusaug18,plusaug2,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut20,plusyz,t,w,trivial⟩
               ·rcases plusaug107 with plusaug107|plusaug107
                ·exact FQ.f2 frk3 9 ⟨a5,plusaug107,plusaug2,trivial⟩
                ·exact FQ.f20 frk32 34 ⟨B,C,J,bad62,c5,d0,d8,f,j,p,plusaug104,plusaug107,plusaug18,plusaug26,plusaug33,plusaug35,pluscut1,pluscut20,plusyz,t,w,trivial⟩
           ·exact FQ.f21 frk34 23 ⟨B,C,J,a5,bad62,c4,d0,d8,e1,plusaug104,plusaug18,plusaug26,plusaug33,plusaug35,pluscut0,pluscut1,pluscut10,pluscut25,plusyz,t,trivial⟩
  ·rcases pluscut1 with pluscut1|pluscut1
   ·rcases pluscut25 with pluscut25|pluscut25
    ·rcases pluscut19 with pluscut19|pluscut19
     ·rcases f with f|f|f
      ·rcases pluscut15 with pluscut15|pluscut15
       ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
        ·exact FQ.f1 frk1 31 ⟨plusaug29,plusboost62,trivial⟩
        ·exact FQ.f16 frk20 23 ⟨J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusboost62,pluscut15,pluscut19,plusyz,w,trivial⟩
        ·exact FQ.f16 frk20 24 ⟨J,L,Q,bad62,d0,d3,f,h,j,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,w,y,trivial⟩
        ·exact FQ.f16 frk20 25 ⟨J,L,Q,bad62,d0,d3,d8,f,h,j,plusaug14,plusaug26,plusaug29,plusboost62,pluscut15,pluscut19,plusyz,trivial⟩
       ·rcases plusparA with plusparA|plusparA|plusparA
        ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
         ·exact FQ.f1 frk1 32 ⟨plusaug29,plusboost62,trivial⟩
         ·exact FQ.f15 frk18 4 ⟨J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusboost62,pluscut15,plusyz,r,t,w,trivial⟩
         ·exact FQ.f1 frk1 33 ⟨plusboost62,plusparA,trivial⟩
         ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
          ·exact FQ.f16 frk20 26 ⟨C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
          ·exact FQ.f17 frk23 33 ⟨C,J,a7,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
          ·exact FQ.f16 frk20 27 ⟨C,J,bad62,d0,d3,d8,f,j,plusaug14,plusaug26,plusaug29,plusaug33,plusboost62,pluscut15,plusyz,t,trivial⟩
        ·exact FQ.f15 frk18 5 ⟨J,bad62,d0,d3,f,j,plusaug26,plusaug29,pluscut15,plusparA,plusyz,r,t,w,y,trivial⟩
        ·exact FQ.f14 frk16 29 ⟨J,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug29,pluscut15,plusparA,r,t,u,trivial⟩
      ·exact FQ.f17 frk23 34 ⟨J,L,bad62,d0,d3,d9,f,j,p,plusaug26,plusaug29,pluscut0,pluscut19,plusyz,r,t,w,y,trivial⟩
      ·exact FQ.f18 frk26 22 ⟨J,L,W.2,bad62,c2,d0,d3,d8,d9,f,h,j,p,plusaug26,plusaug29,pluscut19,pluscut25,plusyz,r,trivial⟩
     ·rcases c5 with c5|c5
      ·rcases plusparK with plusparK|plusparK
       ·exact FQ.f12 frk14 16 ⟨B,E,W.1,c5,p,plusaug14,plusaug26,pluscut0,pluscut19,plusparK,w,trivial⟩
       ·rcases c4 with c4|c4
        ·rcases pluscut15 with pluscut15|pluscut15
         ·rcases f with f|f|f
          ·exact FQ.f15 frk18 6 ⟨J,L,Q,bad62,c4,d0,d8,f,h,j,plusaug29,pluscut1,pluscut15,plusparK,plusyz,y,trivial⟩
          ·exact FQ.f10 frk12 12 ⟨c2,c4,d0,d9,f,j,p,plusaug26,pluscut25,y,trivial⟩
          ·exact FQ.f12 frk14 17 ⟨Q,c2,c4,c5,d0,d9,f,j,p,plusaug26,pluscut15,pluscut25,y,trivial⟩
         ·rcases plusaug35 with plusaug35|plusaug35
          ·exact FQ.f18 frk26 23 ⟨B,E,Q,W.1,bad62,c5,d0,d5,d8,h,j,p,plusaug29,plusaug35,pluscut15,pluscut19,plusyz,r,y,trivial⟩
          ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
           ·exact FQ.f19 frk29 23 ⟨B,C,W.1,bad62,c5,d0,d5,d8,j,p,plusaug14,plusaug26,plusaug29,plusaug33,plusaug35,pluscut15,pluscut19,plusparK,plusyz,t,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f17 frk23 35 ⟨C,J,a7,bad62,d0,d8,f,j,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,plusparK,plusyz,t,trivial⟩
            ·exact FQ.f19 frk29 24 ⟨C,J,L,a7,bad62,d0,d9,f,j,p,plusaug26,plusaug33,plusaug35,pluscut1,pluscut15,plusparK,plusyz,t,y,trivial⟩
            ·exact FQ.f18 frk26 24 ⟨C,J,L,W.2,a7,bad62,c4,d0,d8,d9,f,h,j,plusaug26,plusaug33,plusaug35,pluscut1,plusyz,r,trivial⟩
           ·exact FQ.f19 frk29 25 ⟨B,C,J,W.1,bad62,c5,d0,d5,d8,j,p,plusaug14,plusaug26,plusaug33,plusaug35,pluscut15,pluscut19,plusparK,plusyz,t,trivial⟩
        ·rcases plusaug35 with plusaug35|plusaug35
         ·exact FQ.f18 frk26 25 ⟨B,Q,W.1,b1,bad62,c4,c5,d0,d5,d8,h,p,plusaug29,plusaug35,pluscut0,pluscut19,plusparK,plusyz,y,trivial⟩
         ·rcases f with f|f|f
          ·exact FQ.f18 frk26 26 ⟨B,J,Q,W.1,bad62,c4,c5,d0,d8,e0,f,h,p,plusaug26,plusaug29,plusaug35,pluscut19,plusparK,plusyz,trivial⟩
          ·exact FQ.f19 frk29 26 ⟨B,Q,W.1,bad62,c2,c4,c5,d0,f,h,p,plusaug26,plusaug29,plusaug35,pluscut19,pluscut25,plusparK,plusyz,r,y,trivial⟩
          ·exact FQ.f18 frk26 27 ⟨B,J,Q,W.1,bad62,c4,c5,d0,d8,e0,f,h,p,plusaug26,plusaug29,plusaug35,pluscut19,plusyz,r,trivial⟩
      ·rcases a5 with a5|a5
       ·exact FQ.f18 frk26 28 ⟨B,J,W.2,a5,b1,bad62,c2,d0,d5,d8,h,j,p,plusaug26,plusaug29,pluscut19,pluscut25,plusyz,r,trivial⟩
       ·rcases plusaug107 with plusaug107|plusaug107
        ·exact FQ.f18 frk26 29 ⟨B,J,W.2,a5,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug26,plusaug29,pluscut19,pluscut25,plusyz,r,trivial⟩
        ·rcases pluscut15 with pluscut15|pluscut15
         ·exact FQ.f5 frk6 14 ⟨c5,plusaug107,pluscut15,trivial⟩
         ·rcases c4 with c4|c4
          ·rcases plusaug57 with plusaug57|plusaug57
           ·exact FQ.f9 frk11 21 ⟨J,L,c4,d3,j,plusaug26,plusaug57,pluscut1,w,y,trivial⟩
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·exact FQ.f19 frk29 27 ⟨B,C,E,W.2,a5,bad62,c4,c5,d0,d3,d5,d8,j,plusaug29,plusaug33,plusaug57,pluscut19,plusyz,t,y,trivial⟩
            ·exact FQ.f20 frk32 35 ⟨B,C,E,W.2,a5,a7,bad62,c4,c5,d0,d5,d8,j,plusaug29,plusaug33,plusaug57,pluscut19,plusyz,r,t,y,trivial⟩
            ·exact FQ.f19 frk29 28 ⟨B,C,E,W.2,a5,b1,bad62,c4,c5,d0,d5,d8,j,plusaug29,plusaug33,plusaug57,pluscut19,plusyz,t,y,trivial⟩
          ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
           ·rcases f with f|f|f
            ·exact FQ.f19 frk29 29 ⟨B,C,E,bad62,c2,c4,d0,d8,e0,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,trivial⟩
            ·exact FQ.f19 frk29 30 ⟨B,C,E,bad62,c2,c4,d0,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y,trivial⟩
            ·exact FQ.f20 frk33 0 ⟨B,C,E,W.2,bad62,c2,c4,d0,d3,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f21 frk34 24 ⟨B,C,E,W.2,a7,bad62,c2,c4,c5,d0,d8,e0,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,trivial⟩
            ·exact FQ.f21 frk34 25 ⟨B,C,E,W.2,a7,bad62,c2,c4,c5,d0,f,p,plusaug26,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y,trivial⟩
            ·exact FQ.f21 frk34 26 ⟨C,J,L,W.2,a7,bad62,c2,c5,d0,d8,f,h,j,p,plusaug26,plusaug29,plusaug33,pluscut1,pluscut25,plusyz,r,t,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f20 frk33 1 ⟨B,C,E,bad62,c2,c4,d0,d8,e0,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,w,trivial⟩
            ·exact FQ.f20 frk33 2 ⟨B,C,E,W.2,bad62,c2,c4,c5,d0,f,p,plusaug26,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y,trivial⟩
            ·exact FQ.f20 frk33 3 ⟨B,C,E,W.2,bad62,c2,c4,c5,d0,d9,f,p,plusaug29,plusaug33,pluscut15,pluscut19,pluscut25,plusyz,r,t,y,trivial⟩
    ·rcases a5 with a5|a5
     ·rcases plusaug75 with plusaug75|plusaug75
      ·exact FQ.f10 frk12 13 ⟨J,L,W.2,a5,d3,j,plusaug75,pluscut1,w,trivial⟩
      ·rcases pluscut20 with pluscut20|pluscut20
       ·rcases pluscut10 with pluscut10|pluscut10
        ·rcases plusaug104 with plusaug104|plusaug104
         ·rcases f with f|f|f
          ·exact FQ.f17 frk24 0 ⟨J,W.2,a9,bad62,c2,d0,d3,d8,e0,f,plusaug104,plusaug29,plusaug75,pluscut0,pluscut20,plusyz,t,w,trivial⟩
          ·exact FQ.f19 frk29 31 ⟨J,L,a9,bad62,c2,d0,d3,f,p,plusaug104,plusaug26,plusaug29,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,w,trivial⟩
          ·exact FQ.f18 frk26 30 ⟨J,L,a9,bad62,c2,d0,d3,f,plusaug104,plusaug26,plusaug29,plusaug75,pluscut0,pluscut1,pluscut20,plusyz,t,w,trivial⟩
         ·rcases plusaug35 with plusaug35|plusaug35
          ·rcases f with f|f|f
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·exact FQ.f1 frk1 34 ⟨plusaug29,plusboost62,trivial⟩
            ·exact FQ.f17 frk24 1 ⟨J,W.2,bad62,c2,d0,d2,d3,d8,e0,f,h,plusaug75,plusboost62,pluscut10,pluscut20,plusyz,r,w,trivial⟩
            ·exact FQ.f17 frk24 2 ⟨J,W.2,bad62,c2,d0,d2,d3,f,h,plusaug104,plusaug29,plusaug75,plusboost62,pluscut10,pluscut20,plusyz,r,w,trivial⟩
            ·exact FQ.f18 frk26 31 ⟨J,L,W.2,a9,bad62,c2,d0,d2,d3,d8,f,h,plusaug29,plusaug75,plusboost62,pluscut1,pluscut10,pluscut20,plusyz,trivial⟩
           ·exact FQ.f10 frk12 14 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·rcases plusaug57 with plusaug57|plusaug57
             ·exact FQ.f7 frk8 34 ⟨J,L,d3,plusaug26,plusaug57,pluscut1,plusparA,w,trivial⟩
             ·rcases pluscut15 with pluscut15|pluscut15
              ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
               ·exact FQ.f1 frk1 35 ⟨plusaug29,plusboost62,trivial⟩
               ·exact FQ.f17 frk24 3 ⟨J,Q,W.2,a9,bad62,c2,d0,d3,d8,f,h,plusaug57,plusaug75,plusboost62,pluscut15,pluscut20,plusyz,w,trivial⟩
               ·exact FQ.f1 frk2 0 ⟨plusboost62,plusparA,trivial⟩
               ·exact FQ.f17 frk24 4 ⟨J,Q,W.2,a9,bad62,c2,d0,d3,d8,f,h,plusaug29,plusaug57,plusaug75,plusboost62,pluscut15,pluscut20,plusyz,trivial⟩
              ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
               ·exact FQ.f18 frk26 32 ⟨J,W.1,a7,a9,bad62,d0,d2,d8,f,j,plusaug2,plusaug29,plusaug35,plusaug75,pluscut10,pluscut15,plusyz,r,t,trivial⟩
               ·exact FQ.f17 frk24 5 ⟨J,W.1,a9,bad62,d0,d2,d8,f,plusaug2,plusaug26,plusaug29,plusaug35,plusaug57,pluscut10,pluscut15,plusyz,r,t,trivial⟩
               ·exact FQ.f1 frk2 1 ⟨a5,plusaug2,trivial⟩
            ·rcases pluscut19 with pluscut19|pluscut19
             ·exact FQ.f16 frk20 28 ⟨J,L,W.2,a9,bad62,d0,d3,f,h,j,plusaug26,plusaug29,pluscut19,plusparA,plusyz,r,w,trivial⟩
             ·exact FQ.f18 frk26 33 ⟨B,E,W.1,a9,bad62,d0,d2,f,plusaug104,plusaug26,plusaug29,plusaug35,plusaug75,pluscut0,pluscut10,pluscut19,plusparA,plusyz,t,trivial⟩
            ·exact FQ.f16 frk20 29 ⟨J,L,W.1,a9,bad62,d0,d3,d8,f,h,plusaug26,plusaug29,plusaug75,pluscut1,plusparA,r,w,trivial⟩
          ·rcases plusaug56 with plusaug56|plusaug56
           ·exact FQ.f18 frk26 34 ⟨J,L,W.1,a9,b1,bad62,d0,d2,j,plusaug104,plusaug26,plusaug35,plusaug56,pluscut0,pluscut1,pluscut10,plusyz,r,t,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f18 frk26 35 ⟨J,L,W.2,bad62,c2,d0,d2,d3,d8,e0,f,h,plusaug35,plusaug75,pluscut1,pluscut10,pluscut20,plusyz,r,trivial⟩
            ·exact FQ.f10 frk12 15 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·rcases pluscut15 with pluscut15|pluscut15
              ·exact FQ.f17 frk24 6 ⟨J,Q,W.2,a9,bad62,c2,d0,d3,e0,f,h,plusaug35,plusaug75,pluscut15,pluscut20,plusparA,plusyz,w,trivial⟩
              ·exact FQ.f18 frk27 0 ⟨J,L,W.1,a9,bad62,d0,d2,d8,f,h,j,plusaug26,plusaug35,pluscut1,pluscut10,pluscut15,plusyz,r,t,trivial⟩
             ·exact FQ.f16 frk20 30 ⟨J,W.1,a9,bad62,d0,d2,d3,f,h,j,plusaug26,plusaug35,plusaug56,pluscut10,plusparA,plusyz,r,trivial⟩
             ·exact FQ.f17 frk24 7 ⟨J,L,W.1,a9,bad62,d0,d1,d2,d3,d8,f,h,plusaug26,plusaug35,plusaug75,pluscut1,pluscut10,plusparA,trivial⟩
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·exact FQ.f17 frk24 8 ⟨C,J,W.2,a5,bad62,d0,d3,d5,e1,h,j,plusaug26,plusaug29,plusaug33,plusaug75,pluscut10,plusyz,r,trivial⟩
         ·exact FQ.f18 frk27 1 ⟨C,J,W.2,a5,a7,bad62,d0,d1,d8,d9,e1,h,plusaug29,plusaug33,plusaug75,pluscut10,plusyz,r,u,trivial⟩
         ·exact FQ.f17 frk24 9 ⟨C,J,W.2,a5,bad62,d0,d3,d5,e1,h,j,plusaug26,plusaug29,plusaug33,plusaug75,pluscut10,plusyz,r,trivial⟩
       ·exact FQ.f17 frk24 10 ⟨J,L,W.1,a9,bad62,d0,d8,d9,h,j,plusaug18,plusaug26,plusaug29,pluscut1,pluscut20,plusyz,r,w,trivial⟩
     ·rcases pluscut20 with pluscut20|pluscut20
      ·rcases plusaug75 with plusaug75|plusaug75
       ·exact FQ.f12 frk14 18 ⟨J,L,W.2,a5,d3,j,plusaug75,pluscut1,pluscut20,pluscut25,w,trivial⟩
       ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
        ·exact FQ.f1 frk2 2 ⟨plusaug29,plusboost62,trivial⟩
        ·rcases plusintI with plusintI|plusintI
         ·exact FQ.f18 frk27 2 ⟨J,L,W.1,a5,a9,bad62,d0,d1,d8,h,plusaug18,plusaug75,plusboost62,pluscut1,pluscut25,plusintI,plusyz,r,w,trivial⟩
         ·rcases pluscut15 with pluscut15|pluscut15
          ·rcases f with f|f|f
           ·exact FQ.f10 frk12 16 ⟨W.2,a5,c2,d0,d3,f,pluscut20,pluscut25,plusintI,trivial⟩
           ·exact FQ.f18 frk27 3 ⟨J,W.2,a9,bad62,c2,d0,d3,e0,f,p,plusaug26,plusaug75,plusboost62,pluscut0,pluscut20,plusyz,r,t,w,trivial⟩
           ·rcases plusparA with plusparA|plusparA|plusparA
            ·exact FQ.f12 frk14 19 ⟨Q,W.2,a9,c2,d0,d3,e0,f,plusaug75,pluscut15,pluscut20,plusintI,plusparA,trivial⟩
            ·exact FQ.f17 frk24 11 ⟨J,L,W.1,a9,bad62,d0,f,h,plusaug26,plusaug75,plusboost62,pluscut0,pluscut1,plusparA,plusyz,r,t,w,trivial⟩
            ·exact FQ.f16 frk20 31 ⟨J,Q,W.1,a9,bad62,d0,d1,d3,d8,f,plusaug26,plusaug75,plusboost62,pluscut15,plusparA,r,w,trivial⟩
          ·exact FQ.f19 frk29 32 ⟨J,L,W.1,a5,a9,bad62,d0,d8,h,j,plusaug18,plusaug26,plusboost62,pluscut1,pluscut15,pluscut25,plusyz,r,t,w,trivial⟩
        ·rcases plusintI with plusintI|plusintI
         ·exact FQ.f19 frk29 33 ⟨J,L,W.1,a5,a9,bad62,d0,h,plusaug18,plusaug29,plusaug75,plusboost62,pluscut0,pluscut1,pluscut25,plusintI,plusyz,r,t,w,trivial⟩
         ·rcases pluscut15 with pluscut15|pluscut15
          ·rcases plusparA with plusparA|plusparA|plusparA
           ·exact FQ.f1 frk2 3 ⟨plusboost62,plusparA,trivial⟩
           ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
            ·exact FQ.f2 frk3 10 ⟨a7,plusaug2,plusintI,trivial⟩
            ·rcases plusaug56 with plusaug56|plusaug56
             ·exact FQ.f19 frk29 34 ⟨J,L,W.1,a5,a9,bad62,d0,plusaug18,plusaug2,plusaug26,plusaug29,plusaug56,plusaug75,pluscut0,pluscut1,pluscut25,plusyz,r,t,w,trivial⟩
             ·rcases pluscut19 with pluscut19|pluscut19
              ·exact FQ.f19 frk29 35 ⟨J,L,Q,W.1,a5,a9,bad62,d0,d3,h,plusaug18,plusaug2,plusaug26,plusaug29,pluscut15,pluscut19,pluscut25,plusparA,plusyz,w,trivial⟩
              ·exact FQ.f19 frk30 0 ⟨B,E,Q,W.1,a5,a9,bad62,d0,h,plusaug18,plusaug2,plusaug29,plusaug56,pluscut15,pluscut19,pluscut25,plusintI,plusparA,plusyz,w,trivial⟩
            ·exact FQ.f3 frk4 28 ⟨a5,plusaug2,pluscut20,pluscut25,trivial⟩
           ·exact FQ.f18 frk27 4 ⟨J,Q,W.1,a5,a9,bad62,d0,d1,d3,h,plusaug18,plusaug26,plusaug29,plusaug75,plusboost62,pluscut15,pluscut25,plusparA,w,trivial⟩
          ·exact FQ.f19 frk30 1 ⟨J,L,W.1,a5,a9,bad62,d0,h,j,plusaug18,plusaug26,plusaug29,plusboost62,pluscut1,pluscut15,pluscut25,plusyz,r,t,w,trivial⟩
        ·rcases plusparK with plusparK|plusparK
         ·exact FQ.f3 frk4 29 ⟨d3,plusaug26,plusboost62,plusparK,trivial⟩
         ·rcases pluscut16 with pluscut16|pluscut16
          ·rcases pluscut15 with pluscut15|pluscut15
           ·exact FQ.f19 frk30 2 ⟨J,L,Q,W.1,a5,a9,bad62,d0,h,plusaug18,plusaug29,plusaug75,plusboost62,pluscut1,pluscut15,pluscut16,pluscut25,plusparK,plusyz,trivial⟩
           ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
            ·exact FQ.f20 frk33 4 ⟨C,J,L,W.1,a5,a9,bad62,d0,j,plusaug18,plusaug26,plusaug29,plusaug33,plusboost62,pluscut1,pluscut15,pluscut16,pluscut25,plusparK,plusyz,t,trivial⟩
            ·exact FQ.f21 frk34 27 ⟨C,J,L,W.1,a5,a7,a9,bad62,d0,d8,h,j,plusaug18,plusaug26,plusaug29,plusaug33,plusboost62,pluscut1,pluscut15,pluscut25,plusyz,t,trivial⟩
            ·exact FQ.f20 frk33 5 ⟨C,J,L,W.1,a5,a9,bad62,d0,d8,j,plusaug18,plusaug26,plusaug29,plusaug33,plusboost62,pluscut1,pluscut15,pluscut16,pluscut25,plusyz,t,trivial⟩
          ·exact FQ.f16 frk20 32 ⟨J,W.1,a5,a9,bad62,d0,d3,d8,j,plusaug18,plusaug29,plusaug75,plusboost62,pluscut16,pluscut25,plusparK,plusyz,trivial⟩
      ·exact FQ.f17 frk24 12 ⟨J,L,W.1,a9,bad62,d0,d8,d9,h,j,plusaug18,plusaug26,plusaug29,pluscut1,pluscut20,plusyz,r,w,trivial⟩
   ·rcases pluscut20 with pluscut20|pluscut20
    ·rcases plusaug107 with plusaug107|plusaug107
     ·rcases a5 with a5|a5
      ·rcases pluscut10 with pluscut10|pluscut10
       ·rcases plusaug104 with plusaug104|plusaug104
        ·rcases c4 with c4|c4
         ·exact FQ.f4 frk5 18 ⟨V,a5,c4,d3,j,trivial⟩
         ·rcases rowX63 with rowX63|rowX63
          ·rcases plusintI with plusintI|plusintI
           ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
            ·exact FQ.f1 frk2 4 ⟨plusaug29,plusboost62,trivial⟩
            ·exact FQ.f15 frk18 7 ⟨B,J,W.1,rowX63,a5,b1,bad62,c4,d0,d1,d8,plusboost62,pluscut1,plusintI,plusyz,w,trivial⟩
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·exact FQ.f1 frk2 5 ⟨plusboost62,plusparA,trivial⟩
             ·exact FQ.f16 frk20 33 ⟨J,W.1,rowX63,b1,bad62,c4,d0,j,plusaug104,plusaug29,pluscut0,plusintI,plusparA,plusyz,r,t,w,trivial⟩
             ·exact FQ.f15 frk18 8 ⟨B,J,rowX63,a5,bad62,c2,c4,d0,d1,plusaug29,plusboost62,pluscut1,pluscut20,plusintI,plusparA,u,trivial⟩
            ·exact FQ.f16 frk20 34 ⟨G,J,W.1,rowX63,bad62,c4,d0,d3,d5,d8,plusaug104,plusaug29,plusboost62,pluscut0,plusintI,plusyz,t,trivial⟩
           ·rcases plusaug55 with plusaug55|plusaug55
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·exact FQ.f7 frk8 35 ⟨G,V,rowX63,a5,e0,plusaug26,plusaug55,plusparA,trivial⟩
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·exact FQ.f2 frk3 11 ⟨a7,plusaug2,plusintI,trivial⟩
              ·rcases plusparK with plusparK|plusparK
               ·exact FQ.f10 frk12 17 ⟨B,E,W.1,a9,plusaug2,plusaug26,pluscut1,plusparA,plusparK,w,y,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f18 frk27 5 ⟨J,W.2,bad62,c2,d0,d2,d3,f,plusaug2,plusaug29,pluscut0,pluscut10,pluscut20,plusintI,plusparA,plusparK,plusyz,t,y,trivial⟩
                ·exact FQ.f17 frk24 13 ⟨J,a9,bad62,c2,d0,f,p,plusaug104,plusaug2,plusaug29,pluscut0,pluscut20,plusintI,plusparA,plusparK,plusyz,t,y,trivial⟩
                ·exact FQ.f16 frk20 35 ⟨J,a9,bad62,c2,d0,f,plusaug104,plusaug2,plusaug29,pluscut0,pluscut20,plusintI,plusparA,plusparK,plusyz,t,y,trivial⟩
              ·exact FQ.f1 frk2 6 ⟨a5,plusaug2,trivial⟩
             ·exact FQ.f14 frk16 30 ⟨G,J,V,rowX63,a5,b1,bad62,c4,d0,d1,plusaug26,plusaug29,plusaug55,plusparA,w,trivial⟩
            ·exact FQ.f17 frk24 14 ⟨B,E,W.2,rowX63,a5,bad62,d0,d3,d5,e0,plusaug104,plusaug29,plusaug55,pluscut0,pluscut1,plusintI,plusyz,t,trivial⟩
          ·rcases plusparK with plusparK|plusparK
           ·rcases plusaug55 with plusaug55|plusaug55
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·exact FQ.f5 frk6 15 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
             ·exact FQ.f11 frk13 17 ⟨B,E,W.1,rowX63,a7,pluscut1,plusparA,plusparK,w,y,trivial⟩
             ·exact FQ.f17 frk24 15 ⟨G,J,rowX63,a5,a7,bad62,c4,d0,d1,plusaug104,plusaug26,plusaug29,plusaug55,pluscut0,plusparA,t,u,w,trivial⟩
            ·exact FQ.f7 frk9 0 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
           ·rcases plusintI with plusintI|plusintI
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk2 7 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f17 frk24 16 ⟨B,J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusboost62,pluscut0,pluscut1,pluscut20,plusintI,plusyz,t,trivial⟩
             ·rcases plusparA with plusparA|plusparA|plusparA
              ·exact FQ.f1 frk2 8 ⟨plusboost62,plusparA,trivial⟩
              ·exact FQ.f18 frk27 6 ⟨J,W.1,rowX63,a5,a7,b1,bad62,d0,d2,j,plusaug104,plusaug29,pluscut0,pluscut10,plusintI,plusparA,plusyz,r,t,trivial⟩
              ·exact FQ.f17 frk24 17 ⟨B,J,W.1,rowX63,a7,bad62,c2,c4,d0,d1,j,plusaug29,plusboost62,pluscut1,pluscut20,plusintI,plusparA,u,trivial⟩
             ·exact FQ.f16 frk21 0 ⟨G,J,W.1,a9,bad62,c4,d0,d3,d5,d8,plusaug104,plusaug29,plusboost62,pluscut0,plusintI,plusyz,t,trivial⟩
            ·rcases f with f|f|f
             ·exact FQ.f9 frk11 22 ⟨W.2,a5,c2,d0,d3,f,pluscut20,plusintI,trivial⟩
             ·exact FQ.f19 frk30 3 ⟨G,J,V,rowX63,a5,a7,bad62,c2,c4,d0,f,plusaug104,plusaug107,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
             ·exact FQ.f18 frk27 7 ⟨G,J,V,rowX63,a5,a7,bad62,c2,c4,d0,f,plusaug104,plusaug29,pluscut0,pluscut20,plusintI,plusparK,plusyz,t,trivial⟩
        ·rcases plusaug75 with plusaug75|plusaug75
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f10 frk12 18 ⟨W.1,a9,d2,j,plusadv12,plusaug104,plusaug2,plusaug75,pluscut10,trivial⟩
           ·exact FQ.f10 frk12 19 ⟨W.1,a9,d2,d7,plusadv12,plusaug104,plusaug2,plusaug75,pluscut10,trivial⟩
           ·exact FQ.f1 frk2 9 ⟨a5,plusaug2,trivial⟩
          ·exact FQ.f18 frk27 8 ⟨B,E,W.1,a9,bad62,d0,d2,d5,d8,j,plusadv12,plusaug104,plusaug26,plusaug29,pluscut0,pluscut1,pluscut10,plusyz,t,trivial⟩
          ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
           ·exact FQ.f17 frk24 18 ⟨G,J,W.1,a7,a9,bad62,d0,d2,d5,d8,h,j,plusadv12,plusaug104,plusaug2,plusaug29,pluscut10,plusyz,trivial⟩
           ·rcases f with f|f|f
            ·exact FQ.f10 frk12 20 ⟨a9,c2,d0,d2,d8,f,plusaug104,plusaug2,plusaug75,pluscut10,pluscut20,trivial⟩
            ·exact FQ.f10 frk12 21 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
            ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
             ·exact FQ.f10 frk12 22 ⟨W.1,a9,d2,d7,plusadv14,plusaug104,plusaug2,plusaug75,pluscut10,trivial⟩
             ·exact FQ.f17 frk24 19 ⟨B,E,W.1,a9,bad62,d0,d2,d8,f,h,plusadv14,plusaug104,plusaug2,plusaug26,plusaug29,pluscut1,pluscut10,plusyz,trivial⟩
             ·rcases rowX63 with rowX63|rowX63
              ·exact FQ.f17 frk24 20 ⟨J,W.2,rowX63,a5,a7,bad62,d0,d2,d8,e0,f,h,plusadv12,plusadv14,plusaug104,plusaug29,pluscut10,plusyz,trivial⟩
              ·exact FQ.f17 frk24 21 ⟨J,W.2,rowX63,a5,a7,bad62,d0,d2,d8,e0,f,h,plusadv12,plusadv14,plusaug29,plusaug75,pluscut10,plusyz,trivial⟩
             ·exact FQ.f10 frk12 23 ⟨W.1,a9,d2,d7,plusadv14,plusaug104,plusaug2,plusaug75,pluscut10,trivial⟩
           ·exact FQ.f1 frk2 10 ⟨a5,plusaug2,trivial⟩
          ·rcases rowX63 with rowX63|rowX63
           ·exact FQ.f7 frk9 1 ⟨rowX63,a5,d2,plusaug104,plusaug75,pluscut10,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f18 frk27 9 ⟨B,E,a7,b1,bad62,d0,d1,d2,d8,j,plusadv12,plusaug104,plusaug29,plusaug35,pluscut1,pluscut10,plusyz,r,trivial⟩
            ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
             ·exact FQ.f14 frk16 31 ⟨B,E,W.1,rowX63,a5,d2,j,plusadv12,plusadv14,plusaug104,plusaug75,pluscut1,pluscut10,plusyz,r,trivial⟩
             ·exact FQ.f18 frk27 10 ⟨B,E,a7,b1,bad62,d0,d1,d2,d8,j,plusadv12,plusadv14,plusaug104,plusaug35,pluscut1,pluscut10,plusyz,r,trivial⟩
             ·exact FQ.f16 frk21 1 ⟨B,J,W.2,rowX63,a5,a7,bad62,d0,d1,d8,plusadv12,plusadv14,plusaug35,plusaug75,pluscut1,plusyz,u,trivial⟩
             ·exact FQ.f14 frk16 32 ⟨B,E,W.1,rowX63,a5,d2,j,plusadv12,plusadv14,plusaug104,plusaug75,pluscut1,pluscut10,plusyz,r,trivial⟩
         ·rcases plusaug35 with plusaug35|plusaug35
          ·exact FQ.f17 frk24 22 ⟨B,E,W.1,a9,b1,bad62,d0,d1,d2,d8,e0,h,plusaug29,plusaug35,plusaug75,pluscut1,pluscut10,plusyz,trivial⟩
          ·rcases f with f|f|f
           ·exact FQ.f18 frk27 11 ⟨B,E,W.1,a9,bad62,c2,d0,d2,d8,e0,f,h,plusaug29,plusaug35,plusaug75,pluscut1,pluscut10,pluscut20,plusyz,trivial⟩
           ·exact FQ.f10 frk12 24 ⟨a9,c2,d0,d2,f,p,plusaug104,pluscut10,pluscut20,trivial⟩
           ·rcases pluscut15 with pluscut15|pluscut15
            ·exact FQ.f18 frk27 12 ⟨B,J,Q,W.1,a9,bad62,c2,d0,e0,f,h,plusaug26,plusaug35,plusaug75,pluscut1,pluscut15,pluscut20,plusyz,trivial⟩
            ·rcases plusaug56 with plusaug56|plusaug56
             ·rcases rowX63 with rowX63|rowX63
              ·exact FQ.f18 frk27 13 ⟨B,J,W.1,rowX63,bad62,d0,d2,d5,e0,f,plusaug26,plusaug29,plusaug35,plusaug75,pluscut1,pluscut10,pluscut15,plusyz,t,trivial⟩
              ·exact FQ.f19 frk30 4 ⟨B,J,W.1,rowX63,a7,bad62,d0,d2,e0,f,plusaug26,plusaug35,plusaug56,plusaug75,pluscut1,pluscut10,pluscut15,plusyz,r,t,trivial⟩
             ·exact FQ.f17 frk24 23 ⟨B,E,W.1,a9,bad62,d0,d2,d8,f,h,j,plusaug26,plusaug29,plusaug35,plusaug56,pluscut1,pluscut10,plusyz,trivial⟩
       ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
        ·exact FQ.f19 frk30 5 ⟨B,C,E,W.2,a5,bad62,d0,d3,d5,e1,j,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,r,t,y,trivial⟩
        ·exact FQ.f18 frk27 14 ⟨C,J,V,W.2,a5,a7,bad62,d0,d1,d5,d8,d9,e1,j,plusaug29,plusaug33,pluscut10,plusyz,u,trivial⟩
        ·exact FQ.f19 frk30 6 ⟨B,C,E,W.2,a5,bad62,d0,d3,d5,e1,j,plusaug29,plusaug33,pluscut0,pluscut1,pluscut10,plusyz,r,t,y,trivial⟩
      ·rcases plusparK with plusparK|plusparK
       ·rcases plusaug55 with plusaug55|plusaug55
        ·rcases plusparA with plusparA|plusparA|plusparA
         ·exact FQ.f5 frk6 16 ⟨G,plusaug26,plusaug55,plusparA,plusparK,w,trivial⟩
         ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
          ·exact FQ.f4 frk5 19 ⟨a7,d3,plusaug2,plusparK,w,trivial⟩
          ·exact FQ.f10 frk12 25 ⟨B,E,W.1,a9,plusaug2,plusaug26,pluscut1,plusparA,plusparK,w,y,trivial⟩
          ·exact FQ.f2 frk3 12 ⟨a5,plusaug107,plusaug2,trivial⟩
         ·exact FQ.f16 frk21 2 ⟨J,W.2,a5,bad62,c2,d0,d3,old62,plusaug26,plusaug29,plusaug55,pluscut20,plusparA,plusparK,u,trivial⟩
        ·exact FQ.f7 frk9 2 ⟨B,E,d3,d8,plusaug55,pluscut1,plusparK,w,trivial⟩
       ·rcases pluscut25 with pluscut25|pluscut25
        ·exact FQ.f18 frk27 15 ⟨B,J,W.2,a5,b1,bad62,c2,d0,d5,d8,h,j,plusaug107,plusaug26,plusaug29,pluscut1,pluscut25,plusyz,r,trivial⟩
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·rcases plusaug104 with plusaug104|plusaug104
          ·rcases plusaug55 with plusaug55|plusaug55
           ·rcases rowX63 with rowX63|rowX63
            ·exact FQ.f20 frk33 6 ⟨B,J,rowX63,a5,a7,bad62,d0,d4,plusaug104,plusaug107,plusaug18,plusaug29,plusaug33,plusaug55,pluscut0,pluscut1,pluscut25,plusparK,plusyz,t,trivial⟩
            ·exact FQ.f20 frk33 7 ⟨J,W.1,rowX63,a5,a7,bad62,d0,d4,plusaug104,plusaug107,plusaug18,plusaug29,plusaug33,plusaug55,pluscut0,pluscut25,plusparK,plusyz,t,w,trivial⟩
           ·rcases c4 with c4|c4
            ·exact FQ.f5 frk6 17 ⟨V,a5,c4,d3,j,plusaug107,trivial⟩
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk2 11 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f16 frk21 3 ⟨J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusaug55,plusboost62,pluscut0,pluscut20,plusparK,plusyz,t,trivial⟩
             ·exact FQ.f19 frk30 7 ⟨B,W.1,a5,a9,bad62,d0,j,plusaug104,plusaug18,plusaug29,plusaug55,plusboost62,pluscut0,pluscut1,pluscut25,plusparK,plusyz,r,t,w,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f18 frk27 16 ⟨J,W.2,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f18 frk27 17 ⟨J,W.2,bad62,c2,c4,d0,d3,d8,f,p,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f17 frk24 24 ⟨J,W.2,a9,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
          ·exact FQ.f19 frk30 8 ⟨B,C,E,a5,b1,bad62,d0,d8,j,plusaug104,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
         ·rcases plusaug104 with plusaug104|plusaug104
          ·rcases plusaug55 with plusaug55|plusaug55
           ·rcases c4 with c4|c4
            ·exact FQ.f9 frk11 23 ⟨V,a5,a7,c4,d4,j,plusaug107,plusaug26,plusaug33,plusaug55,trivial⟩
            ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
             ·exact FQ.f17 frk24 25 ⟨J,a7,a9,b1,bad62,c2,c4,d0,plusaug104,plusaug2,plusaug29,plusaug55,pluscut0,pluscut20,plusyz,r,t,y,trivial⟩
             ·rcases plusaug35 with plusaug35|plusaug35
              ·exact FQ.f5 frk6 18 ⟨a7,d4,plusaug26,plusaug33,plusaug35,plusaug55,trivial⟩
              ·rcases f with f|f|f
               ·exact FQ.f20 frk33 8 ⟨B,C,W.2,a7,bad62,c2,d0,d4,f,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut20,plusparK,plusyz,t,y,trivial⟩
               ·exact FQ.f20 frk33 9 ⟨J,W.2,a7,bad62,c2,d0,d4,f,p,plusaug104,plusaug107,plusaug2,plusaug33,plusaug35,plusaug55,pluscut0,pluscut20,plusparK,plusyz,t,y,trivial⟩
               ·exact FQ.f19 frk30 9 ⟨J,W.2,a7,a9,bad62,c2,d0,d4,f,plusaug104,plusaug2,plusaug33,plusaug35,plusaug55,pluscut0,pluscut20,plusparK,plusyz,t,y,trivial⟩
             ·exact FQ.f2 frk3 13 ⟨a5,plusaug107,plusaug2,trivial⟩
           ·rcases c4 with c4|c4
            ·exact FQ.f5 frk6 19 ⟨V,a5,c4,d3,j,plusaug107,trivial⟩
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk2 12 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f16 frk21 4 ⟨J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusaug55,plusboost62,pluscut0,pluscut20,plusparK,plusyz,t,trivial⟩
             ·exact FQ.f19 frk30 10 ⟨B,W.1,a5,a9,bad62,d0,j,plusaug104,plusaug18,plusaug29,plusaug55,plusboost62,pluscut0,pluscut1,pluscut25,plusparK,plusyz,r,t,w,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f18 frk27 18 ⟨J,W.2,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f18 frk27 19 ⟨J,W.2,bad62,c2,c4,d0,d3,d8,f,p,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f17 frk24 26 ⟨J,W.2,a9,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
          ·rcases rowX63 with rowX63|rowX63
           ·exact FQ.f21 frk34 28 ⟨B,C,J,W.2,rowX63,a5,a7,bad62,d0,e0,plusaug104,plusaug107,plusaug18,plusaug26,plusaug29,plusaug33,pluscut0,pluscut1,pluscut25,plusyz,r,t,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f21 frk34 29 ⟨B,C,E,W.1,a5,a7,a9,bad62,d0,d1,d8,j,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
            ·rcases plusaug55 with plusaug55|plusaug55
             ·rcases plusaug75 with plusaug75|plusaug75
              ·exact FQ.f11 frk13 18 ⟨C,W.2,rowX63,a5,a7,plusaug104,plusaug107,plusaug26,plusaug33,plusaug55,plusaug75,trivial⟩
              ·exact FQ.f19 frk30 11 ⟨C,J,W.1,rowX63,a5,a7,bad62,d0,e0,h,plusaug18,plusaug26,plusaug33,plusaug35,plusaug55,plusaug75,pluscut25,plusyz,r,trivial⟩
             ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
              ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
               ·exact FQ.f21 frk34 30 ⟨B,C,W.1,a5,a7,a9,bad62,d0,j,plusadv12,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f21 frk34 31 ⟨B,C,E,W.1,a5,a7,a9,bad62,d0,d8,j,plusadv12,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f20 frk33 10 ⟨C,J,W.1,rowX63,a5,a7,bad62,d0,d8,h,j,plusadv12,plusaug107,plusaug18,plusaug2,plusaug29,plusaug33,pluscut0,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f17 frk24 27 ⟨J,W.2,rowX63,a5,a7,bad62,d0,d1,d8,j,plusadv12,plusaug104,plusaug107,plusaug2,plusaug35,plusyz,r,u,trivial⟩
              ·rcases plusadv14 with plusadv14|plusadv14|plusadv14|plusadv14
               ·exact FQ.f21 frk34 32 ⟨B,C,E,W.1,a5,a9,bad62,d0,d7,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f21 frk34 33 ⟨B,C,E,W.1,a5,a7,a9,bad62,d0,d8,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
               ·rcases f with f|f|f
                ·exact FQ.f20 frk33 11 ⟨C,J,W.2,a5,a7,bad62,c2,d0,d1,d8,f,plusadv14,plusaug104,plusaug107,plusaug2,plusaug33,plusaug35,pluscut0,pluscut20,plusyz,t,trivial⟩
                ·exact FQ.f19 frk30 12 ⟨C,J,W.2,a7,bad62,c2,d0,d1,d8,f,old62,plusaug104,plusaug107,plusaug2,plusaug29,plusaug33,plusaug35,pluscut20,plusyz,y,trivial⟩
                ·rcases pluscut15 with pluscut15|pluscut15
                 ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
                  ·exact FQ.f4 frk5 20 ⟨plusadv12,plusadv14,trivial⟩
                  ·exact FQ.f4 frk5 21 ⟨a7,d8,plusadv12,plusadv14,trivial⟩
                  ·exact FQ.f18 frk27 20 ⟨J,Q,W.2,rowX63,a7,bad62,c2,d0,d8,f,h,plusadv12,plusadv14,plusaug2,plusaug29,plusaug55,pluscut15,pluscut20,plusyz,trivial⟩
                  ·exact FQ.f19 frk30 13 ⟨J,Q,W.2,a5,a7,bad62,c2,d0,d1,d8,f,plusadv12,plusadv14,plusaug107,plusaug2,plusaug35,plusaug55,pluscut15,pluscut20,plusyz,trivial⟩
                 ·rcases plusaug56 with plusaug56|plusaug56
                  ·exact FQ.f20 frk33 12 ⟨C,J,W.1,rowX63,a5,a7,bad62,d0,d8,plusaug107,plusaug18,plusaug26,plusaug33,plusaug35,plusaug56,pluscut15,pluscut25,plusyz,r,t,trivial⟩
                  ·exact FQ.f21 frk34 34 ⟨B,C,E,a5,a7,a9,bad62,d0,d8,f,h,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug56,pluscut1,pluscut15,pluscut25,plusyz,t,trivial⟩
               ·exact FQ.f21 frk34 35 ⟨B,C,E,W.1,a5,a9,bad62,d0,d7,plusadv14,plusaug104,plusaug18,plusaug2,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusyz,t,trivial⟩
              ·exact FQ.f2 frk3 14 ⟨a5,plusaug107,plusaug2,trivial⟩
         ·rcases plusaug104 with plusaug104|plusaug104
          ·rcases plusaug55 with plusaug55|plusaug55
           ·rcases rowX63 with rowX63|rowX63
            ·rcases plusparA with plusparA|plusparA|plusparA
             ·exact FQ.f8 frk10 7 ⟨G,V,rowX63,a5,e0,plusaug107,plusaug26,plusaug55,plusparA,trivial⟩
             ·rcases plusaug35 with plusaug35|plusaug35
              ·exact FQ.f21 frk35 0 ⟨B,W.1,a5,a7,a9,bad62,d0,d4,j,plusaug104,plusaug18,plusaug29,plusaug33,plusaug35,plusaug55,pluscut0,pluscut1,pluscut25,plusparA,plusparK,plusyz,t,trivial⟩
              ·exact FQ.f20 frk33 13 ⟨J,rowX63,a5,a7,bad62,d0,d4,plusaug104,plusaug107,plusaug18,plusaug29,plusaug33,plusaug35,pluscut0,pluscut25,plusparA,plusparK,plusyz,t,trivial⟩
             ·exact FQ.f17 frk24 28 ⟨G,J,V,rowX63,a5,b1,bad62,d0,d5,old62,plusaug104,plusaug107,plusaug29,pluscut0,plusparA,plusparK,t,u,trivial⟩
            ·rcases plusintI with plusintI|plusintI
             ·exact FQ.f19 frk30 14 ⟨J,W.1,rowX63,a5,a7,bad62,d0,plusaug104,plusaug107,plusaug18,plusaug29,plusaug55,pluscut0,pluscut25,plusintI,plusyz,r,t,w,y,trivial⟩
             ·exact FQ.f19 frk30 15 ⟨J,W.1,rowX63,a5,a7,bad62,d0,d5,e0,plusaug104,plusaug107,plusaug18,plusaug29,plusaug55,pluscut0,pluscut25,plusintI,plusparK,plusyz,t,trivial⟩
           ·rcases c4 with c4|c4
            ·exact FQ.f5 frk6 20 ⟨V,a5,c4,d3,j,plusaug107,trivial⟩
            ·rcases plusboost62 with plusboost62|plusboost62|plusboost62|plusboost62
             ·exact FQ.f1 frk2 13 ⟨plusaug29,plusboost62,trivial⟩
             ·exact FQ.f16 frk21 5 ⟨J,a9,b1,bad62,c2,c4,d0,d1,d8,plusaug104,plusaug55,plusboost62,pluscut0,pluscut20,plusparK,plusyz,t,trivial⟩
             ·exact FQ.f19 frk30 16 ⟨B,W.1,a5,a9,bad62,d0,j,plusaug104,plusaug18,plusaug29,plusaug55,plusboost62,pluscut0,pluscut1,pluscut25,plusparK,plusyz,r,t,w,trivial⟩
             ·rcases f with f|f|f
              ·exact FQ.f18 frk27 21 ⟨J,W.2,a5,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f18 frk27 22 ⟨J,W.2,bad62,c2,c4,d0,d3,d8,f,p,plusaug104,plusaug107,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
              ·exact FQ.f17 frk24 29 ⟨J,W.2,a9,bad62,c2,c4,d0,d3,d8,f,plusaug104,plusaug29,plusaug55,plusboost62,pluscut0,pluscut20,plusyz,t,trivial⟩
          ·rcases f with f|f|f
           ·exact FQ.f20 frk33 14 ⟨B,C,E,W.2,a5,bad62,c2,d0,d1,d8,f,j,plusaug104,plusaug107,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
           ·exact FQ.f20 frk33 15 ⟨B,C,E,W.2,bad62,c2,d0,d9,f,j,p,plusaug104,plusaug107,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,r,t,trivial⟩
           ·exact FQ.f19 frk30 17 ⟨B,C,E,W.2,a9,bad62,c2,d0,d1,d8,f,j,plusaug104,plusaug29,plusaug33,pluscut0,pluscut1,pluscut20,plusyz,t,trivial⟩
     ·rcases pluscut25 with pluscut25|pluscut25
      ·rcases f with f|f|f
       ·exact FQ.f17 frk24 30 ⟨B,E,bad62,c2,d0,d8,f,h,j,old62,p,plusaug29,pluscut1,pluscut25,plusyz,r,y,trivial⟩
       ·exact FQ.f17 frk24 31 ⟨B,E,bad62,c2,d0,d9,f,h,j,p,plusaug26,plusaug29,pluscut1,pluscut25,plusyz,r,y,trivial⟩
       ·rcases pluscut15 with pluscut15|pluscut15
        ·exact FQ.f19 frk30 18 ⟨B,E,Q,W.2,bad62,c2,d0,d5,d9,f,h,j,p,plusaug29,pluscut1,pluscut15,pluscut25,plusyz,r,y,trivial⟩
        ·rcases plusaug33 with plusaug33|plusaug33|plusaug33
         ·exact FQ.f20 frk33 16 ⟨B,C,E,W.2,bad62,c2,d0,d5,d9,f,j,p,plusaug29,plusaug33,pluscut1,pluscut15,pluscut25,plusyz,r,t,y,trivial⟩
         ·rcases plusaug56 with plusaug56|plusaug56
          ·rcases c5 with c5|c5
           ·exact FQ.f17 frk24 32 ⟨J,Q,W.1,bad62,c5,d0,f,h,j,p,plusaug14,plusaug26,plusaug29,plusaug56,plusyz,r,w,y,trivial⟩
           ·rcases plusaug35 with plusaug35|plusaug35
            ·exact FQ.f21 frk35 1 ⟨B,C,E,W.2,a7,bad62,c2,d0,f,j,p,plusaug14,plusaug29,plusaug33,plusaug35,plusaug56,pluscut1,pluscut15,pluscut25,plusyz,t,y,trivial⟩
            ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
             ·exact FQ.f21 frk35 2 ⟨B,C,E,W.2,bad62,c2,c5,d0,d7,f,j,p,plusadv12,plusaug26,plusaug29,plusaug33,plusaug35,pluscut1,pluscut25,plusyz,t,y,trivial⟩
             ·exact FQ.f21 frk35 3 ⟨B,C,E,W.2,a7,bad62,c2,d0,f,j,p,plusadv12,plusaug14,plusaug29,plusaug33,plusaug56,pluscut1,pluscut15,pluscut25,plusyz,t,y,trivial⟩
             ·exact FQ.f19 frk30 19 ⟨C,J,W.2,bad62,c2,d0,d5,d7,d8,f,h,j,p,plusadv12,plusaug14,plusaug26,plusaug29,plusaug33,pluscut25,plusyz,trivial⟩
             ·exact FQ.f20 frk33 17 ⟨C,J,W.2,a7,bad62,c2,c5,d0,d8,f,h,j,old62,plusadv12,plusaug14,plusaug26,plusaug33,plusaug35,pluscut25,plusyz,t,trivial⟩
          ·exact FQ.f20 frk33 18 ⟨B,C,E,W.2,a7,bad62,c2,d0,d8,f,h,j,p,plusaug26,plusaug29,plusaug33,plusaug56,pluscut1,pluscut25,plusyz,r,trivial⟩
         ·exact FQ.f20 frk33 19 ⟨B,C,E,W.2,bad62,c2,d0,d9,f,j,p,plusaug29,plusaug33,pluscut1,pluscut15,pluscut20,pluscut25,plusyz,t,w,y,trivial⟩
      ·exact FQ.f3 frk4 30 ⟨plusaug107,pluscut20,pluscut25,trivial⟩
    ·rcases plusaug35 with plusaug35|plusaug35
     ·exact FQ.f17 frk24 33 ⟨G,J,W.1,a9,bad62,d8,d9,j,plusaug18,plusaug26,plusaug29,plusaug35,pluscut0,pluscut20,plusyz,r,t,w,trivial⟩
     ·rcases a2 with a2|a2
      ·exact FQ.f17 frk24 34 ⟨J,L,W.1,a2,a9,bad62,d0,d8,d9,h,j,plusaug18,plusaug26,plusaug29,plusaug35,pluscut20,plusyz,r,trivial⟩
      ·exact FQ.f1 frk2 14 ⟨a2,pluscut20,trivial⟩

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67EbFlat (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eb k l s a d o i b yy P R H T v):
 0≤14*k-9*l+12*s+10*a+8*d-11*o+24*(a%2)+24*i-12*b+12*H+12*v:=by
 have old62:=row_g r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,bonus43,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,extra53] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he
 subst zd
 refine tree67EbFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r31;omega
 ·clear * - r17;omega
 ·clear * - red;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - tz;omega
 ·clear * - ex ey je op we;omega
 ·clear * - previous;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ex ey je na nb nc nd ne nf ng nh op we;omega
 ·clear * - old62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r26;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ey;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r23 r6;omega
 ·clear * - r33 r3 r0 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - r32 r30 r18 na nb nc nd ne nf ng nh ni op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - ;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
