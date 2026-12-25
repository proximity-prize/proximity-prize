import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr3:FQ.R:=.lt (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 1 (.v 6))) (.mul 3 (.v 7))) (.mul 9 (.v 3))) (.mul 1 (.v 8))) (.mul 2 (.v 9))) (.mul 1 (.v 0))) (.mul 1 (.v 10))) (.k 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.mul 2 (.v 7)))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.v 5)) (.v 6)) (.mul 2 (.v 7))) (.mul 8 (.v 3))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 2) (.v 9)) (.v 10)) (.v 11))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 2)) (.v 4)) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 12))) (.mul 3 (.v 7))) (.mul 13 (.v 3))) (.v 8)) (.mul 6 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.mul 2 (.v 3)))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14)))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 6) (.v 12)) (.v 15)) (.v 13)) (.v 11))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.v 1))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 15))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 2)) (.mul 2 (.v 4))) (.mul 10 (.v 5))) (.mul 3 (.v 6))) (.mul 6 (.v 12))) (.mul 2 (.v 15))) (.v 7)) (.mul 34 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7)))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 14))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 8))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 7))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 4)) (.v 15)) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 1)))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 12))) (.mul 3 (.v 15))) (.v 3))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 6) (.v 15)) (.mul 2 (.v 13))) (.v 16)) (.mul 2 (.v 11))) (.v 17))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 15)) (.mul 4 (.v 11))) (.v 1))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 12)) (.v 15)) (.v 7)) (.v 3))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.add (.sub (.v 13) (.mul 1 (.v 16))) (.v 14)) (.v 17)))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 15))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 5) (.v 11)) (.v 14)) (.v 12)) (.v 10))
private noncomputable def fr33:FQ.R:=.lt (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.mul 1 (.v 3))) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 3 (.v 6))) (.mul 9 (.v 2))) (.mul 1 (.v 7))) (.mul 2 (.v 8))) (.mul 1 (.v 0))) (.mul 1 (.v 9))) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 11)) (.v 14)) (.v 6)) (.v 2))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 13))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 6))) (.k 2))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.sub (.neg (.k 4)) (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 13))) (.v 15)))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 3)) (.v 4)) (.v 5)) (.mul 2 (.v 6))) (.mul 8 (.v 2))) (.mul 2 (.v 7))) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 1)) (.v 3)) (.mul 3 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 3 (.v 6))) (.mul 13 (.v 2))) (.v 7)) (.mul 6 (.v 8))) (.mul 3 (.v 9)))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 10))) (.mul 3 (.v 11))) (.v 2))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 1)) (.mul 2 (.v 3))) (.mul 10 (.v 4))) (.mul 3 (.v 5))) (.mul 6 (.v 10))) (.mul 2 (.v 11))) (.v 6)) (.mul 34 (.v 2))) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.v 0)) (.mul 2 (.v 9)))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.mul 2 (.v 10)))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.k 1))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.v 6)) (.k 4))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 11))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 2))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 2)) (.v 4)) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 11))) (.mul 3 (.v 7))) (.mul 13 (.v 3))) (.v 8)) (.mul 6 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 6)) (.mul 2 (.v 11))) (.mul 3 (.v 14))) (.v 3))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 3))) (.mul 4 (.v 12))) (.v 1))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 2)) (.mul 2 (.v 4))) (.mul 10 (.v 5))) (.mul 3 (.v 6))) (.mul 6 (.v 11))) (.mul 2 (.v 14))) (.v 7)) (.mul 34 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 13))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.mul 2 (.v 11))) (.k 1))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 7)) (.k 4))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 14))
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 3))) (.v 16))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.neg (.v 17)) (.v 18))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.mul 1 (.v 14))) (.v 18)) (.k 0))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 11)) (.v 14)) (.v 7)) (.v 3))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 6)) (.v 15)) (.mul 2 (.v 13))) (.v 16)) (.mul 2 (.v 11))) (.v 17))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 9)) (.v 13))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 13) (.mul 1 (.v 16))) (.v 14)) (.v 17)) (.k 4))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 17)) (.v 18))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 18))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 16)) (.v 11))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 14))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 9)) (.v 12))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 8 (.v 11))) (.mul 2 (.v 16))) (.v 1))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 16))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 15)) (.mul 4 (.v 11))) (.mul 3 (.v 1)))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.v 17)) (.v 3)) (.v 1))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.k 1))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.mul 2 (.v 0))) (.k 1))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 4 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.v 1))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 12))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 13)) (.v 3)) (.k 2))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 16)) (.v 3)) (.k 2))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 17)) (.v 3)))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 17))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 8 (.v 11))) (.mul 2 (.v 17))) (.v 1))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.mul 2 (.v 12))) (.k 1))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 6) (.v 15)) (.v 3)) (.mul 2 (.v 13))) (.mul 2 (.v 11))) (.v 1))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 6)) (.v 15)) (.v 3)) (.mul 2 (.v 13))) (.mul 2 (.v 11))) (.v 1))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 10)) (.v 11)) (.v 6)) (.v 2))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.add (.neg (.k 4)) (.v 1)) (.mul 2 (.v 6)))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 2) (.v 8)) (.v 9)) (.v 10))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 1)) (.v 3)) (.mul 3 (.v 4))) (.mul 2 (.v 5))) (.mul 2 (.v 11))) (.mul 3 (.v 6))) (.mul 13 (.v 2))) (.v 7)) (.mul 6 (.v 8))) (.mul 3 (.v 9)))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 11))) (.mul 3 (.v 14))) (.v 2))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr104:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 1)) (.mul 2 (.v 3))) (.mul 10 (.v 4))) (.mul 3 (.v 5))) (.mul 6 (.v 11))) (.mul 2 (.v 14))) (.v 6)) (.mul 34 (.v 2))) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.v 0)) (.mul 2 (.v 9)))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 1)) (.v 13))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 8)) (.v 12))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 14))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 5)) (.v 14)) (.mul 2 (.v 12))) (.v 15)) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 15))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 4)) (.v 13)) (.v 16))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 15)) (.v 10))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 2)))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 14)) (.mul 2 (.v 12))) (.v 15)) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 16))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 13)) (.mul 4 (.v 11))) (.mul 3 (.v 1)))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 4)) (.v 13)) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 1)))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.v 14)) (.v 3)) (.v 1))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 12)) (.v 13)) (.v 7)) (.v 3))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 14)) (.v 3)) (.k 2))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 14)) (.v 3)))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 14))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 2)) (.mul 2 (.v 4))) (.mul 10 (.v 5))) (.mul 3 (.v 6))) (.mul 6 (.v 12))) (.mul 2 (.v 13))) (.v 7)) (.mul 34 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 13))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.mul 2 (.v 12)))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.mul 2 (.v 12))) (.k 1))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 4)) (.v 14)) (.mul 2 (.v 3))) (.mul 2 (.v 11))) (.mul 2 (.v 1)))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 6)) (.v 14)) (.mul 2 (.v 12))) (.v 15)) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 15)) (.v 11))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 2))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 5) (.v 6))) (.k 0))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 13))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 7)) (.k 2))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 4)) (.v 2)) (.mul 2 (.v 6)))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 2)) (.mul 2 (.v 6))) (.mul 4 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14)))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 6) (.v 14)) (.v 3)) (.mul 2 (.v 12))) (.mul 2 (.v 11))) (.v 1))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 6)) (.v 14)) (.v 3)) (.mul 2 (.v 12))) (.mul 2 (.v 11))) (.v 1))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 2)) (.v 13))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 6)))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.neg (.sub (.v 6) (.v 7))) (.k 0))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.v 12) (.mul 1 (.v 15))) (.v 13)) (.v 16)) (.k 4))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 2)) (.v 2)) (.v 14))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 6) (.v 14)) (.v 3)) (.mul 2 (.v 13))) (.mul 2 (.v 11))) (.v 1))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.add (.neg (.v 6)) (.v 14)) (.v 3)) (.mul 2 (.v 13))) (.mul 2 (.v 11))) (.v 1))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 6) (.v 12)) (.v 14)) (.v 13)) (.v 11))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 14))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 12)) (.v 14)) (.v 7)) (.v 3))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 15)) (.v 3)) (.k 2))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 11)) (.v 3)))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 11))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 8 (.v 11))) (.mul 2 (.v 15))) (.v 1))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 6) (.v 15)) (.v 3)) (.v 1))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 2)) (.mul 2 (.v 4))) (.mul 10 (.v 5))) (.mul 3 (.v 6))) (.mul 6 (.v 12))) (.mul 2 (.v 14))) (.v 7)) (.mul 34 (.v 3))) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 15)) (.v 3)))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 15))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.mul 2 (.v 12))) (.k 1))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 2 (.v 15))) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 8 (.v 11))) (.mul 2 (.v 18))) (.v 1))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 18))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 7)) (.v 16)) (.v 3)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6],[2,1,1,2,1,2,2]⟩]
private theorem frk0:FQ.allOk 11 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr7,fr8,fr9,fr10,fr11,fr2,fr12,fr3,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21],[16,6,166,28,9,5,16,38,5,20,2,42,18,28,12,92,16]⟩,⟨[fr30,fr31,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr40],[2,1,4,4,4,1,1,2,1,4,4]⟩,⟨[fr8,fr9,fr22,fr11,fr2,fr12,fr3,fr13,fr14,fr15,fr17,fr18,fr48,fr20,fr29],[6,46,4,5,11,8,22,3,24,2,10,12,16,4,8]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr22,fr140,fr2,fr12,fr3,fr14,fr147,fr18,fr138,fr20],[0,3,2,11,10,4,1,5,2,6,3,2,4,1,9]⟩,⟨[fr148,fr149,fr8,fr9,fr0,fr130,fr150,fr3,fr151,fr152,fr18,fr153,fr154,fr20],[0,1,1,7,3,2,2,3,1,2,2,3,3,4]⟩,⟨[fr148,fr149,fr8,fr9,fr0,fr130,fr158,fr3,fr151,fr152,fr18,fr139,fr19,fr159,fr20,fr160],[0,2,3,4,9,6,1,9,4,2,6,9,12,9,31,7]⟩,⟨[fr148,fr149,fr8,fr9,fr0,fr130,fr2,fr158,fr3,fr151,fr18,fr139,fr19,fr153,fr77,fr20],[0,2,2,10,6,4,3,1,6,4,4,1,4,2,4,8]⟩,⟨[fr148,fr149,fr8,fr0,fr2,fr158,fr3,fr151,fr161,fr139,fr19,fr162,fr77,fr20,fr163,fr6,fr57],[0,2,4,22,31,1,24,12,2,3,8,34,12,40,36,8,8]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr22,fr140,fr2,fr12,fr3,fr147,fr18,fr19,fr90,fr20],[0,3,2,11,10,4,1,5,2,6,2,4,1,3,9]⟩,⟨[fr148,fr149,fr8,fr9,fr0,fr130,fr158,fr3,fr152,fr18,fr139,fr19,fr159,fr164,fr20,fr160],[0,2,3,4,9,6,1,9,2,6,9,12,9,4,31,7]⟩]
private theorem frk1:FQ.allOk 16 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr8,fr9,fr22,fr11,fr23,fr24,fr3,fr25,fr26,fr15,fr27,fr16,fr17,fr28,fr20,fr6,fr29],[23,565,10,31,48,188,133,124,20,9,4,170,186,124,152,46,36]⟩,⟨[fr8,fr9,fr22,fr11,fr2,fr12,fr3,fr63,fr13,fr14,fr27,fr17,fr18,fr64,fr65,fr20,fr29,fr21],[12,60,10,9,37,4,36,8,17,8,12,10,24,28,8,4,14,28]⟩,⟨[fr73,fr8,fr9,fr11,fr3,fr13,fr58,fr16,fr17,fr68,fr74,fr75,fr76,fr5,fr20,fr6,fr29],[1,1,25,4,16,4,4,3,8,4,1,1,2,11,8,13,2]⟩,⟨[fr73,fr8,fr11,fr2,fr3,fr13,fr58,fr16,fr17,fr18,fr68,fr19,fr87,fr76,fr20,fr88,fr29],[4,4,3,27,12,3,16,8,6,8,16,4,36,8,12,36,8]⟩,⟨[fr8,fr9,fr11,fr89,fr3,fr13,fr58,fr14,fr17,fr18,fr68,fr19,fr48,fr20,fr88,fr6,fr29],[2,12,2,1,8,1,8,6,4,2,8,2,4,2,2,2,4]⟩,⟨[fr73,fr8,fr9,fr11,fr89,fr3,fr13,fr58,fr16,fr17,fr68,fr19,fr90,fr5,fr20,fr88,fr6,fr29],[2,4,48,8,1,32,7,16,4,16,16,4,6,12,14,2,20,8]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr22,fr140,fr24,fr2,fr3,fr25,fr14,fr16,fr18,fr28,fr20],[0,3,1,12,7,2,1,2,1,3,2,1,3,2,2,9]⟩,⟨[fr91,fr92,fr8,fr22,fr11,fr24,fr3,fr63,fr27,fr147,fr18,fr139,fr19,fr83,fr65,fr20],[12,0,4,8,3,16,12,12,8,6,8,3,16,28,12,12]⟩,⟨[fr91,fr92,fr8,fr22,fr11,fr24,fr3,fr63,fr27,fr147,fr18,fr139,fr19,fr83,fr65,fr20],[12,0,4,8,3,16,12,12,8,6,8,3,16,28,12,12]⟩]
private theorem frk2:FQ.allOk 18 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr41,fr30,fr0,fr42,fr33,fr43,fr44,fr45,fr46,fr40,fr47],[2,4,11,16,12,1,42,62,17,4,4]⟩,⟨[fr41,fr30,fr0,fr33,fr93,fr94,fr95,fr96,fr97,fr98,fr47],[1,9,3,3,2,3,2,4,1,10,2]⟩,⟨[fr0,fr2,fr3,fr156,fr5,fr20,fr157,fr6],[1,1,1,1,1,1,1,1]⟩]
private theorem frk3:FQ.allOk 12 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr49,fr9,fr50,fr51,fr2,fr3,fr52,fr53,fr54,fr18,fr55,fr56,fr20,fr57],[8,62,7,2,7,32,7,4,14,16,18,6,2,16]⟩,⟨[fr49,fr9,fr50,fr2,fr3,fr52,fr61,fr16,fr54,fr18,fr62,fr19,fr20,fr57],[4,36,3,3,12,3,8,12,6,8,16,4,28,8]⟩,⟨[fr49,fr9,fr50,fr2,fr3,fr52,fr61,fr16,fr54,fr18,fr62,fr19,fr20,fr57],[4,36,3,3,12,3,8,12,6,8,16,4,28,8]⟩,⟨[fr49,fr9,fr10,fr50,fr2,fr3,fr52,fr69,fr16,fr54,fr18,fr70,fr20,fr57,fr21],[4,44,4,3,5,12,5,4,10,6,8,8,20,4,8]⟩,⟨[fr99,fr100,fr30,fr0,fr101,fr102,fr103,fr33,fr104,fr94,fr105,fr95,fr106,fr98,fr107,fr5],[12,5,113,76,12,8,12,29,1,21,24,22,48,132,22,60]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr3,fr16,fr18,fr117,fr118,fr76,fr20],[1,1,12,3,2,3,3,2,1,1,2,9]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr24,fr3,fr119,fr18,fr19,fr120,fr118,fr76,fr20],[1,3,20,9,6,8,9,4,6,3,9,9,2,11]⟩,⟨[fr115,fr8,fr0,fr116,fr2,fr3,fr16,fr18,fr19,fr121,fr76,fr20,fr122],[1,1,3,2,10,3,2,2,1,9,2,6,9]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr3,fr16,fr18,fr117,fr118,fr76,fr20],[1,1,12,3,2,3,3,2,1,1,2,9]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr24,fr3,fr119,fr18,fr19,fr120,fr118,fr76,fr20],[1,3,20,9,6,8,9,4,6,3,9,9,2,11]⟩,⟨[fr115,fr8,fr0,fr2,fr3,fr123,fr16,fr18,fr19,fr121,fr77,fr76,fr20,fr122,fr124],[3,2,7,25,8,1,9,4,1,34,12,10,26,34,4]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr24,fr2,fr3,fr16,fr18,fr117,fr128,fr118,fr20],[1,2,18,6,4,4,3,6,3,4,2,2,2,12]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr24,fr3,fr16,fr18,fr19,fr120,fr128,fr118,fr20],[1,2,17,6,4,4,6,1,4,2,5,2,5,11]⟩,⟨[fr115,fr8,fr0,fr116,fr2,fr3,fr123,fr16,fr18,fr19,fr121,fr128,fr20,fr122,fr124],[1,3,10,2,26,11,1,2,6,2,25,6,14,25,4]⟩,⟨[fr8,fr9,fr0,fr116,fr24,fr3,fr119,fr18,fr139,fr19,fr117,fr118,fr20],[1,1,3,2,4,3,2,2,3,3,4,4,10]⟩,⟨[fr148,fr149,fr8,fr9,fr0,fr130,fr150,fr3,fr151,fr152,fr18,fr139,fr19,fr77,fr20],[0,4,1,1,3,2,8,3,4,2,2,3,3,12,10]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr8,fr9,fr0,fr22,fr11,fr2,fr12,fr3,fr25,fr58,fr15,fr27,fr59,fr17,fr60,fr5,fr6,fr29],[7,37,24,10,5,20,12,45,4,4,1,32,4,14,4,8,22,4]⟩,⟨[fr8,fr9,fr0,fr22,fr11,fr2,fr12,fr3,fr63,fr13,fr14,fr27,fr66,fr17,fr18,fr67,fr68,fr29],[4,16,8,6,1,13,8,12,4,1,4,8,4,2,8,4,4,2]⟩,⟨[fr91,fr92,fr8,fr22,fr11,fr165,fr3,fr63,fr27,fr147,fr18,fr139,fr19,fr83,fr90,fr65,fr20,fr166],[100,0,52,104,39,20,156,124,56,46,104,71,256,288,64,124,260,40]⟩]
private theorem frk5:FQ.allOk 19 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr8,fr9,fr22,fr11,fr2,fr71,fr3,fr13,fr14,fr27,fr16,fr17,fr18,fr64,fr20,fr72,fr29,fr21],[4,24,4,3,11,1,12,4,2,8,4,6,8,8,2,2,4,8]⟩,⟨[fr9,fr11,fr71,fr3,fr13,fr27,fr16,fr17,fr77,fr76,fr5,fr20,fr72,fr6],[10,2,1,8,1,2,2,4,8,2,8,4,2,8]⟩,⟨[fr9,fr11,fr71,fr3,fr13,fr27,fr16,fr17,fr86,fr77,fr76,fr5,fr20,fr6],[20,4,1,16,3,2,2,8,2,8,2,16,4,16]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr11,fr2,fr71,fr3,fr15,fr27,fr17,fr19,fr5,fr72,fr6,fr29],[8,0,2,24,9,6,6,2,34,1,18,12,1,22,4,26,4]⟩,⟨[fr100,fr30,fr0,fr101,fr103,fr33,fr108,fr109,fr69,fr94,fr95,fr110,fr111,fr97,fr98,fr107],[2,12,10,1,4,6,2,6,2,1,4,2,8,2,6,4]⟩,⟨[fr100,fr30,fr0,fr112,fr31,fr103,fr33,fr113,fr109,fr69,fr94,fr95,fr114,fr97,fr98],[2,16,2,4,1,4,6,2,2,2,3,4,2,2,10]⟩,⟨[fr7,fr9,fr0,fr130,fr131,fr24,fr2,fr3,fr132,fr16,fr18,fr110,fr133,fr19,fr20,fr21],[2,6,6,2,1,4,4,2,2,1,2,2,2,2,4,2]⟩,⟨[fr30,fr0,fr31,fr103,fr33,fr113,fr109,fr69,fr134,fr114,fr135,fr136,fr39,fr40],[12,2,1,4,6,2,2,2,3,2,4,6,6,6]⟩,⟨[fr141,fr142,fr9,fr0,fr50,fr2,fr3,fr132,fr143,fr144,fr145,fr146,fr5,fr6],[4,0,24,8,1,4,12,4,2,7,12,4,12,12]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr22,fr140,fr2,fr71,fr3,fr14,fr147,fr18,fr138,fr20,fr72],[0,4,4,20,16,8,1,11,1,12,6,2,8,4,14,2]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr22,fr140,fr71,fr3,fr14,fr147,fr18,fr19,fr86,fr155,fr20],[0,4,4,31,16,8,1,1,12,6,2,8,4,11,9,23]⟩,⟨[fr91,fr92,fr8,fr9,fr0,fr22,fr140,fr2,fr71,fr3,fr147,fr18,fr19,fr86,fr90,fr20],[0,4,4,22,16,8,1,9,1,12,2,8,4,2,6,14]⟩,⟨[fr91,fr92,fr8,fr0,fr22,fr140,fr2,fr3,fr15,fr147,fr18,fr19,fr167,fr90,fr20,fr72,fr29],[0,2,3,14,2,1,23,11,1,2,6,2,21,6,14,21,4]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr78,fr79],[1,1]⟩,⟨[fr78,fr79],[1,1]⟩,⟨[fr78,fr79],[1,1]⟩]
private theorem frk7:FQ.allOk 2 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr9,fr80,fr3,fr81,fr16,fr82,fr83,fr5,fr20,fr6],[6,1,4,1,1,2,1,4,2,4]⟩]
private theorem frk8:FQ.allOk 13 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr9,fr80,fr3,fr81,fr82,fr84,fr85,fr5,fr20,fr6],[5,1,4,1,2,1,1,4,1,4]⟩,⟨[fr8,fr9,fr0,fr116,fr24,fr3,fr119,fr16,fr18,fr19,fr83,fr20],[1,9,3,2,4,3,2,3,2,1,4,6]⟩,⟨[fr8,fr9,fr0,fr116,fr24,fr3,fr119,fr16,fr18,fr19,fr83,fr20],[1,9,3,2,4,3,2,3,2,1,4,6]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr3,fr16,fr18,fr19,fr77,fr125,fr76,fr20],[4,3,33,9,6,9,9,6,3,4,2,10,24]⟩,⟨[fr8,fr9,fr0,fr116,fr24,fr3,fr119,fr16,fr18,fr19,fr83,fr20],[1,9,3,2,4,3,2,3,2,1,4,6]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr2,fr3,fr119,fr18,fr19,fr128,fr129,fr20],[1,3,13,9,6,9,9,2,6,3,2,8,4]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr24,fr2,fr3,fr137,fr18,fr48,fr138,fr20],[1,3,15,9,6,8,9,9,4,6,2,3,6]⟩,⟨[fr115,fr8,fr9,fr0,fr116,fr24,fr2,fr3,fr137,fr18,fr139,fr19,fr20],[1,2,8,6,4,4,5,6,2,4,1,4,6]⟩]
private theorem frk9:FQ.allOk 14 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr126,fr127],[1,1]⟩]
private theorem frk10:FQ.allOk 1 frc10=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree64hb {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0≤ i-b)
 (q:0≤ -i+e)
 (y:0≤ 1-e)
 (K:0≤ H)
 (p:0≤ a-z)
 (J:0≤ 1-z)
 (a7:0≤ m)
 (c6:0≤ 2*o+4*g-m)
 (a9:0≤ k+2*i-m)
 (d4:0≤ -2*d+o)
 (U:0≤ -a-2*d+3*o+i)
 (V:0≤ g)
 (x:0≤ yy)
 (t:0≤ -l+2*s-o)
 (e2:0≤ -d+o-z+i)
 (d0:0≤ k+3*i+T)
 (M:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (c9:0≤ 2*a+2*i+4*R+m)
 (C:0≤ 2*o+4*g-3*m∨0≤ a-o+i+2*R-2*g+m∧0≤ -a+o-i-2*R+2*g-m)
 (n:0≤ -s∨0≤ -s-yy-R∨0≤ -s-T-g)
 (b9:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (S:0≤ -k+2*a+4*R-4*H+2*xr)
 (Q:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ a-o+2*R-T-2*g+uu)
 (c3:0≤ -a+o-2*R+T+2*g-uu)
 (D:0≤ 2+yy+v-g)
 (d9:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (F:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (l6:0≤ rB)
 (h3:0≤ 2-rB)
 (e7:0≤ -k-2*z∨0≤ -4+k+2*z)
 (e5:0≤ -uu-rB∨0≤ -4+uu+rB)
 (h6:0≤ -4-xr+uu∨0≤ xr-uu)
 (g2:0≤ -k+xr∨0≤ -2+k-xr)
 (h0:0≤ -k+2*a∨0≤ -4+k-2*a)
 (score62:0≤ 2*k-l-s+a-2*z+8*i-2*b+2*yy+v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug0:0≤ -e∨0≤ -g∨0≤ o-2*d-1)
 (plusaug2:0≤ -e∨0≤ -o+2*d∨0≤ g-1)
 (plusaug24:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug81:0≤ -(d)+(1)∨0≤ (d)-(2))
 (plusaug95:0≤ -(a-z)+(0)∨0≤ (a-z)-(2))
 (plusaug96:0≤ -(a-z)+(2)∨0≤ (a-z)-(4))
 (pluscut10:0≤ (0)-(R-1*T+xr+uu)∨0≤ (R-1*T+xr+uu)-(4))
 (pluscut2:0≤ (-4)-(4*g-1*xr+rB)∨0≤ (4*g-1*xr+rB)-(0))
 (plusnnB:0≤ b)
 (plusnnI:0≤ i):
 0≤2*k-1*l-1*s+1*a-3*z+9*i-1*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 rcases e7 with e7|e7
 ·exact FQ.f11 frk0 0 ⟨K,a7,a9,bad62,e7,plusnnB,score62,trivial⟩
 ·rcases g2 with g2|g2
  ·rcases b9 with b9|b9
   ·rcases M with M|M
    ·exact FQ.f16 frk1 0 ⟨D,F,J,M,Q,a9,b9,bad62,c9,d4,d9,e7,g2,h,p,plusnnI,x,trivial⟩
    ·rcases pluscut10 with pluscut10|pluscut10
     ·exact FQ.f18 frk2 0 ⟨F,J,M,Q,U,V,bad62,c4,c6,d9,e2,e7,g2,pluscut10,plusnnI,score62,t,trivial⟩
     ·rcases pluscut2 with pluscut2|pluscut2
      ·rcases plusaug96 with plusaug96|plusaug96
       ·exact FQ.f16 frk1 1 ⟨J,Q,b9,bad62,e2,g2,l6,plusaug96,pluscut2,plusnnB,score62,trivial⟩
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusaug81 with plusaug81|plusaug81
         ·exact FQ.f12 frk3 0 ⟨F,J,K,U,bad62,d9,plusaug24,plusaug81,plusaug96,score62,t,trivial⟩
         ·exact FQ.f16 frk1 2 ⟨F,J,M,Q,a9,b9,bad62,c9,d4,d9,g2,h,plusaug81,plusnnI,t,trivial⟩
        ·exact FQ.f15 frk4 0 ⟨F,J,Q,U,a9,bad62,c9,d9,g2,h,plusaug24,plusaug96,plusnnI,t,trivial⟩
      ·rcases e5 with e5|e5
       ·exact FQ.f19 frk5 0 ⟨F,J,K,M,Q,a9,b9,bad62,c4,d0,d9,e2,e5,g2,pluscut2,plusnnB,score62,t,trivial⟩
       ·rcases n with n|n|n
        ·exact FQ.f15 frk4 1 ⟨F,J,Q,a9,bad62,c9,e2,e7,g2,h,n,p,plusnnI,t,trivial⟩
        ·exact FQ.f18 frk2 1 ⟨F,J,M,Q,a9,b9,bad62,c3,c9,d4,e2,g2,h,n,pluscut10,plusnnI,t,x,trivial⟩
        ·exact FQ.f19 frk5 1 ⟨F,J,K,M,Q,a9,b9,bad62,c3,c9,d4,e2,e5,g2,h,h3,n,t,trivial⟩
   ·rcases n with n|n|n
    ·exact FQ.f15 frk4 2 ⟨F,J,Q,a9,bad62,c9,e2,e7,g2,h,n,p,plusnnI,t,trivial⟩
    ·rcases M with M|M
     ·exact FQ.f15 frk4 3 ⟨F,J,M,Q,a9,bad62,c9,d4,e7,g2,h,n,plusnnI,t,x,trivial⟩
     ·exact FQ.f17 frk6 0 ⟨F,J,M,Q,a9,b9,bad62,c9,d4,e2,e7,g2,h,n,plusnnI,q,t,x,trivial⟩
    ·rcases C with C|C
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusaug81 with plusaug81|plusaug81
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·exact FQ.f18 frk2 2 ⟨C,F,J,Q,bad62,c9,d0,e7,g2,n,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI,score62,t,trivial⟩
         ·exact FQ.f17 frk6 1 ⟨J,Q,b9,bad62,c9,e2,e7,g2,plusaug0,plusaug81,plusnnB,plusnnI,q,score62,trivial⟩
         ·exact FQ.f2 frk7 0 ⟨plusaug0,plusaug24,trivial⟩
        ·exact FQ.f13 frk8 0 ⟨J,Q,bad62,c9,e7,g2,plusadv12,plusnnB,plusnnI,score62,trivial⟩
        ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
         ·exact FQ.f14 frk9 0 ⟨J,Q,bad62,c9,g2,plusadv12,plusaug0,plusnnB,plusnnI,score62,trivial⟩
         ·exact FQ.f17 frk6 2 ⟨J,Q,b9,bad62,c9,e2,e7,g2,plusadv12,plusaug0,plusaug81,plusnnB,plusnnI,score62,trivial⟩
         ·exact FQ.f2 frk7 1 ⟨plusaug0,plusaug24,trivial⟩
        ·exact FQ.f18 frk2 3 ⟨C,F,Q,a9,bad62,c9,d0,e7,g2,h,n,p,plusadv12,plusaug81,plusnnI,q,t,trivial⟩
       ·exact FQ.f18 frk2 4 ⟨F,J,Q,b9,bad62,c9,d0,d4,g2,h,n,p,plusaug81,plusnnI,q,score62,t,trivial⟩
      ·exact FQ.f18 frk2 5 ⟨C,F,J,Q,b9,bad62,c9,d0,e7,g2,n,p,plusaug24,plusnnB,plusnnI,q,score62,t,trivial⟩
     ·exact FQ.f17 frk6 3 ⟨C.1,C.2,F,J,K,Q,a9,b9,bad62,d9,e2,g2,p,plusnnB,q,score62,t,trivial⟩
  ·rcases n with n|n|n
   ·exact FQ.f12 frk3 1 ⟨F,J,K,bad62,e2,e7,h,n,p,plusnnI,t,trivial⟩
   ·exact FQ.f15 frk4 4 ⟨D,F,J,K,S,U,V,bad62,d9,e7,g2,h,n,plusnnI,t,x,trivial⟩
   ·rcases M with M|M
    ·rcases h6 with h6|h6
     ·exact FQ.f17 frk6 4 ⟨F,J,K,S,V,bad62,c3,d0,d4,e7,h,h6,n,p,plusnnI,t,trivial⟩
     ·exact FQ.f17 frk6 5 ⟨F,J,K,M,Q,V,bad62,c4,d0,d4,e7,h,h6,p,plusnnI,trivial⟩
    ·rcases C with C|C
     ·rcases plusaug81 with plusaug81|plusaug81
      ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·exact FQ.f15 frk4 5 ⟨C,F,J,K,M,bad62,e7,h,plusadv12,plusaug0,plusaug81,plusnnI,trivial⟩
        ·exact FQ.f14 frk9 1 ⟨F,J,K,M,V,bad62,e2,e7,h,p,plusadv12,plusnnI,trivial⟩
        ·exact FQ.f15 frk4 6 ⟨C,F,J,K,M,V,bad62,e2,h,p,plusadv12,plusaug0,plusaug81,plusnnI,trivial⟩
        ·exact FQ.f15 frk4 7 ⟨C,F,K,M,a9,bad62,e7,h,p,plusadv12,plusaug81,plusnnI,q,trivial⟩
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·exact FQ.f15 frk4 8 ⟨C,F,J,K,M,bad62,e7,h,plusadv12,plusaug2,plusaug81,plusnnI,trivial⟩
         ·exact FQ.f14 frk9 2 ⟨F,J,K,M,V,bad62,e2,e7,h,p,plusadv12,plusnnI,trivial⟩
         ·exact FQ.f15 frk4 9 ⟨C,F,J,K,M,V,bad62,e2,h,p,plusadv12,plusaug2,plusaug81,plusnnI,trivial⟩
         ·exact FQ.f15 frk4 10 ⟨C,F,K,a9,bad62,d9,e7,h,p,plusadv12,plusaug0,plusaug81,plusnnI,q,t,trivial⟩
        ·exact FQ.f14 frk9 3 ⟨C,F,J,K,M,bad62,e7,h,p,plusaug0,plusaug2,plusaug81,plusnnI,trivial⟩
        ·exact FQ.f1 frk10 0 ⟨plusaug0,plusaug2,trivial⟩
       ·rcases plusaug2 with plusaug2|plusaug2|plusaug2
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·exact FQ.f15 frk4 11 ⟨C,F,J,K,M,V,a9,bad62,e7,h,plusadv12,plusaug0,plusaug2,plusnnI,trivial⟩
         ·exact FQ.f14 frk9 4 ⟨F,J,K,M,V,bad62,e2,e7,h,p,plusadv12,plusnnI,trivial⟩
         ·exact FQ.f15 frk4 12 ⟨C,F,J,K,M,V,bad62,e7,h,p,plusadv12,plusaug0,plusaug2,plusnnI,trivial⟩
         ·exact FQ.f15 frk4 13 ⟨C,F,K,M,a9,bad62,d9,e7,h,p,plusadv12,plusaug0,plusnnI,q,t,trivial⟩
        ·exact FQ.f2 frk7 2 ⟨plusaug0,plusaug2,trivial⟩
        ·exact FQ.f14 frk9 5 ⟨C,F,J,K,M,a9,bad62,e2,h,p,plusaug0,plusaug2,plusnnI,trivial⟩
      ·rcases h6 with h6|h6
       ·exact FQ.f17 frk6 6 ⟨D,J,K,M,S,V,a9,bad62,c3,e7,h,h6,n,p,plusnnI,x,trivial⟩
       ·rcases h0 with h0|h0
        ·rcases plusaug95 with plusaug95|plusaug95
         ·exact FQ.f17 frk6 7 ⟨J,K,Q,V,bad62,c4,d0,d4,h0,h6,plusaug81,plusaug95,plusnnB,score62,trivial⟩
         ·exact FQ.f14 frk9 6 ⟨C,F,J,K,M,V,a9,bad62,d4,h,plusaug81,plusaug95,plusnnI,trivial⟩
        ·exact FQ.f14 frk9 7 ⟨C,F,J,K,M,V,a9,bad62,d4,h,h0,p,plusnnI,trivial⟩
     ·rcases pluscut10 with pluscut10|pluscut10
      ·exact FQ.f18 frk2 6 ⟨C.1,C.2,F,J,K,M,S,V,a9,bad62,c4,d4,e7,h,pluscut10,plusnnI,trivial⟩
      ·rcases h0 with h0|h0
       ·rcases plusaug95 with plusaug95|plusaug95
        ·exact FQ.f17 frk6 8 ⟨C.1,C.2,J,K,Q,a9,bad62,c3,g2,h0,plusaug95,pluscut10,plusnnB,score62,trivial⟩
        ·rcases b9 with b9|b9
         ·exact FQ.f16 frk1 3 ⟨C.1,C.2,F,J,K,M,S,a9,b9,bad62,d4,g2,h,plusaug95,plusnnI,trivial⟩
         ·exact FQ.f17 frk6 9 ⟨C.1,C.2,F,J,K,M,S,a9,b9,bad62,d4,g2,h,plusaug95,plusnnI,q,trivial⟩
       ·rcases plusaug0 with plusaug0|plusaug0|plusaug0
        ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
         ·exact FQ.f15 frk4 14 ⟨F,J,K,M,V,bad62,e2,h,h0,p,plusadv12,plusaug0,plusnnI,trivial⟩
         ·exact FQ.f18 frk2 7 ⟨C.1,C.2,F,M,Q,V,bad62,c3,e2,g2,h,h0,p,plusadv12,pluscut10,plusnnI,trivial⟩
         ·rcases b9 with b9|b9
          ·exact FQ.f16 frk1 4 ⟨C.1,C.2,F,J,K,M,b9,bad62,d4,e2,h,plusadv12,plusaug0,plusnnI,trivial⟩
          ·exact FQ.f17 frk6 10 ⟨C.1,C.2,F,J,K,M,S,b9,bad62,d4,g2,h,p,plusadv12,plusaug0,plusnnI,trivial⟩
         ·exact FQ.f12 frk3 2 ⟨K,a9,bad62,plusadv12,plusnnB,plusnnI,q,score62,trivial⟩
        ·rcases b9 with b9|b9
         ·exact FQ.f15 frk4 15 ⟨C.1,C.2,F,J,K,M,b9,bad62,d4,e2,h,h0,p,plusaug0,plusnnI,trivial⟩
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·exact FQ.f16 frk1 5 ⟨C.1,C.2,F,J,K,M,b9,bad62,d4,e2,h,h0,p,plusadv12,plusnnI,y,trivial⟩
          ·exact FQ.f18 frk2 8 ⟨C.1,C.2,F,M,Q,V,bad62,c3,e2,g2,h,h0,p,plusadv12,pluscut10,plusnnI,trivial⟩
          ·exact FQ.f16 frk1 6 ⟨C.1,C.2,F,J,K,M,a9,b9,bad62,d4,h,h0,p,plusadv12,plusaug0,plusnnI,trivial⟩
          ·exact FQ.f16 frk1 7 ⟨C.1,C.2,F,K,a9,b9,bad62,d4,d9,h0,p,plusadv12,plusaug0,plusnnI,q,score62,t,trivial⟩
        ·rcases b9 with b9|b9
         ·exact FQ.f16 frk1 8 ⟨C.1,C.2,F,J,K,M,S,a9,b9,bad62,g2,h,p,plusaug0,plusnnI,trivial⟩
         ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
          ·exact FQ.f16 frk1 9 ⟨C.1,C.2,F,J,K,M,b9,bad62,e2,h,h0,p,plusadv12,plusaug0,plusnnI,y,trivial⟩
          ·exact FQ.f19 frk5 2 ⟨C.1,C.2,F,M,Q,b9,bad62,c3,e2,g2,h,h0,p,plusadv12,plusaug0,pluscut10,plusnnI,q,trivial⟩
          ·exact FQ.f17 frk6 11 ⟨C.1,C.2,F,J,K,M,S,a9,b9,bad62,g2,h,p,plusadv12,plusaug0,plusnnI,trivial⟩
          ·exact FQ.f17 frk6 12 ⟨C.1,C.2,F,K,M,S,a9,bad62,d9,g2,h,p,plusadv12,plusaug0,plusnnI,q,t,trivial⟩

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r64hb (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .hb k l s a d o i b yy P R H T v):
 0≤2*k-1*l-1*s+1*a-3*(a%2)+9*i-1*b+2*yy+1*H+1*v:=by
 have score62:=row62j r pr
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine tree64hb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r20 r8;omega
 ·clear * - r18 r25 r43;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex nc;omega
 ·clear * - na nb nc nd ne nf ng;omega
 ·clear * - ex ey je na nb nc nd ne nf ng op we;omega
 ·clear * - ex ey je op r32 we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - r29 r44 r18 r0;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r32 r30 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
