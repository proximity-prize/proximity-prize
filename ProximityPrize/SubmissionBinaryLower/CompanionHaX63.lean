import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 3))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 2) (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 6))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr6:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.add (.sub (.v 7) (.v 8)) (.v 2)) (.mul 2 (.v 9))) (.v 10)) (.v 3)) (.mul 4 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr8:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 14))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 1))) (.v 15))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 7)) (.mul 2 (.v 8))) (.mul 10 (.v 16))) (.mul 3 (.v 2))) (.mul 6 (.v 9))) (.mul 2 (.v 10))) (.v 3)) (.mul 34 (.v 11))) (.mul 2 (.v 17))) (.mul 4 (.v 4))) (.v 0)) (.mul 2 (.v 5)))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 14)))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 4)) (.v 4)) (.v 1)) (.v 6))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 16))) (.v 10))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 2))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 3) (.v 4)) (.v 0)) (.v 5))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 8))
private noncomputable def fr21:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.add (.sub (.v 6) (.v 7)) (.v 1)) (.mul 2 (.v 8))) (.v 9)) (.v 2)) (.mul 4 (.v 10))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.k 0)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 0))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 0))) (.v 11))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.v 0)) (.v 5))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 6)))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 1)) (.mul 2 (.v 4))) (.mul 3 (.v 5))) (.v 6))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 2)) (.v 0))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 3) (.mul 2 (.v 1))) (.v 5)) (.mul 2 (.v 0)))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 7))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 4) (.v 5)) (.v 1)) (.v 6))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 8)) (.v 10)) (.mul 2 (.v 11))) (.mul 2 (.v 1))) (.mul 2 (.v 15)))
private noncomputable def fr39:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 9))) (.mul 3 (.v 10))) (.v 11))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 4)) (.v 1))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.v 1)) (.v 6))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 16))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr47:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 7)) (.mul 2 (.v 8))) (.mul 10 (.v 15))) (.mul 3 (.v 2))) (.mul 6 (.v 9))) (.mul 2 (.v 10))) (.v 3)) (.mul 34 (.v 11))) (.mul 2 (.v 16))) (.mul 4 (.v 4))) (.v 0)) (.mul 2 (.v 5)))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr49:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 15))) (.v 10))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 8) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 1)))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 17))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 7)) (.v 8)) (.mul 3 (.v 13))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 3 (.v 3))) (.mul 13 (.v 11))) (.v 14)) (.mul 6 (.v 4))) (.mul 3 (.v 5)))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 11)) (.v 0))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 7)) (.mul 2 (.v 8))) (.mul 10 (.v 13))) (.mul 3 (.v 2))) (.mul 6 (.v 9))) (.mul 2 (.v 10))) (.v 3)) (.mul 34 (.v 11))) (.mul 2 (.v 14))) (.mul 4 (.v 4))) (.v 0)) (.mul 2 (.v 5)))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 13))) (.v 10))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.add (.add (.sub (.neg (.k 4)) (.v 8)) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 1)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 10))) (.v 13))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 6)) (.v 7)) (.mul 3 (.v 14))) (.mul 2 (.v 1))) (.mul 2 (.v 8))) (.mul 3 (.v 2))) (.mul 13 (.v 10))) (.v 15)) (.mul 6 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 5))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 1) (.v 8)) (.v 9)) (.v 11)) (.v 0))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 0))) (.v 13))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 10))) (.mul 3 (.v 13)))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 1))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 4)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 14))) (.v 9))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.v 9)) (.mul 2 (.v 0)))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 2) (.v 9)) (.v 10)) (.v 12)) (.v 1))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 13 (.v 7)) (.mul 20 (.v 15))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 4 (.v 3))) (.mul 52 (.v 11))) (.mul 8 (.v 16))) (.mul 16 (.v 4))) (.mul 8 (.v 5)))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 9))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 1))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 1))) (.v 14))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 11))) (.mul 3 (.v 14)))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 13))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 10))) (.v 14))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 1))) (.mul 2 (.v 14)))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 16))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr86:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.add (.sub (.v 6) (.v 7)) (.v 2)) (.mul 2 (.v 8))) (.v 9)) (.v 3)) (.mul 4 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.v 6)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.mul 4 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 9)) (.v 4)) (.v 11)) (.v 1)) (.v 17))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 12))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 1))) (.mul 2 (.v 13)))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 17)) (.v 12)) (.v 16))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 15))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 10)) (.mul 2 (.v 12))) (.v 17)) (.mul 2 (.v 1))) (.v 18))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 16))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 4)) (.v 12)) (.v 17)) (.v 1)) (.mul 2 (.v 16))) (.v 6))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 18))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 6)) (.v 7)) (.mul 3 (.v 13))) (.mul 2 (.v 1))) (.mul 2 (.v 8))) (.mul 3 (.v 2))) (.mul 13 (.v 10))) (.v 14)) (.mul 6 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 9)) (.mul 2 (.v 11))) (.v 16)) (.mul 2 (.v 0))) (.v 17))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 9)) (.v 3)) (.v 11)) (.v 0)) (.v 15))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 9))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 3)) (.v 11)) (.v 16)) (.v 0)) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 17))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 11))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 10)) (.mul 2 (.v 12))) (.v 18)) (.mul 2 (.v 1))) (.v 19))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 17))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 4)) (.v 12)) (.v 18)) (.v 1)) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 17)) (.v 13)) (.v 16))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 19))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 19))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 7)) (.v 8)) (.mul 3 (.v 16))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 3 (.v 3))) (.mul 13 (.v 11))) (.v 17)) (.mul 6 (.v 4))) (.mul 3 (.v 5)))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 18))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 19)) (.v 13)) (.v 18))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 18))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 3 (.v 7)) (.v 8)) (.mul 3 (.v 15))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 3 (.v 3))) (.mul 13 (.v 11))) (.v 16)) (.mul 6 (.v 4))) (.mul 3 (.v 5)))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 19))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 17))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.neg (.v 4)) (.v 12)) (.v 19)) (.v 1)) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 18)) (.v 13)) (.v 17))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 8 (.v 0))) (.mul 2 (.v 16))) (.v 13))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 13 (.v 6)) (.mul 20 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 8))) (.mul 4 (.v 2))) (.mul 52 (.v 10))) (.mul 8 (.v 15))) (.mul 16 (.v 3))) (.mul 8 (.v 4)))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 16))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 10)) (.mul 2 (.v 12))) (.v 20)) (.mul 2 (.v 1))) (.v 21))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 19))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 4)) (.v 12)) (.v 20)) (.v 1)) (.mul 2 (.v 19))) (.v 6))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 18))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 21))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 10)) (.mul 2 (.v 12))) (.v 19)) (.mul 2 (.v 1))) (.v 20))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 8 (.v 1))) (.mul 2 (.v 17))) (.v 14))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 8)) (.v 10)) (.mul 2 (.v 11))) (.mul 2 (.v 1))) (.mul 2 (.v 14)))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 18))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 13)))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 4)) (.v 12)) (.v 19)) (.v 1)) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 20))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 1)) (.v 0))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 1))) (.mul 2 (.v 14)))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 7)) (.mul 2 (.v 2)))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 20))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 8 (.v 0))) (.mul 2 (.v 14))) (.v 13))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 3)) (.v 0))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 8)) (.v 3)) (.v 11)) (.v 16)) (.v 0)) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.add (.sub (.k 4) (.v 6)) (.mul 2 (.v 1)))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 14))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 17))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 18))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 10))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.add (.neg (.k 2)) (.v 9))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.sub (.k 4) (.v 4)) (.v 12)) (.v 18)) (.v 1)) (.mul 2 (.v 17))) (.v 6))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 1))) (.v 9)) (.mul 4 (.v 11))) (.mul 2 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.add (.sub (.k 8) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 15))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 9)) (.v 4)) (.v 11)) (.v 1)) (.v 16))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr166:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr167:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 16)) (.v 12)) (.v 15))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 6)) (.mul 2 (.v 3)))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 6)) (.mul 2 (.v 8))) (.v 13)) (.mul 2 (.v 0))) (.v 14))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 3))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 6))) (.mul 2 (.v 7))) (.mul 4 (.v 8))) (.mul 8 (.v 0))) (.mul 2 (.v 11))) (.v 10))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 4)) (.v 6)) (.mul 2 (.v 7))) (.mul 2 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.mul 2 (.v 1))) (.v 6)) (.mul 4 (.v 8))) (.mul 2 (.v 0))) (.mul 2 (.v 9)))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 6)) (.v 2)) (.v 8)) (.v 0)) (.v 12))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 8)) (.v 2)) (.v 8)) (.v 13)) (.v 0)) (.mul 2 (.v 12))) (.v 3))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 11))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 14))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 10))) (.v 15))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 9)) (.mul 2 (.v 11))) (.v 15)) (.mul 2 (.v 0))) (.v 16))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 8 (.v 0))) (.mul 2 (.v 13))) (.v 12))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 7)) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 9)) (.v 3)) (.v 11)) (.v 0)) (.v 14))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 3)) (.v 11)) (.v 15)) (.v 0)) (.mul 2 (.v 14))) (.v 5))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.neg (.v 16)) (.k 4))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 13))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 16))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 10)) (.mul 2 (.v 12))) (.v 17)) (.mul 2 (.v 1))) (.v 18))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.add (.sub (.v 4) (.v 1)) (.v 6))
private noncomputable def fr195:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.sub (.k 4) (.v 4)) (.v 12)) (.v 17)) (.v 1)) (.mul 2 (.v 16))) (.v 6))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 16)) (.v 13)) (.v 15))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 8)) (.v 7)) (.mul 2 (.v 2)))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 10)) (.mul 2 (.v 12))) (.v 21)) (.mul 2 (.v 1))) (.v 22))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 19))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 20))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.k 4)) (.v 4)) (.v 1)) (.v 6))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 4)) (.v 4)) (.v 12)) (.v 21)) (.v 1)) (.mul 2 (.v 20))) (.v 6))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.v 5) (.v 1)) (.v 4)) (.v 20)) (.v 13)) (.v 19))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 22))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr207:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 8)) (.mul 2 (.v 10))) (.v 15)) (.mul 2 (.v 0))) (.v 16))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 1))) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 8 (.v 0))) (.mul 2 (.v 13))) (.v 12))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 6)) (.v 8)) (.mul 2 (.v 9))) (.mul 2 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 10))) (.mul 2 (.v 0))) (.mul 2 (.v 11)))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 8)) (.v 3)) (.v 10)) (.v 0)) (.v 14))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 7))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.v 0)) (.v 4))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 8)) (.v 3)) (.v 10)) (.v 15)) (.v 0)) (.mul 2 (.v 14))) (.v 4))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.add (.sub (.k 8) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 13))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 16))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.neg (.v 6)) (.v 8)) (.mul 2 (.v 9))) (.mul 2 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr221:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.add (.sub (.v 5) (.v 6)) (.v 1)) (.mul 2 (.v 7))) (.v 8)) (.v 2)) (.mul 4 (.v 9))) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.k 0)
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.v 7))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 11))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.add (.sub (.v 3) (.v 0)) (.v 5))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 8))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 6)) (.mul 2 (.v 2)))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 9)) (.mul 2 (.v 11))) (.v 18)) (.mul 2 (.v 0))) (.v 19))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 9)) (.v 3)) (.v 11)) (.v 0)) (.v 17))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.add (.neg (.k 12)) (.v 3)) (.v 11)) (.v 18)) (.v 0)) (.mul 2 (.v 17))) (.v 5))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 19))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 10))) (.v 16))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.sub (.neg (.v 17)) (.k 4))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 9)) (.v 3)) (.v 11)) (.v 0)) (.v 15))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 1)) (.v 9)) (.mul 2 (.v 11))) (.v 16)) (.mul 2 (.v 0))) (.v 17))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.add (.neg (.k 4)) (.v 8))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.sub (.k 8) (.v 3)) (.v 11)) (.v 16)) (.v 0)) (.mul 2 (.v 15))) (.v 5))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.add (.neg (.k 12)) (.v 7)) (.mul 2 (.v 3)))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.k 2) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 8 (.v 1))) (.mul 2 (.v 18))) (.v 15))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.neg (.v 2)) (.v 10)) (.mul 2 (.v 12))) (.v 19)) (.mul 2 (.v 1))) (.v 20))
private noncomputable def fr240:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.sub (.k 4) (.v 4)) (.v 12)) (.v 19)) (.v 1)) (.mul 2 (.v 18))) (.v 6))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.v 20)
private noncomputable def fr242:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 2) (.v 10)) (.v 4)) (.v 12)) (.v 1)) (.v 20))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 21))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.neg (.v 4)) (.v 12)) (.v 21)) (.v 1)) (.mul 2 (.v 20))) (.v 6))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[20,88,22,60,60,8,34,6,12,5,5,4,6,8,60,22,20]⟩,⟨[fr0,fr2,fr37,fr45,fr33,fr46,fr6,fr7,fr8,fr47,fr12,fr48,fr42,fr49,fr43,fr50,fr51],[11,6,12,6,4,8,7,3,6,1,3,2,12,5,24,3,6]⟩,⟨[fr0,fr82,fr2,fr83,fr84,fr85,fr33,fr20,fr86,fr87,fr88,fr41,fr67,fr89,fr90,fr27,fr91,fr43,fr92],[16,10,6,5,12,6,6,16,6,4,12,8,2,4,1,14,12,8,6]⟩,⟨[fr98,fr99,fr100,fr19,fr64,fr21,fr101,fr102,fr103,fr69,fr57,fr26,fr104,fr105,fr106,fr72,fr107],[4,4,12,12,24,12,6,24,4,3,4,24,12,28,6,1,12]⟩,⟨[fr98,fr62,fr99,fr100,fr63,fr64,fr21,fr101,fr102,fr69,fr57,fr104,fr108,fr106,fr107],[2,6,2,4,4,8,6,2,8,1,2,4,6,3,4]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[20,88,22,60,60,8,34,6,12,5,5,4,6,8,60,22,20]⟩,⟨[fr0,fr2,fr37,fr45,fr33,fr46,fr6,fr7,fr8,fr47,fr12,fr48,fr42,fr49,fr43,fr50,fr51],[11,6,12,6,4,8,7,3,6,1,3,2,12,5,24,3,6]⟩,⟨[fr0,fr82,fr2,fr83,fr84,fr85,fr33,fr20,fr86,fr87,fr88,fr41,fr67,fr89,fr90,fr27,fr91,fr43,fr92],[16,10,6,5,12,6,6,16,6,4,12,8,2,4,1,14,12,8,6]⟩,⟨[fr60,fr62,fr100,fr148,fr149,fr65,fr150,fr21,fr101,fr102,fr151,fr26,fr152,fr153,fr72,fr154,fr107],[5,4,4,1,3,2,8,2,4,8,4,4,4,3,1,10,4]⟩,⟨[fr98,fr18,fr99,fr100,fr21,fr101,fr160,fr102,fr151,fr57,fr161,fr26,fr104,fr27,fr108,fr106,fr162,fr107],[2,3,14,8,3,12,2,16,4,2,10,8,8,6,12,3,3,8]⟩,⟨[fr62,fr100,fr63,fr148,fr149,fr1,fr21,fr101,fr160,fr102,fr33,fr224,fr225,fr27,fr152,fr108,fr226,fr154,fr107],[2,20,24,4,2,11,1,22,1,40,1,4,34,10,20,62,1,8,20]⟩,⟨[fr18,fr62,fr231,fr100,fr63,fr148,fr149,fr1,fr21,fr102,fr166,fr55,fr69,fr27,fr152,fr232,fr165,fr154],[5,10,5,7,2,2,1,1,5,4,3,8,4,1,2,7,4,4]⟩,⟨[fr233,fr98,fr62,fr99,fr19,fr234,fr21,fr55,fr69,fr57,fr235,fr13,fr106,fr236,fr165],[8,2,2,2,4,4,6,2,1,2,8,4,3,4,18]⟩,⟨[fr3,fr54,fr109,fr4,fr135,fr136,fr33,fr6,fr67,fr47,fr138,fr48,fr194,fr49,fr237,fr51],[36,1,35,36,8,4,16,19,16,1,8,2,36,5,9,16]⟩,⟨[fr18,fr62,fr231,fr100,fr63,fr148,fr149,fr1,fr21,fr102,fr166,fr55,fr69,fr104,fr27,fr232,fr165,fr154],[5,10,5,7,2,2,1,1,5,4,3,8,4,2,1,7,4,4]⟩]
private theorem frk0:FQ.allOk 18 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27],[2,2,4,8,2,8,2,1,1,4,6]⟩,⟨[fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27],[2,2,4,8,2,8,2,1,1,4,6]⟩,⟨[fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27],[2,2,4,8,2,8,2,1,1,4,6]⟩,⟨[fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27],[2,2,4,8,2,8,2,1,1,4,6]⟩,⟨[fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27],[2,2,4,8,2,8,2,1,1,4,6]⟩,⟨[fr219,fr18,fr62,fr220,fr65,fr173,fr221,fr151,fr222,fr165,fr216,fr223],[2,1,2,1,2,2,1,4,2,6,1,2]⟩]
private theorem frk1:FQ.allOk 12 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr28,fr29,fr30,fr1,fr31,fr32,fr33,fr34,fr35],[2,1,5,5,4,1,4,2,5]⟩,⟨[fr28,fr29,fr30,fr1,fr31,fr32,fr33,fr34,fr35],[2,1,5,5,4,1,4,2,5]⟩,⟨[fr28,fr29,fr30,fr1,fr31,fr32,fr33,fr34,fr35],[2,1,5,5,4,1,4,2,5]⟩,⟨[fr28,fr29,fr30,fr1,fr31,fr32,fr33,fr34,fr35],[2,1,5,5,4,1,4,2,5]⟩]
private theorem frk2:FQ.allOk 8 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr36,fr2,fr37,fr38,fr39,fr40,fr33,fr6,fr7,fr41,fr8,fr12,fr42,fr15,fr43,fr44],[8,8,6,12,4,1,1,1,6,2,4,4,2,12,7,28,1]⟩,⟨[fr0,fr36,fr2,fr37,fr38,fr39,fr40,fr33,fr6,fr7,fr41,fr57,fr73,fr12,fr42,fr15,fr43,fr44],[8,8,6,12,4,1,1,1,6,2,4,4,4,2,12,7,28,1]⟩,⟨[fr2,fr74,fr54,fr37,fr75,fr39,fr76,fr77,fr6,fr78,fr79,fr57,fr80,fr81,fr48,fr42,fr15,fr49],[22,4,16,44,16,12,2,88,30,88,18,3,5,8,16,44,66,20]⟩,⟨[fr0,fr36,fr2,fr37,fr38,fr39,fr40,fr33,fr6,fr7,fr41,fr8,fr12,fr42,fr15,fr43,fr44],[8,8,6,12,4,1,1,1,6,2,4,4,2,12,7,28,1]⟩,⟨[fr60,fr0,fr61,fr18,fr62,fr63,fr125,fr126,fr21,fr55,fr67,fr69,fr10,fr70,fr27,fr71,fr127],[1,2,2,10,26,26,5,1,20,10,6,5,10,26,2,13,10]⟩,⟨[fr60,fr61,fr18,fr19,fr125,fr126,fr21,fr22,fr55,fr66,fr67,fr69,fr10,fr26,fr27,fr71,fr72,fr127],[4,8,58,140,28,6,106,280,56,1,33,28,56,140,6,72,2,56]⟩,⟨[fr0,fr36,fr2,fr37,fr38,fr39,fr40,fr33,fr6,fr7,fr41,fr57,fr73,fr12,fr42,fr15,fr43,fr44],[8,8,6,12,4,1,1,1,6,2,4,4,4,2,12,7,28,1]⟩,⟨[fr0,fr82,fr83,fr163,fr33,fr86,fr87,fr164,fr165,fr166,fr67,fr90,fr161,fr27,fr167,fr168],[8,2,1,4,4,2,2,4,2,2,2,1,8,6,4,2]⟩,⟨[fr18,fr62,fr183,fr184,fr63,fr185,fr186,fr187,fr1,fr21,fr188,fr161,fr189,fr27,fr108,fr190,fr191],[1,2,1,11,10,2,1,1,5,1,20,16,10,5,28,11,5]⟩,⟨[fr206,fr18,fr207,fr208,fr209,fr187,fr93,fr210,fr211,fr212,fr213,fr214,fr215,fr108,fr216,fr217,fr218],[3,6,12,1,2,10,16,2,24,16,12,6,12,24,3,12,12]⟩]
private theorem frk3:FQ.allOk 17 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr52,fr53,fr3,fr54,fr37,fr5,fr6,fr55,fr56,fr57,fr42,fr15,fr58,fr43,fr59],[2,18,34,2,60,20,76,2,2,22,60,52,37,154,17]⟩,⟨[fr52,fr53,fr3,fr54,fr37,fr5,fr6,fr55,fr56,fr57,fr42,fr15,fr58,fr43,fr59],[2,18,34,2,60,20,76,2,2,22,60,52,37,154,17]⟩,⟨[fr52,fr53,fr3,fr54,fr37,fr5,fr6,fr55,fr56,fr57,fr42,fr15,fr58,fr43,fr59],[2,18,34,2,60,20,76,2,2,22,60,52,37,154,17]⟩,⟨[fr169,fr170,fr171,fr172,fr173,fr1,fr174,fr175,fr176,fr177,fr178,fr179,fr180,fr181,fr182],[12,12,2,1,2,6,14,1,24,20,6,12,36,6,12]⟩,⟨[fr52,fr53,fr3,fr54,fr37,fr5,fr6,fr55,fr56,fr57,fr42,fr15,fr58,fr43,fr59],[2,18,34,2,60,20,76,2,2,22,60,52,37,154,17]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr60,fr0,fr61,fr62,fr63,fr64,fr65,fr21,fr55,fr66,fr67,fr68,fr69,fr10,fr70,fr27,fr71],[4,4,4,20,20,16,4,16,8,3,4,1,4,4,20,4,6]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr60,fr18,fr19,fr64,fr21,fr22,fr55,fr66,fr68,fr69,fr26,fr72],[2,2,4,4,2,8,2,1,1,1,4,1]⟩]
private theorem frk6:FQ.allOk 14 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr36,fr2,fr93,fr94,fr37,fr75,fr38,fr33,fr6,fr7,fr73,fr95,fr12,fr42,fr96,fr50,fr97],[4,2,1,2,2,2,2,1,2,1,1,2,4,1,4,2,1,2]⟩,⟨[fr0,fr36,fr155,fr3,fr156,fr37,fr38,fr84,fr5,fr6,fr7,fr41,fr57,fr157,fr12,fr158,fr159,fr113,fr43,fr146],[4,2,26,8,14,14,1,2,12,12,1,16,22,4,11,32,14,2,80,3]⟩,⟨[fr0,fr192,fr2,fr3,fr109,fr4,fr163,fr193,fr33,fr6,fr7,fr57,fr12,fr194,fr15,fr195,fr196,fr197,fr43,fr198],[12,14,4,2,16,6,6,10,12,4,3,8,4,16,4,10,6,10,16,7]⟩]
private theorem frk7:FQ.allOk 19 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr36,fr2,fr3,fr109,fr110,fr75,fr38,fr84,fr5,fr6,fr7,fr111,fr12,fr42,fr112,fr113,fr114],[4,6,3,8,2,4,10,3,2,2,5,1,10,2,4,4,2,4]⟩,⟨[fr0,fr36,fr115,fr116,fr2,fr37,fr75,fr38,fr39,fr117,fr5,fr46,fr6,fr7,fr12,fr13,fr42,fr118,fr16,fr43,fr114],[8,18,18,8,8,52,18,9,2,4,8,50,40,2,11,8,52,4,12,126,22]⟩,⟨[fr0,fr119,fr120,fr2,fr121,fr37,fr75,fr122,fr5,fr46,fr6,fr7,fr57,fr12,fr48,fr42,fr123,fr124,fr49,fr43,fr50],[12,22,2,9,14,22,4,6,2,26,17,3,26,13,2,8,14,6,3,72,1]⟩,⟨[fr18,fr62,fr99,fr227,fr63,fr125,fr149,fr126,fr21,fr101,fr228,fr69,fr10,fr224,fr27,fr71,fr229,fr165,fr72,fr127,fr230],[108,216,32,44,48,32,16,12,156,2,88,21,96,4,20,120,44,80,1,64,44]⟩]
private theorem frk8:FQ.allOk 20 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr36,fr2,fr128,fr37,fr38,fr129,fr6,fr7,fr73,fr130,fr11,fr12,fr13,fr42,fr131,fr15,fr16,fr43,fr132,fr133],[11,4,10,4,20,2,2,11,3,6,8,1,2,2,24,4,8,5,32,2,4]⟩,⟨[fr0,fr242,fr116,fr2,fr243,fr37,fr238,fr38,fr200,fr5,fr46,fr6,fr7,fr57,fr12,fr13,fr42,fr244,fr15,fr204,fr16,fr43,fr132],[92,190,22,81,118,210,4,2,46,14,198,161,23,208,104,22,92,118,32,46,33,656,8]⟩]
private theorem frk9:FQ.allOk 22 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr2,fr54,fr134,fr37,fr135,fr136,fr76,fr33,fr6,fr137,fr78,fr67,fr47,fr138,fr48,fr42,fr139,fr49,fr50,fr51,fr140],[72,4,36,144,28,14,4,20,92,72,216,2,4,19,40,180,36,60,9,56,36]⟩,⟨[fr0,fr36,fr134,fr38,fr122,fr5,fr40,fr6,fr7,fr142,fr143,fr137,fr41,fr144,fr42,fr139,fr15,fr124,fr145,fr146,fr44,fr147],[8,10,16,5,4,2,22,2,2,22,3,36,16,24,16,16,14,4,16,6,22,16]⟩,⟨[fr0,fr36,fr2,fr3,fr37,fr238,fr38,fr200,fr6,fr7,fr201,fr57,fr11,fr12,fr13,fr202,fr15,fr204,fr16,fr43,fr132],[7,3,10,8,8,1,2,4,11,2,4,4,1,2,2,8,6,4,5,24,2]⟩,⟨[fr0,fr119,fr120,fr2,fr3,fr121,fr37,fr122,fr239,fr6,fr7,fr57,fr12,fr48,fr158,fr240,fr124,fr241,fr49,fr43,fr198],[4,26,4,4,4,4,14,2,10,16,1,12,6,4,24,14,2,10,6,60,1]⟩,⟨[fr0,fr36,fr242,fr116,fr2,fr37,fr238,fr38,fr200,fr33,fr46,fr6,fr7,fr12,fr13,fr42,fr204,fr16,fr43,fr50,fr132,fr147],[24,41,28,10,35,88,7,24,12,4,82,65,6,20,10,88,12,15,216,4,14,40]⟩]
private theorem frk10:FQ.allOk 21 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr141,fr105,fr1],[1,1,1]⟩]
private theorem frk11:FQ.allOk 2 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr36,fr2,fr199,fr37,fr38,fr200,fr129,fr33,fr6,fr7,fr201,fr11,fr12,fr13,fr202,fr144,fr203,fr15,fr204,fr16,fr43,fr132,fr205],[11,2,8,2,10,1,6,4,2,9,3,10,1,1,2,12,8,2,10,6,5,16,4,2]⟩]
private theorem frk12:FQ.allOk 23 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree63haX {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0≤ i)
 (j:0≤ b)
 (x:0≤ -i+e)
 (b1:0≤ 1-e)
 (B:0≤ H)
 (N:0≤ 1-i-H)
 (b5:0≤ a)
 (I:0≤ a-z)
 (d0:0≤ z)
 (b0:0≤ 1-z)
 (e4:0≤ m)
 (d5:0≤ 2*o+4*g-m)
 (C:0≤ k+2*i-m)
 (g5:0≤ -2*d+o)
 (p:0≤ 1+2*d-o)
 (a2:0≤ -a-2*d+3*o+i)
 (E:0≤ g)
 (t:0≤ yy)
 (q:0≤ -l+2*s-o)
 (L:0≤ k+3*i+T)
 (a1:0≤ -l+2*i∨0≤ -l-o+2*i-2*g+2*m)
 (e5:0≤ -2*l+4*i+3*m)
 (W:0≤ a+d-o+R+g∨0≤ 2+2*a+4*d-2*o+2*i+4*R+8*g-2*e-m)
 (c0:0≤ -k+2*a+4*R-4*H+2*xr)
 (M:0≤ k-2*a-4*R+4*H-2*xr)
 (c2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (h:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (Q:0≤ a-o+2*R-T-2*g+uu)
 (a5:0≤ -a+o-2*R+T+2*g-uu)
 (F:0≤ a-o-yy+R-g+zz)
 (c4:0≤ -a+o+yy-R+g-zz)
 (d4:0≤ -xr+yr∨0≤ yr)
 (c1:0≤ -xr∨0≤ -yr)
 (y:0≤ yr-uu∨0≤ yr-zz)
 (J:0≤ 2+yy+v-g)
 (g0:0≤ 10*k-2*l-10*s+3*a+6*d-2*o-z+34*i-2*b+4*yy+H+2*v)
 (G:0≤ 3*k-l-3*s+2*a+2*d-3*z+13*i-b+6*yy+3*v)
 (a6:0≤ 13*k-20*s+6*a+12*d-4*z+52*i-8*b+16*yy+8*v)
 (S:0≤ 2-rA)
 (V:0≤ yy+v-g+rA)
 (a3:0≤ 2-rE)
 (f7:0≤ -xr∨0≤ -2+xr)
 (c8:0≤ yy-g∨0≤ -2-yy+g)
 (b6:0≤ -1-d∨0≤ d)
 (m1:0≤ 3-d∨0≤ -4+d)
 (n:0≤ -4+yy-g+rA∨0≤ -yy+g-rA)
 (P:0≤ -i∨0≤ -1+i)
 (w8:0≤ l-2*a-o-2*g∨0≤ -4-l+2*a+o+2*g)
 (j5:0≤ yy-g+rA∨0≤ -4-yy+g-rA)
 (k7:0≤ 1-d∨0≤ -2+d)
 (u0:0≤ 8-k+2*z∨0≤ -12+k-2*z)
 (v5:0≤ 4-k+2*a∨0≤ -8+k-2*a)
 (n0:0≤ -4+yy-R+T-g+2*zz+rA∨0≤ -yy+R-T+g-2*zz-rA)
 (p0:0≤ -8+yy-R+T-g+2*zz+rA∨0≤ 4-yy+R-T+g-2*zz-rA)
 (s9:0≤ -12+yy-R+T-g+2*zz+rA∨0≤ 8-yy+R-T+g-2*zz-rA)
 (plush1:0≤ v-g+yy+zz-xr+rE)
 (plusred:0≤ -g∨0≤ -yy)
 (plusumn:0≤ -uu-4∨0≤ uu):
 0≤k-l+a+2*d-o-z+4*i+4*yy+2*v:=by
 by_contra! bad62
 rcases W with W|W
 ·rcases d4 with d4|d4
  ·rcases n with n|n
   ·exact FQ.f18 frk0 0 ⟨B,E,I,J,S,b0,bad62,c0,d4,d5,e4,g0,h,j,n,p,q,trivial⟩
   ·rcases w8 with w8|w8
    ·rcases b6 with b6|b6
     ·rcases c8 with c8|c8
      ·exact FQ.f12 frk1 0 ⟨C,I,V,b6,bad62,c8,d5,e4,e5,n,p,trivial⟩
      ·rcases a1 with a1|a1
       ·exact FQ.f8 frk2 0 ⟨a1,a2,b1,b5,c8,p,t,w8,x,trivial⟩
       ·exact FQ.f17 frk3 0 ⟨B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,h,n,p,t,x,trivial⟩
     ·exact FQ.f18 frk0 1 ⟨B,I,V,b1,b5,b6,bad62,c0,d4,g0,h,j,n,q,t,w8,x,trivial⟩
    ·exact FQ.f15 frk4 0 ⟨C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8,trivial⟩
  ·rcases n with n|n
   ·exact FQ.f16 frk5 0 ⟨C,E,G,J,S,W,b0,bad62,d4,d5,e4,e5,h,j,n,p,q,trivial⟩
   ·rcases w8 with w8|w8
    ·rcases a1 with a1|a1
     ·rcases c8 with c8|c8
      ·exact FQ.f14 frk6 0 ⟨C,I,V,W,bad62,c8,d4,d5,e5,h,n,w8,trivial⟩
      ·exact FQ.f8 frk2 1 ⟨a1,a2,b1,b5,c8,p,t,w8,x,trivial⟩
     ·rcases b6 with b6|b6
      ·rcases f7 with f7|f7
       ·rcases c8 with c8|c8
        ·exact FQ.f12 frk1 1 ⟨C,I,V,b6,bad62,c8,d5,e4,e5,n,p,trivial⟩
        ·exact FQ.f17 frk3 1 ⟨B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,f7,h,n,p,t,x,trivial⟩
       ·rcases c8 with c8|c8
        ·exact FQ.f17 frk3 2 ⟨I,M,N,V,W,a2,a6,b6,bad62,c8,d5,e4,e5,f7,j,n,p,q,trivial⟩
        ·exact FQ.f18 frk0 2 ⟨B,C,I,a1,a3,b1,b5,b6,bad62,c0,c4,c8,d4,f7,h,p,plush1,t,x,trivial⟩
      ·rcases n0 with n0|n0
       ·rcases y with y|y
        ·rcases P with P|P
         ·rcases c1 with c1|c1
          ·exact FQ.f19 frk7 0 ⟨B,C,I,P,Q,V,W,a1,b5,bad62,c0,c1,c4,h,n,n0,w8,y,trivial⟩
          ·rcases plusred with plusred|plusred
           ·exact FQ.f18 frk0 3 ⟨G,P,Q,V,W,bad62,c1,c4,g5,h,j,n,n0,plusred,q,w8,y,trivial⟩
           ·exact FQ.f18 frk0 4 ⟨G,J,P,Q,S,W,bad62,c1,c4,h,j,n0,plusred,q,y,trivial⟩
         ·exact FQ.f20 frk8 0 ⟨B,C,I,J,P,Q,W,a1,a3,b0,bad62,c0,c4,h,n,n0,plush1,y,trivial⟩
        ·exact FQ.f20 frk8 1 ⟨B,C,F,G,I,V,W,a1,a2,a3,b0,b6,bad62,c0,h,j,n,plush1,q,t,y,trivial⟩
       ·exact FQ.f20 frk8 2 ⟨B,F,G,I,L,V,W,a3,b0,b6,bad62,c0,d4,h,j,n,n0,plush1,q,t,w8,trivial⟩
    ·exact FQ.f15 frk4 1 ⟨C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8,trivial⟩
 ·rcases d4 with d4|d4
  ·rcases n with n|n
   ·exact FQ.f18 frk0 5 ⟨B,E,I,J,S,b0,bad62,c0,d4,d5,e4,g0,h,j,n,p,q,trivial⟩
   ·rcases w8 with w8|w8
    ·rcases b6 with b6|b6
     ·rcases c8 with c8|c8
      ·exact FQ.f12 frk1 2 ⟨C,I,V,b6,bad62,c8,d5,e4,e5,n,p,trivial⟩
      ·rcases a1 with a1|a1
       ·exact FQ.f8 frk2 2 ⟨a1,a2,b1,b5,c8,p,t,w8,x,trivial⟩
       ·exact FQ.f17 frk3 3 ⟨B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,h,n,p,t,x,trivial⟩
     ·exact FQ.f18 frk0 6 ⟨B,I,V,b1,b5,b6,bad62,c0,d4,g0,h,j,n,q,t,w8,x,trivial⟩
    ·exact FQ.f15 frk4 2 ⟨C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8,trivial⟩
  ·rcases n with n|n
   ·exact FQ.f17 frk3 4 ⟨C,E,G,I,J,S,W,a6,bad62,d4,e4,h,j,n,p,q,x,trivial⟩
   ·rcases w8 with w8|w8
    ·rcases a1 with a1|a1
     ·rcases c8 with c8|c8
      ·exact FQ.f17 frk3 5 ⟨C,G,I,V,W,a6,bad62,c8,d4,d5,e4,h,j,n,p,q,w8,x,trivial⟩
      ·exact FQ.f8 frk2 3 ⟨a1,a2,b1,b5,c8,p,t,w8,x,trivial⟩
     ·rcases b6 with b6|b6
      ·rcases f7 with f7|f7
       ·rcases c8 with c8|c8
        ·exact FQ.f12 frk1 3 ⟨C,I,V,b6,bad62,c8,d5,e4,e5,n,p,trivial⟩
        ·exact FQ.f17 frk3 6 ⟨B,C,I,V,a1,a2,b1,b5,bad62,c0,c8,d4,f7,h,n,p,t,x,trivial⟩
       ·rcases c8 with c8|c8
        ·exact FQ.f12 frk1 4 ⟨C,I,V,b6,bad62,c8,d5,e4,e5,n,p,trivial⟩
        ·exact FQ.f18 frk0 7 ⟨B,C,I,a1,a3,b1,b5,b6,bad62,c0,c4,c8,d4,f7,h,p,plush1,t,x,trivial⟩
      ·rcases n0 with n0|n0
       ·rcases y with y|y
        ·rcases c1 with c1|c1
         ·exact FQ.f22 frk9 0 ⟨B,C,I,Q,V,a1,b1,bad62,c0,c1,c4,g0,h,j,n,n0,p,q,t,x,y,trivial⟩
         ·rcases c8 with c8|c8
          ·exact FQ.f21 frk10 0 ⟨I,N,Q,V,W,a1,a6,b5,bad62,c4,c8,d4,g0,h,j,n,n0,q,w8,x,y,trivial⟩
          ·rcases plusred with plusred|plusred
           ·exact FQ.f2 frk11 0 ⟨c8,plusred,t,trivial⟩
           ·rcases v5 with v5|v5
            ·rcases k7 with k7|k7
             ·exact FQ.f21 frk10 1 ⟨B,C,Q,a1,a3,b0,b1,bad62,c0,c1,c2,c4,c8,k7,n,n0,p,plush1,plusred,v5,x,y,trivial⟩
             ·rcases p0 with p0|p0
              ·exact FQ.f18 frk0 8 ⟨C,J,Q,W,a1,b0,b1,bad62,c1,c4,c8,n,p0,v5,w8,x,y,trivial⟩
              ·exact FQ.f19 frk7 1 ⟨B,C,F,J,L,V,a1,a3,b0,bad62,c0,c8,d4,g5,h,k7,p0,plush1,t,v5,trivial⟩
            ·rcases k7 with k7|k7
             ·rcases P with P|P
              ·rcases u0 with u0|u0
               ·exact FQ.f18 frk0 9 ⟨G,I,P,Q,bad62,c1,c2,c4,c8,j,k7,n,n0,p,plusred,q,u0,y,trivial⟩
               ·exact FQ.f17 frk3 7 ⟨B,C,a1,a3,b5,bad62,c0,c4,d0,d3,d4,h,k7,p,plush1,u0,trivial⟩
              ·rcases j5 with j5|j5
               ·rcases p0 with p0|p0
                ·exact FQ.f15 frk4 3 ⟨Q,S,W,a1,b1,b5,c1,c2,c4,k7,p,p0,plusred,x,y,trivial⟩
                ·rcases plusumn with plusumn|plusumn
                 ·exact FQ.f17 frk3 8 ⟨I,J,L,Q,S,W,a1,b1,b5,bad62,c4,k7,n0,p,plusred,plusumn,x,trivial⟩
                 ·exact FQ.f19 frk7 2 ⟨B,F,I,J,P,S,a3,a5,b5,bad62,c0,d4,h,j5,p,p0,plush1,plusumn,t,v5,trivial⟩
               ·exact FQ.f23 frk12 0 ⟨B,C,I,Q,V,a1,a3,b1,b5,bad62,c0,c4,g0,h,j,j5,k7,n0,p,plush1,q,t,x,y,trivial⟩
             ·rcases p0 with p0|p0
              ·rcases u0 with u0|u0
               ·rcases m1 with m1|m1
                ·exact FQ.f17 frk3 9 ⟨C,I,Q,W,a1,b1,c1,c2,c4,m1,n,p,p0,plusred,u0,x,y,trivial⟩
                ·exact FQ.f12 frk1 5 ⟨C,I,J,a1,b0,b1,bad62,c8,m1,t,u0,x,trivial⟩
               ·rcases j5 with j5|j5
                ·rcases m1 with m1|m1
                 ·exact FQ.f18 frk0 10 ⟨J,Q,S,W,a1,b5,bad62,c1,c2,c4,d0,j5,m1,p,p0,plusred,u0,x,y,trivial⟩
                 ·rcases P with P|P
                  ·rcases s9 with s9|s9
                   ·exact FQ.f20 frk8 3 ⟨I,J,P,Q,S,W,a1,a6,bad62,c1,c4,h,j,j5,p,q,s9,t,w8,x,y,trivial⟩
                   ·rcases plusumn with plusumn|plusumn
                    ·exact FQ.f18 frk0 11 ⟨I,J,L,Q,S,W,a1,b5,bad62,c4,d3,d4,h,p,p0,plusumn,t,x,trivial⟩
                    ·exact FQ.f18 frk0 12 ⟨F,G,J,P,V,a5,bad62,d4,h,j,m1,plusumn,q,s9,t,trivial⟩
                  ·exact FQ.f18 frk0 13 ⟨J,N,P,S,W,a1,b5,bad62,d4,g0,h,j,j5,q,u0,x,trivial⟩
                ·exact FQ.f21 frk10 2 ⟨B,C,I,J,V,W,a1,a3,bad62,c0,c4,d4,g0,h,j,j5,p,plush1,q,t,x,trivial⟩
              ·rcases plusumn with plusumn|plusumn
               ·exact FQ.f18 frk0 14 ⟨I,J,L,Q,S,W,a1,b5,bad62,c4,d3,d4,h,n0,p,plusumn,t,x,trivial⟩
               ·exact FQ.f21 frk10 3 ⟨B,F,G,I,J,L,V,a3,a5,bad62,c0,d4,h,j,k7,p0,plush1,plusumn,q,t,v5,trivial⟩
        ·exact FQ.f21 frk10 4 ⟨B,C,F,G,I,V,W,a1,a3,b5,b6,bad62,c0,h,j,n,plush1,q,t,w8,x,y,trivial⟩
       ·exact FQ.f22 frk9 1 ⟨B,F,G,I,L,V,W,a1,a3,b0,b6,bad62,c0,d4,h,j,n,n0,p,plush1,q,t,x,trivial⟩
    ·exact FQ.f15 frk4 4 ⟨C,G,J,N,V,b0,bad62,e4,g0,j,n,p,q,t,w8,trivial⟩

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r63haX (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .ha k l s a d o i b yy P R H T v)
 (det0:BonusSite63 .ha false (k+4*H) o l a g yy R T v fee):
 0≤k-l+a+2*d-o-(a%2)+4*i+4*yy+2*v:=by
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=det0
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[detail63,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine tree63haX (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r18 r44 r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - r45;omega
 ·clear * - r38;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r18 r19 r41 r43 r8;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - ty;omega
 ·clear * - tz;omega
 ·clear * - tw;omega
 ·clear * - ex ey je op we;omega
 ·clear * - pa;omega
 ·clear * - pc;omega
 ·clear * - pe;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ex ey je op we;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - na nb nc nd ne nf;omega
 ·clear * - ;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - ex ey je na nb nc nd ne nf op we;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear * - red;omega
 ·clear * - r32 r30 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
