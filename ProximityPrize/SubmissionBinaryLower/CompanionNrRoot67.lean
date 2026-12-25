import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 0))) (.v 2))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 3))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr7:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 4))) (.mul 1 (.v 1))) (.mul 1 (.v 5))) (.mul 3 (.v 6))) (.mul 1 (.v 7))) (.mul 19 (.v 0))) (.mul 7 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 5 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 9) (.v 12)) (.v 14)) (.v 15)) (.v 16))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 7))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.v 5))) (.mul 2 (.v 16)))
private noncomputable def fr13:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 0))) (.v 11))
private noncomputable def fr14:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 0))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 6)) (.v 9)) (.v 10)) (.v 14)) (.v 15))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 5)) (.v 6))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 0)) (.v 1)) (.v 2)) (.v 3))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 4)) (.v 8))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr23:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.mul 1 (.v 11))) (.mul 3 (.v 7))) (.mul 1 (.v 12))) (.mul 19 (.v 4))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 5))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 12))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 9)) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 2 (.v 17)))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 4))) (.v 15))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 0))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 6)) (.v 7)) (.v 0)) (.v 14)) (.v 2)) (.v 3))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 1))) (.v 2))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.v 7))
private noncomputable def fr38:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 3 (.v 6))) (.mul 1 (.v 4))) (.mul 19 (.v 3))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 4 (.v 5))) (.mul 5 (.v 1))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 13) (.v 15)) (.v 0)) (.v 17))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 3))) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 0)) (.v 17))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 4))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 2))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 14)) (.v 1)) (.v 18))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 18))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 4))
private noncomputable def fr49:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 3 (.v 6))) (.mul 1 (.v 12))) (.mul 19 (.v 3))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 5))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 0)) (.v 18))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 0)) (.v 18))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 12))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 1)) (.v 19))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 19))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 0))) (.v 2))
private noncomputable def fr58:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 1 (.v 6))) (.mul 3 (.v 7))) (.mul 1 (.v 8))) (.mul 19 (.v 0))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr59:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 6))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 13)) (.v 15)) (.v 16))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.v 15)) (.v 16))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 8))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 0))) (.v 12))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 11)) (.v 12)) (.v 17))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 17))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 7))
private noncomputable def fr67:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 7))) (.mul 1 (.v 4))) (.mul 1 (.v 8))) (.mul 3 (.v 9))) (.mul 1 (.v 10))) (.mul 19 (.v 11))) (.mul 7 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13))) (.mul 4 (.v 5))) (.mul 5 (.v 14))) (.mul 2 (.v 1))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr68:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 3)) (.v 16))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 17))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 2)) (.v 17))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 10))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 11))) (.v 14))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 13)) (.v 14)) (.v 18))
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 0))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 9)) (.v 0)) (.v 13)) (.v 2)) (.v 3))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 9))
private noncomputable def fr80:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 2))) (.mul 1 (.v 3))) (.mul 1 (.v 4))) (.mul 3 (.v 5))) (.mul 1 (.v 6))) (.mul 19 (.v 7))) (.mul 7 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 0))) (.mul 5 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr81:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 3))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 6))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 16)))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 7))) (.v 11))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 9)) (.v 10)) (.v 14)) (.v 15))
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 0))) (.v 1))
private noncomputable def fr90:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 1 (.v 5))) (.mul 1 (.v 2))) (.mul 1 (.v 6))) (.mul 3 (.v 7))) (.mul 1 (.v 8))) (.mul 19 (.v 9))) (.mul 7 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 3))) (.mul 5 (.v 0))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 4)) (.mul 2 (.v 9))) (.v 15))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr93:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 11) (.v 13)) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr95:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 9))) (.mul 2 (.v 15))) (.v 1))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 8))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.v 6))) (.mul 2 (.v 18)))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 0))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 7)) (.v 11)) (.v 12)) (.v 16)) (.v 17))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 3))
private noncomputable def fr103:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 7))) (.mul 1 (.v 4))) (.mul 1 (.v 8))) (.mul 3 (.v 9))) (.mul 1 (.v 10))) (.mul 19 (.v 2))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 4 (.v 5))) (.mul 5 (.v 0))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr104:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 6)) (.mul 2 (.v 2))) (.v 16))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 12) (.v 14)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 16))) (.v 1))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.v 8))) (.mul 2 (.v 19)))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 9)) (.v 12)) (.v 13)) (.v 17)) (.v 18))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 1)) (.v 2)) (.v 0)) (.v 3))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 4))) (.v 5))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr115:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 0))) (.v 9))
private noncomputable def fr116:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 3 (.v 8))) (.mul 1 (.v 6))) (.mul 19 (.v 14))) (.mul 7 (.v 15))) (.mul 4 (.v 1))) (.mul 2 (.v 16))) (.mul 4 (.v 7))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 12) (.mul 3 (.v 14))) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr120:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 10)) (.mul 2 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 14))) (.v 4))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 0))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 12)) (.v 8)) (.v 1)) (.v 16)) (.v 0)) (.v 3))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 8))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr128:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 0))) (.v 11))
private noncomputable def fr129:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 12)) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.mul 3 (.v 10))) (.mul 1 (.v 6))) (.mul 19 (.v 7))) (.mul 7 (.v 16))) (.mul 4 (.v 1))) (.mul 2 (.v 17))) (.mul 4 (.v 9))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr130:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 8)) (.mul 4 (.v 11))) (.v 5))
private noncomputable def fr131:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 19))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 12)) (.mul 2 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 19)))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 7))) (.v 4))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 0))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 14)) (.v 10)) (.v 1)) (.v 17)) (.v 0)) (.v 3))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr138:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 0)) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 1 (.v 6))) (.mul 3 (.v 7))) (.mul 1 (.v 8))) (.mul 19 (.v 1))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr139:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 12))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 0))) (.v 3))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 0)) (.v 7))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.v 3))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr147:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 9))) (.mul 1 (.v 5))) (.mul 1 (.v 10))) (.mul 3 (.v 6))) (.mul 1 (.v 1))) (.mul 19 (.v 0))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 8))) (.mul 4 (.v 4))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 12) (.v 14)) (.v 16)) (.v 17))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.v 16)) (.v 17))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 1))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 8)) (.v 13)) (.v 18))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 8)) (.v 13))
private noncomputable def fr153:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 6))
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 2)) (.v 7))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 2))) (.mul 4 (.v 8))) (.v 3))
private noncomputable def fr158:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 9))) (.mul 1 (.v 5))) (.mul 1 (.v 10))) (.mul 3 (.v 6))) (.mul 1 (.v 0))) (.mul 19 (.v 2))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 8))) (.mul 4 (.v 4))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr160:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 8)) (.mul 2 (.v 6))) (.v 3)) (.v 9))
private noncomputable def fr161:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 8))) (.mul 1 (.v 12))) (.mul 3 (.v 6))) (.mul 1 (.v 13))) (.mul 19 (.v 3))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 5))) (.mul 5 (.v 1))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr162:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 19))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 3))) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 19))
private noncomputable def fr167:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 13))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.mul 2 (.v 6))) (.mul 2 (.v 16)))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 6))
private noncomputable def fr172:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 3))) (.mul 1 (.v 10))) (.mul 3 (.v 6))) (.mul 1 (.v 11))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 5))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 15)) (.v 4))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 0)) (.v 18)) (.v 19))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 0)) (.v 20))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 12))) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 0)) (.v 20))
private noncomputable def fr178:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 11))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 3))) (.mul 4 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 12))) (.v 1))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 6)) (.v 14)) (.v 15)) (.v 0)) (.v 18))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 0))) (.v 6))
private noncomputable def fr184:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 3 (.v 5))) (.mul 1 (.v 11))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 4))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 3))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 9))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 12))) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 11))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 12))) (.v 1))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 5)) (.v 14)) (.v 15)) (.v 0)) (.v 18))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 5))
private noncomputable def fr194:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 5)) (.mul 1 (.v 6))) (.mul 1 (.v 2))) (.mul 1 (.v 7))) (.mul 3 (.v 8))) (.mul 1 (.v 9))) (.mul 19 (.v 10))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 4 (.v 4))) (.mul 5 (.v 0))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr195:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 13)) (.v 3))
private noncomputable def fr196:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 5)) (.mul 2 (.v 10))) (.v 16))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 12) (.v 14)) (.v 17)) (.v 20))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 10))) (.mul 2 (.v 16))) (.v 1))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.v 17)) (.v 20))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 9))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 5)) (.mul 2 (.v 2))) (.mul 4 (.v 7))) (.mul 2 (.v 19)))
private noncomputable def fr203:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 1))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 8)) (.v 12)) (.v 13)) (.v 17)) (.v 18))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 7)) (.v 8))
private noncomputable def fr206:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 0))) (.v 10))
private noncomputable def fr208:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 11)) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.mul 3 (.v 9))) (.mul 1 (.v 6))) (.mul 19 (.v 15))) (.mul 7 (.v 16))) (.mul 4 (.v 1))) (.mul 2 (.v 17))) (.mul 4 (.v 8))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 7))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 2)) (.v 0)) (.v 19))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 13) (.mul 3 (.v 15))) (.mul 2 (.v 10))) (.v 5))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr214:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 0)) (.v 19))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 11)) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 20)))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 15))) (.v 4))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.sub (.v 15) (.k 1))
private noncomputable def fr218:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 13)) (.v 9)) (.v 1)) (.v 17)) (.v 0)) (.v 3))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 9))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 6))) (.v 8))
private noncomputable def fr222:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 12))) (.mul 1 (.v 9))) (.mul 1 (.v 13))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 19 (.v 6))) (.mul 7 (.v 16))) (.mul 4 (.v 0))) (.mul 2 (.v 17))) (.mul 4 (.v 11))) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 10))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 19))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 6))) (.mul 2 (.v 8))) (.v 5))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 2)) (.v 19))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 15))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 6))) (.v 4))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 14)) (.v 0)) (.v 17)) (.v 2)) (.v 3))
private noncomputable def fr232:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 14))
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr234:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 1 (.v 10))) (.mul 1 (.v 7))) (.mul 1 (.v 11))) (.mul 3 (.v 12))) (.mul 1 (.v 13))) (.mul 19 (.v 5))) (.mul 7 (.v 14))) (.mul 4 (.v 0))) (.mul 2 (.v 15))) (.mul 4 (.v 9))) (.mul 5 (.v 16))) (.mul 2 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 8))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 18))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 2)) (.v 18))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 13))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 4)) (.mul 2 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr240:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 5))) (.v 16))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 16)) (.v 19))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 12)) (.v 0)) (.v 15)) (.v 2)) (.v 3))
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 12))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 0))) (.v 8))
private noncomputable def fr247:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 3 (.v 7))) (.mul 1 (.v 13))) (.mul 19 (.v 3))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 6))) (.mul 5 (.v 1))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr248:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 5))
private noncomputable def fr249:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 8))) (.v 2))
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 13))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 7))) (.mul 2 (.v 16)))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 7))
private noncomputable def fr254:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 5))) (.mul 1 (.v 12))) (.mul 3 (.v 8))) (.mul 1 (.v 13))) (.mul 19 (.v 3))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 7))) (.mul 5 (.v 1))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 16)) (.v 6))
private noncomputable def fr256:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr257:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 21))
private noncomputable def fr258:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 9))) (.v 2))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 0)) (.v 21))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 13))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 10)) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 2 (.v 20)))
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 16)) (.v 1)) (.v 22))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 22))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 8)) (.v 15)) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 8))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 11))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 20)))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 7)) (.v 15)) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 10)) (.mul 2 (.v 3))) (.v 9))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.mul 2 (.v 8))) (.mul 2 (.v 16)))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 0))) (.v 12))
private noncomputable def fr273:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 13)) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.mul 1 (.v 16))) (.mul 3 (.v 11))) (.mul 1 (.v 6))) (.mul 19 (.v 7))) (.mul 7 (.v 17))) (.mul 4 (.v 1))) (.mul 2 (.v 18))) (.mul 4 (.v 10))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr274:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 18)) (.v 9))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 2)) (.v 0)) (.v 20))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 8)) (.mul 4 (.v 12))) (.v 5))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 21))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 0)) (.v 20))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 13)) (.mul 2 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 21)))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 7))) (.v 4))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 18)) (.v 4)) (.v 22))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.sub (.v 19) (.k 0))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 15)) (.v 11)) (.v 1)) (.v 18)) (.v 0)) (.v 3))
private noncomputable def fr284:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 1 (.v 5))) (.mul 1 (.v 1))) (.mul 1 (.v 6))) (.mul 3 (.v 7))) (.mul 1 (.v 8))) (.mul 19 (.v 0))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 11)) (.v 2))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 10) (.v 13)) (.v 15)) (.v 16)) (.v 17))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 13)) (.v 15)) (.v 18))
private noncomputable def fr288:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.v 15)) (.v 18))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 8))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 4)) (.mul 2 (.v 7))) (.mul 2 (.v 11)))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 4)) (.mul 2 (.v 1))) (.mul 4 (.v 6))) (.mul 2 (.v 17)))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 0))) (.v 12))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 11)) (.v 12)) (.v 19))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 7)) (.v 10)) (.v 11)) (.v 15)) (.v 16))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 7))
private noncomputable def fr296:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 12)) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.mul 1 (.v 15))) (.mul 3 (.v 10))) (.mul 1 (.v 16))) (.mul 19 (.v 6))) (.mul 7 (.v 17))) (.mul 4 (.v 1))) (.mul 2 (.v 18))) (.mul 4 (.v 9))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr297:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 18)) (.v 8))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 7)) (.mul 4 (.v 11))) (.v 5))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 16))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 12)) (.mul 2 (.v 10))) (.mul 2 (.v 18)))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 12)) (.mul 2 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 21)))
private noncomputable def fr302:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 6))) (.v 4))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 14)) (.v 10)) (.v 1)) (.v 18)) (.v 0)) (.v 3))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 0)) (.v 8))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.mul 4 (.v 9))) (.v 3))
private noncomputable def fr307:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.mul 1 (.v 11))) (.mul 3 (.v 7))) (.mul 1 (.v 1))) (.mul 19 (.v 0))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 9))) (.mul 4 (.v 5))) (.mul 5 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 9)) (.v 4))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 13) (.v 15)) (.v 17)) (.v 18))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 17)) (.v 18))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 1))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 9)) (.v 14)) (.v 19))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 9)) (.v 14))
private noncomputable def fr314:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 7))
private noncomputable def fr315:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 6)) (.mul 2 (.v 7))) (.v 2)) (.v 8))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 2))) (.mul 4 (.v 9))) (.v 3))
private noncomputable def fr317:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.mul 1 (.v 11))) (.mul 3 (.v 7))) (.mul 1 (.v 0))) (.mul 19 (.v 2))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 9))) (.mul 4 (.v 5))) (.mul 5 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.v 4))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 3))) (.v 6)) (.v 7))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 6))) (.mul 2 (.v 4))) (.v 2))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 9)) (.mul 2 (.v 3))) (.mul 4 (.v 6))) (.mul 2 (.v 1)))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 6))) (.v 1))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 3))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr326:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 5))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 19 (.v 2))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 5 (.v 0))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr327:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 0)) (.v 7))
private noncomputable def fr328:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 13) (.v 15)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 2))) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr330:FQ.R:=.le (.k 0) (.add (.add (.add (.v 3) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr331:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 11))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 3)) (.mul 2 (.v 5))) (.mul 4 (.v 9))) (.mul 2 (.v 19)))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 10)) (.v 13)) (.v 14)) (.v 17)) (.v 18))
private noncomputable def fr335:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 19 (.v 4))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 5))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr336:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 15)) (.v 6))
private noncomputable def fr337:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.mul 2 (.v 11))) (.mul 4 (.v 4))) (.mul 2 (.v 15)))
private noncomputable def fr338:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 12))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 17)))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 4))) (.v 15))
private noncomputable def fr341:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 11)) (.v 0)) (.v 14)) (.v 2)) (.v 3))
private noncomputable def fr342:FQ.R:=.le (.k 0) (.sub (.add (.v 5) (.mul 2 (.v 3))) (.v 6))
private noncomputable def fr343:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 0))) (.v 6))
private noncomputable def fr344:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 5)) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 3 (.v 8))) (.mul 1 (.v 4))) (.mul 19 (.v 3))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 7))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr345:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 1)) (.v 9))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 3))) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 2))
private noncomputable def fr348:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 1 (.v 6))) (.mul 3 (.v 7))) (.mul 1 (.v 8))) (.mul 19 (.v 0))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 1))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr349:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 2))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 0))) (.v 12))
private noncomputable def fr351:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 3 (.v 6))) (.mul 1 (.v 13))) (.mul 19 (.v 3))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 5))) (.mul 5 (.v 1))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr352:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 1)) (.v 8))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 6))) (.mul 2 (.v 16)))
private noncomputable def fr354:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 5))) (.mul 1 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 19 (.v 3))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 6))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr355:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 1)) (.v 7))
private noncomputable def fr356:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 20))) (.v 2))
private noncomputable def fr357:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 12))
private noncomputable def fr358:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 8)) (.mul 2 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr359:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 5))) (.mul 4 (.v 10))) (.mul 2 (.v 19)))
private noncomputable def fr360:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 0))) (.mul 3 (.v 20)))
private noncomputable def fr361:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 1)) (.v 21))
private noncomputable def fr362:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 21))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 11)) (.v 14)) (.v 15)) (.v 0)) (.v 18))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 19))) (.v 2))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 11))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 11) (.mul 2 (.v 0))) (.v 19)) (.v 3)) (.v 5)) (.mul 2 (.v 15)))
private noncomputable def fr367:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 1)) (.v 20))
private noncomputable def fr368:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 20))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 8))) (.v 4)) (.v 9))
private noncomputable def fr370:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 7))) (.mul 1 (.v 12))) (.mul 3 (.v 8))) (.mul 1 (.v 13))) (.mul 19 (.v 4))) (.mul 7 (.v 14))) (.mul 4 (.v 0))) (.mul 2 (.v 15))) (.mul 4 (.v 5))) (.mul 5 (.v 16))) (.mul 2 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr371:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 10)) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.mul 2 (.v 18)))
private noncomputable def fr372:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 4))) (.v 16))
private noncomputable def fr373:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 8)) (.v 0)) (.v 15)) (.v 2)) (.v 3))
private noncomputable def fr374:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 19 (.v 6))) (.mul 7 (.v 16))) (.mul 4 (.v 1))) (.mul 2 (.v 17))) (.mul 4 (.v 8))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr375:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 4)) (.v 9))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 6)) (.v 7)) (.mul 4 (.v 20))) (.v 5))
private noncomputable def fr377:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 15))
private noncomputable def fr378:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 10)) (.mul 2 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 21)))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 2))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 14)) (.mul 4 (.v 0))) (.mul 3 (.v 20)))
private noncomputable def fr381:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 17)) (.v 4)) (.v 22))
private noncomputable def fr382:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 12)) (.v 14)) (.v 1)) (.v 17)) (.v 0)) (.v 3))
private noncomputable def fr383:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.mul 1 (.v 11))) (.mul 3 (.v 7))) (.mul 1 (.v 1))) (.mul 19 (.v 0))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 9))) (.mul 4 (.v 4))) (.mul 5 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr384:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 14)) (.v 5))
private noncomputable def fr385:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.mul 2 (.v 7))) (.v 8))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 0))) (.v 8))
private noncomputable def fr387:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 13))) (.mul 1 (.v 9))) (.mul 1 (.v 14))) (.mul 3 (.v 11))) (.mul 1 (.v 15))) (.mul 19 (.v 7))) (.mul 7 (.v 16))) (.mul 4 (.v 1))) (.mul 2 (.v 17))) (.mul 4 (.v 10))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr388:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 4)) (.v 12))
private noncomputable def fr389:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 7))) (.mul 2 (.v 8))) (.v 5))
private noncomputable def fr390:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 7))) (.v 4))
private noncomputable def fr391:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 11)) (.v 1)) (.v 17)) (.v 0)) (.v 3))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 11))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 4)) (.mul 4 (.v 0))) (.v 5))
private noncomputable def fr394:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 3 (.v 4))) (.mul 1 (.v 11))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 3))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr395:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 1)) (.v 6))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 12))) (.mul 2 (.v 5))) (.v 2))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 4)) (.v 14)) (.v 15)) (.v 0)) (.v 18))
private noncomputable def fr398:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 3))) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 3 (.v 6))) (.mul 1 (.v 7))) (.mul 19 (.v 8))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 0))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr399:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 12)) (.v 1))
private noncomputable def fr400:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 5))
private noncomputable def fr401:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 7))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 8))) (.v 12))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1))
private noncomputable def fr404:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 3 (.v 13))) (.mul 1 (.v 6))) (.mul 19 (.v 14))) (.mul 7 (.v 15))) (.mul 4 (.v 1))) (.mul 2 (.v 16))) (.mul 4 (.v 7))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr405:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 4)) (.v 8))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 1) (.v 2)) (.v 0)) (.v 18))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 14))) (.mul 2 (.v 19))) (.v 5))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.v 0)) (.v 18))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 20)))
private noncomputable def fr410:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 14))) (.v 4))
private noncomputable def fr411:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 13)) (.mul 4 (.v 0))) (.mul 3 (.v 19)))
private noncomputable def fr412:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 16)) (.v 4)) (.v 21))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 13)) (.v 1)) (.v 16)) (.v 0)) (.v 3))
private noncomputable def fr414:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr415:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 1 (.v 11))) (.mul 3 (.v 5))) (.mul 1 (.v 3))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 4))) (.mul 5 (.v 1))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr416:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 12))) (.mul 2 (.v 6))) (.v 2))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 8)) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 19)))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 0))) (.v 6)) (.v 12)) (.v 10)) (.mul 2 (.v 15)))
private noncomputable def fr419:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.mul 1 (.v 11))) (.mul 3 (.v 12))) (.mul 1 (.v 13))) (.mul 19 (.v 14))) (.mul 7 (.v 15))) (.mul 4 (.v 0))) (.mul 2 (.v 16))) (.mul 4 (.v 7))) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr420:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 9)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr421:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr422:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 6) (.mul 3 (.v 14))) (.mul 2 (.v 18))) (.v 5))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 13))
private noncomputable def fr424:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 6)) (.v 12)) (.v 0)) (.v 16)) (.v 2)) (.v 3))
private noncomputable def fr425:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 13)) (.mul 1 (.v 14))) (.mul 1 (.v 8))) (.mul 1 (.v 15))) (.mul 3 (.v 10))) (.mul 1 (.v 16))) (.mul 19 (.v 6))) (.mul 7 (.v 17))) (.mul 4 (.v 1))) (.mul 2 (.v 18))) (.mul 4 (.v 9))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr426:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 4)) (.v 12))
private noncomputable def fr427:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 16))
private noncomputable def fr428:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 6))) (.v 4))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 18)) (.v 4)) (.v 21))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 8)) (.v 10)) (.v 1)) (.v 18)) (.v 0)) (.v 3))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 15)) (.v 10))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr435:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr436:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 1)) (.v 18))
private noncomputable def fr437:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 10))
private noncomputable def fr438:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr439:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 0)) (.v 21))
private noncomputable def fr440:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 0)) (.v 21))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 8)) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 20)))
private noncomputable def fr442:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 1))
private noncomputable def fr443:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 1)) (.v 22))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 6)) (.v 14)) (.v 15)) (.v 0)) (.v 19))
private noncomputable def fr445:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 12)))
private noncomputable def fr446:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 6)) (.v 15)) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr447:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 11)) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.mul 3 (.v 15))) (.mul 1 (.v 6))) (.mul 19 (.v 7))) (.mul 7 (.v 16))) (.mul 4 (.v 1))) (.mul 2 (.v 17))) (.mul 4 (.v 9))) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr448:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 4)) (.v 10))
private noncomputable def fr449:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 8)) (.mul 4 (.v 20))) (.v 5))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 11)) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 21)))
private noncomputable def fr451:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 7))) (.v 4))
private noncomputable def fr452:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 15)) (.mul 4 (.v 0))) (.mul 3 (.v 20)))
private noncomputable def fr453:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 13)) (.v 15)) (.v 1)) (.v 17)) (.v 0)) (.v 3))
private noncomputable def fr454:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 0))) (.v 7)) (.v 3)) (.v 11)) (.mul 2 (.v 16)))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 16)) (.v 1)) (.v 21))
private noncomputable def fr456:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 13)) (.mul 2 (.v 6))) (.v 11))
private noncomputable def fr457:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 10))) (.mul 1 (.v 6))) (.mul 1 (.v 11))) (.mul 3 (.v 7))) (.mul 1 (.v 0))) (.mul 19 (.v 2))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 9))) (.mul 4 (.v 4))) (.mul 5 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr458:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr459:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 3)) (.v 7))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 3))) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr461:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 6))) (.mul 4 (.v 3))) (.mul 2 (.v 0)))
private noncomputable def fr462:FQ.R:=.le (.k 0) (.add (.k 1) (.v 6))
private noncomputable def fr463:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 2))) (.v 3)) (.v 4))
private noncomputable def fr464:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 5)) (.mul 1 (.v 6))) (.mul 1 (.v 0))) (.mul 1 (.v 7))) (.mul 3 (.v 2))) (.mul 1 (.v 8))) (.mul 19 (.v 3))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 1))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr465:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 7))
private noncomputable def fr466:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 7))) (.v 2))
private noncomputable def fr467:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 5)) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 12)))
private noncomputable def fr468:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 8))
private noncomputable def fr469:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.mul 3 (.v 3))) (.v 12))
private noncomputable def fr470:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 6))) (.v 1)) (.v 7))
private noncomputable def fr471:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.v 8))) (.v 2))
private noncomputable def fr472:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 0)) (.mul 1 (.v 9))) (.mul 1 (.v 3))) (.mul 1 (.v 10))) (.mul 3 (.v 6))) (.mul 1 (.v 11))) (.mul 19 (.v 1))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 8))) (.mul 4 (.v 5))) (.mul 5 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr473:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 8)) (.v 4))
private noncomputable def fr474:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 10))
private noncomputable def fr475:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 10))) (.v 6))
private noncomputable def fr476:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 6))) (.mul 4 (.v 1))) (.mul 2 (.v 14)))
private noncomputable def fr477:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 14))
private noncomputable def fr478:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 8)) (.v 14)) (.v 19))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.v 3)) (.v 4)) (.mul 4 (.v 5)))
private noncomputable def fr480:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr481:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 9))) (.v 2)) (.v 10))
private noncomputable def fr482:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 11)) (.mul 1 (.v 12))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 9))) (.mul 1 (.v 13))) (.mul 19 (.v 2))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 8))) (.mul 5 (.v 6))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr483:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 6)) (.v 5))
private noncomputable def fr484:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 17)) (.v 19)) (.v 20))
private noncomputable def fr485:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 7))
private noncomputable def fr486:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 1))
private noncomputable def fr487:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 9))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 19)) (.v 20))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 11)) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 13))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr492:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 16)) (.v 6)) (.v 21))
private noncomputable def fr493:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 5))) (.v 1)) (.v 6))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 1))) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr495:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 0)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 1 (.v 9))) (.mul 3 (.v 5))) (.mul 1 (.v 10))) (.mul 19 (.v 1))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 7))) (.mul 4 (.v 3))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr496:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 4 (.v 1))) (.mul 2 (.v 13)))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 7)))
private noncomputable def fr498:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 13))
private noncomputable def fr499:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 7)) (.v 13)) (.v 18))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 5))
private noncomputable def fr501:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 2))) (.mul 2 (.v 14)))
private noncomputable def fr502:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 7))) (.mul 2 (.v 9)))
private noncomputable def fr503:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 14))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 3))
private noncomputable def fr505:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 4 (.v 1))) (.mul 2 (.v 9)))
private noncomputable def fr506:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 9))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr508:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 8)) (.v 5))
private noncomputable def fr509:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 10))) (.v 2)) (.v 11))
private noncomputable def fr510:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 0)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.v 4))
private noncomputable def fr511:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 13)) (.mul 1 (.v 14))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 10))) (.mul 1 (.v 8))) (.mul 19 (.v 2))) (.mul 7 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 12))) (.mul 4 (.v 9))) (.mul 5 (.v 6))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr512:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 6)) (.v 5))
private noncomputable def fr513:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 19)) (.v 20))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 19)) (.v 20))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 13)) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr516:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.mul 2 (.v 10))) (.mul 2 (.v 12)))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr519:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 12)) (.v 6)) (.v 21))
private noncomputable def fr520:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 10))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr522:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 0)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.v 4))
private noncomputable def fr523:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 12))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 9))) (.mul 1 (.v 6))) (.mul 19 (.v 2))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 11))) (.mul 4 (.v 8))) (.mul 5 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr524:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 15)) (.v 5))
private noncomputable def fr525:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 18)) (.v 19))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 18)) (.v 19))
private noncomputable def fr527:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 2 (.v 15)))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 9))) (.mul 2 (.v 11)))
private noncomputable def fr529:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 2))) (.v 15))
private noncomputable def fr530:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.mul 2 (.v 1))) (.k 1))
private noncomputable def fr531:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 11)) (.v 15)) (.v 20))
private noncomputable def fr532:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 6))) (.v 2)) (.v 7))
private noncomputable def fr533:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 8)) (.mul 1 (.v 9))) (.mul 1 (.v 4))) (.mul 1 (.v 10))) (.mul 3 (.v 6))) (.mul 1 (.v 11))) (.mul 19 (.v 2))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 4 (.v 5))) (.mul 5 (.v 0))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr534:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 17))) (.v 1))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr536:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 11))
private noncomputable def fr537:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr538:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 18))) (.mul 3 (.v 17)))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 14)) (.v 0)) (.v 19))
private noncomputable def fr540:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 13)) (.v 15)) (.v 18))
private noncomputable def fr541:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 7))) (.v 2)) (.v 8))
private noncomputable def fr542:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 4))) (.mul 1 (.v 11))) (.mul 3 (.v 7))) (.mul 1 (.v 12))) (.mul 19 (.v 2))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 6))) (.mul 5 (.v 0))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr543:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 15)) (.v 5))
private noncomputable def fr544:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 18))) (.v 1))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 9)) (.mul 2 (.v 7))) (.mul 4 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr546:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 12))
private noncomputable def fr547:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 9)) (.mul 2 (.v 7))) (.mul 2 (.v 15)))
private noncomputable def fr548:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr549:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 19))) (.mul 3 (.v 18)))
private noncomputable def fr550:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 0)) (.v 20))
private noncomputable def fr551:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 14)) (.v 16)) (.v 19))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 20) (.v 15)) (.v 19)))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 20))) (.mul 3 (.v 4)))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 17)) (.v 20))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 9))
private noncomputable def fr556:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.v 19) (.v 15)) (.v 20)) (.k 2))
private noncomputable def fr557:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 2 (.v 14)))
private noncomputable def fr558:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 18))) (.v 17)) (.v 2)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr559:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 19 (.v 2))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 5 (.v 0))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr560:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 5))
private noncomputable def fr561:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 19))) (.v 1))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 14)))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 17))) (.v 19)) (.v 2)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr566:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 14)) (.v 0)) (.v 20))
private noncomputable def fr567:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 13)) (.v 15)) (.v 17))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 10))
private noncomputable def fr569:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 9)) (.mul 1 (.v 10))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 19 (.v 2))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 8))) (.mul 5 (.v 6))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr570:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 6)) (.v 5))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 12))
private noncomputable def fr573:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 9)) (.mul 2 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr574:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.sub (.v 19) (.v 14)) (.v 18)))
private noncomputable def fr576:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 11) (.mul 2 (.v 19))) (.v 4)) (.v 2)) (.v 0)) (.mul 2 (.v 15)))
private noncomputable def fr577:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 6)) (.v 20))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 11))
private noncomputable def fr579:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 12))) (.mul 1 (.v 8))) (.mul 19 (.v 2))) (.mul 7 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 4 (.v 9))) (.mul 5 (.v 6))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr580:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 6)) (.v 5))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 10)) (.mul 2 (.v 12))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 12))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 9) (.v 12)) (.v 14)) (.v 15))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.v 14)) (.v 15))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 5))) (.mul 4 (.v 7))) (.mul 2 (.v 11)))
private noncomputable def fr587:FQ.R:=.le (.k 0) (.add (.k 1) (.v 5))
private noncomputable def fr588:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 10)) (.v 11)) (.v 16))
private noncomputable def fr589:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 16))
private noncomputable def fr590:FQ.R:=.le (.k 0) (.add (.k 1) (.v 9))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.v 3))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 0))
private noncomputable def fr593:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 4))
private noncomputable def fr594:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr595:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr596:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 12)) (.mul 1 (.v 13))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 10))) (.mul 1 (.v 8))) (.mul 19 (.v 2))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 9))) (.mul 5 (.v 6))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr597:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr598:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr599:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 11))) (.v 2)) (.v 12))
private noncomputable def fr600:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 0)) (.mul 2 (.v 2))) (.mul 4 (.v 13))) (.v 4))
private noncomputable def fr601:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 14)) (.mul 1 (.v 15))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 11))) (.mul 1 (.v 8))) (.mul 19 (.v 2))) (.mul 7 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 13))) (.mul 4 (.v 10))) (.mul 5 (.v 6))) (.mul 2 (.v 18))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr602:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 13)) (.v 9))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 20)) (.v 21))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 20)) (.v 21))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 14)) (.mul 2 (.v 11))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr606:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 13)) (.v 6)) (.v 22))
private noncomputable def fr608:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 6)) (.v 5))
private noncomputable def fr609:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.mul 2 (.v 4))) (.k 1))
private noncomputable def fr610:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 2))) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr611:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 8))) (.mul 1 (.v 6))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 0))) (.mul 19 (.v 2))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 7))) (.mul 4 (.v 5))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr612:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr613:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 10))) (.mul 4 (.v 2))) (.mul 2 (.v 13)))
private noncomputable def fr614:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 0))
private noncomputable def fr615:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.sub (.sub (.v 10) (.mul 2 (.v 9))) (.k 1))
private noncomputable def fr617:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.mul 2 (.v 1))) (.k 1))
private noncomputable def fr618:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr619:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 4)) (.mul 2 (.v 6))) (.v 2)) (.v 9))
private noncomputable def fr620:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 11))) (.mul 1 (.v 4))) (.mul 1 (.v 12))) (.mul 3 (.v 6))) (.mul 1 (.v 13))) (.mul 19 (.v 2))) (.mul 7 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 4 (.v 5))) (.mul 5 (.v 0))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr621:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 10)) (.mul 2 (.v 2))) (.v 8))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 8))) (.v 1))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 10)) (.mul 2 (.v 6))) (.mul 4 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr624:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 13))
private noncomputable def fr625:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr626:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 17)) (.v 7))
private noncomputable def fr627:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 6))) (.v 2)) (.v 10))
private noncomputable def fr628:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.v 8))
private noncomputable def fr629:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 12)) (.mul 1 (.v 13))) (.mul 1 (.v 9))) (.mul 1 (.v 14))) (.mul 3 (.v 6))) (.mul 1 (.v 15))) (.mul 19 (.v 2))) (.mul 7 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 11))) (.mul 4 (.v 5))) (.mul 5 (.v 0))) (.mul 2 (.v 18))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr630:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 11)) (.v 4))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 12)) (.mul 2 (.v 2))) (.v 8))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 6))) (.mul 4 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def fr633:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr634:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 11)) (.v 0)) (.v 20))
private noncomputable def fr635:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 17)) (.v 18)) (.v 7))
private noncomputable def fr636:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 14)) (.v 6))
private noncomputable def fr637:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 11))) (.v 4))
private noncomputable def fr638:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 10))) (.v 2)) (.v 12))
private noncomputable def fr639:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 13)) (.mul 1 (.v 14))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 10))) (.mul 1 (.v 8))) (.mul 19 (.v 2))) (.mul 7 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 4 (.v 9))) (.mul 5 (.v 6))) (.mul 2 (.v 18))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr640:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 13)) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 17)) (.v 6)) (.v 20))
private noncomputable def fr642:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 18)) (.v 11))
private noncomputable def fr643:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 10))) (.v 4))
private noncomputable def fr644:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 9))) (.v 2)) (.v 11))
private noncomputable def fr645:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 12)) (.mul 1 (.v 13))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 9))) (.mul 1 (.v 14))) (.mul 19 (.v 2))) (.mul 7 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 4 (.v 8))) (.mul 5 (.v 6))) (.mul 2 (.v 18))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr646:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 12)) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr647:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 9))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr648:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 14))
private noncomputable def fr649:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 18)) (.v 10))
private noncomputable def fr650:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 9))) (.v 5)) (.v 10))
private noncomputable def fr651:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 1 (.v 11))) (.mul 1 (.v 7))) (.mul 1 (.v 12))) (.mul 3 (.v 9))) (.mul 1 (.v 13))) (.mul 19 (.v 5))) (.mul 7 (.v 14))) (.mul 4 (.v 0))) (.mul 2 (.v 15))) (.mul 4 (.v 8))) (.mul 5 (.v 16))) (.mul 2 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr652:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 12))
private noncomputable def fr653:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 9))
private noncomputable def fr654:FQ.R:=.le (.k 0) (.add (.add (.add (.v 4) (.mul 2 (.v 9))) (.mul 4 (.v 5))) (.mul 2 (.v 16)))
private noncomputable def fr655:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 9)) (.v 0)) (.v 15)) (.v 2)) (.v 3))
private noncomputable def fr656:FQ.R:=.le (.k 0) (.add (.add (.add (.v 1) (.mul 2 (.v 7))) (.mul 4 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr657:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 7))) (.mul 2 (.v 11)))
private noncomputable def fr658:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 0) (.v 1)) (.v 2)) (.v 16))
private noncomputable def fr659:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.v 2)) (.v 16))
private noncomputable def fr660:FQ.R:=.le (.k 0) (.add (.add (.add (.v 6) (.mul 2 (.v 9))) (.mul 4 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr661:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.mul 2 (.v 9))) (.mul 2 (.v 13)))
private noncomputable def fr662:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 1)) (.mul 2 (.v 7))) (.v 14))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 9) (.v 12)) (.v 15)) (.v 16))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.sub (.add (.v 9) (.v 15)) (.v 16))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.add (.add (.add (.v 1) (.mul 2 (.v 5))) (.mul 4 (.v 7))) (.mul 2 (.v 11)))
private noncomputable def fr666:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 5))) (.mul 2 (.v 10)))
private noncomputable def fr667:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 7))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 4))) (.mul 19 (.v 11))) (.mul 7 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13))) (.mul 4 (.v 5))) (.mul 5 (.v 14))) (.mul 2 (.v 1))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr668:FQ.R:=.le (.k 0) (.add (.add (.add (.v 6) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr669:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 6)) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 16)))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 8)) (.v 10)) (.v 0)) (.v 13)) (.v 2)) (.v 3))
private noncomputable def fr671:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 7))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 19 (.v 4))) (.mul 7 (.v 12))) (.mul 4 (.v 0))) (.mul 2 (.v 13))) (.mul 4 (.v 5))) (.mul 5 (.v 14))) (.mul 2 (.v 1))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr672:FQ.R:=.le (.k 0) (.add (.add (.add (.v 6) (.mul 2 (.v 10))) (.mul 4 (.v 4))) (.mul 2 (.v 14)))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 11))
private noncomputable def fr674:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 4))) (.v 14))
private noncomputable def fr675:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 3))) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 3 (.v 6))) (.mul 1 (.v 7))) (.mul 19 (.v 0))) (.mul 7 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 10))) (.mul 4 (.v 1))) (.mul 5 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fr676:FQ.R:=.le (.k 0) (.add (.add (.add (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 0))) (.mul 2 (.v 11)))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 2))
private noncomputable def fr678:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 1 (.v 9))) (.mul 1 (.v 7))) (.mul 1 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 19 (.v 5))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 8))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr679:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 12))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 4)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.add (.add (.v 4) (.mul 3 (.v 5))) (.v 15))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 14)) (.v 15)) (.v 18))
private noncomputable def fr683:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 11)) (.v 0)) (.v 14)) (.v 2)) (.v 3))
private noncomputable def fr684:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 11))
private noncomputable def fr685:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 0))
private noncomputable def fr686:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 7)) (.mul 2 (.v 10))) (.v 5)) (.v 11))
private noncomputable def fr687:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 4)) (.mul 1 (.v 12))) (.mul 1 (.v 7))) (.mul 1 (.v 13))) (.mul 3 (.v 10))) (.mul 1 (.v 14))) (.mul 19 (.v 5))) (.mul 7 (.v 15))) (.mul 4 (.v 0))) (.mul 2 (.v 16))) (.mul 4 (.v 9))) (.mul 5 (.v 17))) (.mul 2 (.v 1))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr688:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 16)) (.v 8))
private noncomputable def fr689:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 13))
private noncomputable def fr690:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 10))
private noncomputable def fr691:FQ.R:=.le (.k 0) (.add (.add (.add (.v 4) (.mul 2 (.v 10))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr692:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 14))
private noncomputable def fr693:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 10)) (.v 0)) (.v 16)) (.v 2)) (.v 3))
private noncomputable def fr694:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 5))) (.mul 1 (.v 6))) (.mul 1 (.v 7))) (.mul 3 (.v 8))) (.mul 1 (.v 9))) (.mul 19 (.v 0))) (.mul 7 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 4))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr695:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 12)) (.v 3))
private noncomputable def fr696:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 11) (.v 14)) (.v 16)) (.v 17))
private noncomputable def fr697:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.v 16)) (.v 17))
private noncomputable def fr698:FQ.R:=.le (.k 0) (.add (.add (.add (.v 1) (.mul 2 (.v 8))) (.mul 4 (.v 0))) (.mul 2 (.v 13)))
private noncomputable def fr699:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 9))
private noncomputable def fr700:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 8))) (.mul 2 (.v 12)))
private noncomputable def fr701:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 0))) (.v 13))
private noncomputable def fr702:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 4))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr703:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr704:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 10))) (.mul 2 (.v 14)))
private noncomputable def fr705:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 12))) (.v 15))
private noncomputable def fr706:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 10)) (.v 0)) (.v 14)) (.v 2)) (.v 3))
private noncomputable def fr707:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 3))) (.mul 1 (.v 4))) (.mul 1 (.v 5))) (.mul 3 (.v 6))) (.mul 1 (.v 7))) (.mul 19 (.v 8))) (.mul 7 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 4 (.v 1))) (.mul 5 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fr708:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 0))
private noncomputable def fr709:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 4))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.add (.add (.add (.v 2) (.mul 2 (.v 6))) (.mul 4 (.v 8))) (.mul 2 (.v 12)))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 2)) (.mul 2 (.v 4))) (.mul 4 (.v 5))) (.mul 2 (.v 17)))
private noncomputable def fr712:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 10)) (.v 11)) (.v 15)) (.v 16))
private noncomputable def fr713:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 2)) (.mul 2 (.v 8))) (.v 15))
private noncomputable def fr714:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 10) (.v 13)) (.v 16)) (.v 17))
private noncomputable def fr715:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.v 16)) (.v 17))
private noncomputable def fr716:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.mul 2 (.v 6))) (.mul 2 (.v 11)))
private noncomputable def fr717:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 4))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr718:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr719:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 18)))
private noncomputable def fr720:FQ.R:=.le (.k 0) (.add (.add (.add (.v 4) (.mul 2 (.v 7))) (.mul 4 (.v 0))) (.mul 2 (.v 12)))
private noncomputable def fr721:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 12))) (.mul 19 (.v 4))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr722:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 14)) (.v 15)) (.v 19))
private noncomputable def fr723:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 5))) (.mul 1 (.v 6))) (.mul 1 (.v 7))) (.mul 3 (.v 8))) (.mul 1 (.v 9))) (.mul 19 (.v 0))) (.mul 7 (.v 10))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 4 (.v 3))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr724:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 13)) (.v 4))
private noncomputable def fr725:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 0))) (.mul 4 (.v 6))) (.v 2))
private noncomputable def fr726:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 7))) (.mul 1 (.v 5))) (.mul 1 (.v 8))) (.mul 3 (.v 9))) (.mul 1 (.v 10))) (.mul 19 (.v 0))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 6))) (.mul 4 (.v 3))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr727:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 13)) (.v 4))
private noncomputable def fr728:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 12) (.v 14)) (.v 16)) (.v 17)) (.v 18))
private noncomputable def fr729:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 12) (.v 14)) (.v 16)) (.v 19))
private noncomputable def fr730:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.v 16)) (.v 19))
private noncomputable def fr731:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 10))
private noncomputable def fr732:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 6)))
private noncomputable def fr733:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 5))) (.mul 4 (.v 8))) (.mul 2 (.v 18)))
private noncomputable def fr734:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 6)) (.v 13)) (.v 20))
private noncomputable def fr735:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 6)) (.v 13))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 9)) (.v 12)) (.v 6)) (.v 16)) (.v 17))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 6)) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr738:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 11)) (.mul 1 (.v 12))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 13))) (.mul 1 (.v 14))) (.mul 19 (.v 2))) (.mul 7 (.v 15))) (.mul 4 (.v 6))) (.mul 2 (.v 16))) (.mul 4 (.v 10))) (.mul 5 (.v 17))) (.mul 2 (.v 7))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr739:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 5))
private noncomputable def fr740:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 6) (.v 7)) (.v 8)) (.v 19))
private noncomputable def fr741:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.v 8)) (.v 19))
private noncomputable def fr742:FQ.R:=.le (.k 0) (.add (.add (.add (.v 11) (.mul 2 (.v 13))) (.mul 4 (.v 2))) (.mul 2 (.v 17)))
private noncomputable def fr743:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 2))) (.v 17))
private noncomputable def fr745:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 13)) (.v 6)) (.v 16)) (.v 8)) (.v 9))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 13))
private noncomputable def fr747:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr748:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 3)) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 1 (.v 10))) (.mul 3 (.v 11))) (.mul 1 (.v 2))) (.mul 19 (.v 4))) (.mul 7 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 5 (.v 0))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr749:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 9) (.mul 3 (.v 4))) (.mul 2 (.v 5))) (.v 1))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 2))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.mul 2 (.v 11))) (.mul 2 (.v 14)))
private noncomputable def fr752:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.mul 3 (.v 4))) (.v 0))
private noncomputable def fr753:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 9)) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 18)) (.v 19)) (.v 20))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 18)) (.v 21))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 3 (.v 2))) (.mul 2 (.v 4))) (.v 7))
private noncomputable def fr758:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 18)) (.v 21))
private noncomputable def fr759:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr760:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 9)) (.mul 2 (.v 0))) (.mul 4 (.v 1))) (.mul 2 (.v 20)))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 11)) (.v 14)) (.v 15)) (.v 18)) (.v 19))
private noncomputable def fr762:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 1)) (.mul 1 (.v 8))) (.mul 1 (.v 6))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 0))) (.mul 19 (.v 2))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 7))) (.mul 4 (.v 4))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr763:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 13)) (.v 5))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 9))) (.mul 2 (.v 18)))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 7)) (.v 13)) (.v 20))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 2)) (.v 7)) (.v 13))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 6)) (.v 10)) (.v 12)) (.v 7)) (.v 16)) (.v 17))
private noncomputable def fr768:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr769:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr770:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 12)) (.mul 1 (.v 14))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 19 (.v 2))) (.mul 7 (.v 17))) (.mul 4 (.v 6))) (.mul 2 (.v 18))) (.mul 4 (.v 13))) (.mul 5 (.v 10))) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr771:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 10)) (.v 5))
private noncomputable def fr772:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 6) (.v 7)) (.v 8)) (.v 20))
private noncomputable def fr773:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.mul 3 (.v 2))) (.mul 2 (.v 4))) (.v 11))
private noncomputable def fr774:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.v 8)) (.v 20))
private noncomputable def fr775:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 16))
private noncomputable def fr776:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 12)) (.mul 2 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr777:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 2))) (.v 10))
private noncomputable def fr778:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 19) (.v 18)) (.v 10)) (.v 21))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 15)) (.v 6)) (.v 18)) (.v 8)) (.v 9))
private noncomputable def fr780:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr781:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 2)) (.mul 2 (.v 6))) (.mul 2 (.v 11)))
private noncomputable def fr782:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 14) (.v 11)) (.v 12)) (.v 18))
private noncomputable def fr783:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 5)) (.mul 1 (.v 6))) (.mul 1 (.v 2))) (.mul 1 (.v 7))) (.mul 3 (.v 8))) (.mul 1 (.v 9))) (.mul 19 (.v 10))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 4 (.v 3))) (.mul 5 (.v 0))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr784:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 6)) (.v 0)) (.v 4))
private noncomputable def fr785:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 5)) (.mul 2 (.v 8))) (.mul 2 (.v 13)))
private noncomputable def fr786:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 15) (.v 13)) (.v 0)) (.v 21))
private noncomputable def fr787:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.mul 4 (.v 7))) (.v 3))
private noncomputable def fr788:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 2)) (.mul 1 (.v 8))) (.mul 1 (.v 6))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 1))) (.mul 19 (.v 0))) (.mul 7 (.v 11))) (.mul 4 (.v 12))) (.mul 2 (.v 7))) (.mul 4 (.v 4))) (.mul 5 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fr789:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.k 4)) (.v 2)) (.mul 2 (.v 10))) (.mul 2 (.v 7)))
private noncomputable def fr790:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 12))) (.v 2)) (.v 13))
private noncomputable def fr792:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 14))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 12))) (.mul 1 (.v 15))) (.mul 19 (.v 2))) (.mul 7 (.v 16))) (.mul 4 (.v 6))) (.mul 2 (.v 17))) (.mul 4 (.v 11))) (.mul 5 (.v 18))) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr793:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 18)) (.v 5))
private noncomputable def fr794:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 12))
private noncomputable def fr795:FQ.R:=.le (.k 0) (.add (.add (.add (.v 10) (.mul 2 (.v 12))) (.mul 4 (.v 2))) (.mul 2 (.v 18)))
private noncomputable def fr796:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 15))
private noncomputable def fr797:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 12)) (.v 6)) (.v 17)) (.v 8)) (.v 9))
private noncomputable def fr798:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 3 (.v 14))) (.mul 1 (.v 15))) (.mul 19 (.v 6))) (.mul 7 (.v 16))) (.mul 4 (.v 0))) (.mul 2 (.v 17))) (.mul 4 (.v 9))) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr799:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 4)) (.v 10))
private noncomputable def fr800:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 12) (.mul 3 (.v 6))) (.mul 2 (.v 8))) (.v 5))
private noncomputable def fr801:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.mul 2 (.v 14))) (.mul 4 (.v 6))) (.mul 2 (.v 4)))
private noncomputable def fr802:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 2))
private noncomputable def fr803:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 17)) (.v 4)) (.v 20))
private noncomputable def fr804:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 12)) (.v 14)) (.v 0)) (.v 17)) (.v 2)) (.v 3))
private noncomputable def fr805:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 10)) (.mul 1 (.v 12))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 13))) (.mul 1 (.v 14))) (.mul 19 (.v 2))) (.mul 7 (.v 15))) (.mul 4 (.v 6))) (.mul 2 (.v 16))) (.mul 4 (.v 11))) (.mul 5 (.v 17))) (.mul 2 (.v 7))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr806:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 13))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.add (.add (.add (.v 10) (.mul 2 (.v 13))) (.mul 4 (.v 2))) (.mul 2 (.v 17)))
private noncomputable def fr808:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 10)) (.mul 2 (.v 0))) (.mul 4 (.v 1))) (.mul 2 (.v 19)))
private noncomputable def fr809:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr810:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 11))) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 3 (.v 14))) (.mul 1 (.v 6))) (.mul 19 (.v 8))) (.mul 7 (.v 15))) (.mul 4 (.v 0))) (.mul 2 (.v 16))) (.mul 4 (.v 10))) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.mul 2 (.v 17))) (.k 0)
private noncomputable def fr811:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 4)) (.v 18))
private noncomputable def fr812:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 12) (.mul 3 (.v 8))) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr813:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.mul 2 (.v 14))) (.mul 4 (.v 8))) (.mul 2 (.v 4)))
private noncomputable def fr814:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr815:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 8))) (.v 4))
private noncomputable def fr816:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 12)) (.v 14)) (.v 0)) (.v 16)) (.v 2)) (.v 3))
private noncomputable def fr817:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 7)) (.mul 1 (.v 12))) (.mul 1 (.v 13))) (.mul 1 (.v 14))) (.mul 3 (.v 15))) (.mul 1 (.v 6))) (.mul 19 (.v 8))) (.mul 7 (.v 16))) (.mul 4 (.v 0))) (.mul 2 (.v 17))) (.mul 4 (.v 10))) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.mul 2 (.v 18))) (.k 0)
private noncomputable def fr818:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 4)) (.v 11))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 13) (.mul 3 (.v 8))) (.mul 2 (.v 9))) (.v 5))
private noncomputable def fr820:FQ.R:=.le (.k 0) (.add (.add (.add (.v 7) (.mul 2 (.v 15))) (.mul 4 (.v 8))) (.mul 2 (.v 4)))
private noncomputable def fr821:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 20)))
private noncomputable def fr822:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.mul 2 (.v 14)))
private noncomputable def fr823:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 18) (.v 17)) (.v 4)) (.v 21))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 13)) (.v 15)) (.v 0)) (.v 17)) (.v 2)) (.v 3))
private noncomputable def fr825:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 1)) (.mul 2 (.v 6))) (.mul 4 (.v 11))) (.mul 2 (.v 19)))
private noncomputable def fr826:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 16) (.v 9)) (.v 14)) (.v 20))
private noncomputable def fr827:FQ.R:=.le (.k 0) (.add (.add (.add (.v 9) (.mul 2 (.v 11))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 6)) (.v 22))
private noncomputable def fr829:FQ.R:=.le (.k 0) (.add (.add (.add (.v 10) (.mul 2 (.v 12))) (.mul 4 (.v 2))) (.mul 2 (.v 6)))
private noncomputable def fr830:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 14))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 0))) (.v 11))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 13) (.v 10)) (.v 11)) (.v 17))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr834:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 13)) (.mul 1 (.v 14))) (.mul 1 (.v 0))) (.mul 1 (.v 1))) (.mul 3 (.v 15))) (.mul 1 (.v 16))) (.mul 19 (.v 2))) (.mul 7 (.v 17))) (.mul 4 (.v 6))) (.mul 2 (.v 18))) (.mul 4 (.v 12))) (.mul 5 (.v 10))) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.k 0)
private noncomputable def fr835:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 11))
private noncomputable def fr836:FQ.R:=.le (.k 0) (.add (.add (.add (.v 13) (.mul 2 (.v 15))) (.mul 4 (.v 2))) (.mul 2 (.v 10)))
private noncomputable def fr837:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 2))) (.v 10))
private noncomputable def fr838:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 15))
private noncomputable def fr839:FQ.R:=.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.mul 4 (.v 6)) (.mul 1 (.v 7))) (.mul 1 (.v 8))) (.mul 1 (.v 9))) (.mul 3 (.v 10))) (.mul 1 (.v 11))) (.mul 19 (.v 12))) (.mul 7 (.v 13))) (.mul 4 (.v 0))) (.mul 2 (.v 14))) (.mul 4 (.v 4))) (.mul 5 (.v 15))) (.mul 2 (.v 1))) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fr840:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 15)) (.v 5))
private noncomputable def fr841:FQ.R:=.le (.k 0) (.add (.add (.add (.v 6) (.mul 2 (.v 10))) (.mul 4 (.v 12))) (.mul 2 (.v 15)))
private noncomputable def fr842:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 6)) (.mul 2 (.v 8))) (.mul 4 (.v 9))) (.mul 2 (.v 17)))
private noncomputable def fr843:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 8)) (.v 10)) (.v 0)) (.v 14)) (.v 2)) (.v 3))
private noncomputable def fr844:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.neg (.k 4)) (.v 10)) (.mul 2 (.v 0))) (.mul 4 (.v 1))) (.mul 2 (.v 20)))
private noncomputable def fr845:FQ.R:=.le (.k 0) (.add (.add (.sub (.v 17) (.v 15)) (.v 6)) (.v 21))
private noncomputable def fr846:FQ.R:=.le (.k 0) (.add (.sub (.sub (.neg (.k 2)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def frc0:List FQ.C:=[⟨[fr433,fr434,fr435],[1,1,1]⟩,⟨[fr433,fr434,fr435],[1,1,1]⟩,⟨[fr433,fr434,fr435],[1,1,1]⟩,⟨[fr433,fr434,fr435],[1,1,1]⟩,⟨[fr0,fr833,fr141],[2,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr5,fr142,fr846,fr2],[1,1,1,1]⟩]
private theorem frk1:FQ.allOk 3 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4],[4,1,1,4,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr591,fr414,fr592,fr593,fr594,fr595],[1,1,1,4,2,1]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr89,fr458,fr459,fr146,fr460,fr461,fr462],[1,2,1,1,1,2,2]⟩]
private theorem frk4:FQ.allOk 8 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr34,fr319,fr320,fr146,fr321,fr206,fr322,fr323,fr324],[8,1,2,1,1,1,4,4,4,2]⟩,⟨[fr137,fr504,fr493,fr494,fr113,fr206,fr505,fr497,fr506,fr507,fr508],[1,8,2,1,2,4,1,2,2,8,2]⟩]
private theorem frk5:FQ.allOk 10 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr5,fr80,fr81,fr584,fr585,fr83,fr666,fr85,fr22,fr86,fr242,fr15,fr88],[8,2,2,4,4,2,2,10,14,8,9,4,1]⟩]
private theorem frk6:FQ.allOk 16 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr5,fr6,fr2,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17],[4,4,4,1,1,3,2,1,1,5,7,2,2,1]⟩,⟨[fr5,fr80,fr81,fr82,fr10,fr83,fr84,fr85,fr22,fr86,fr9,fr15,fr87,fr88],[8,2,2,8,4,2,2,10,14,8,3,4,4,5]⟩,⟨[fr5,fr80,fr81,fr14,fr584,fr585,fr586,fr83,fr85,fr86,fr587,fr588,fr589,fr88],[8,2,2,14,4,4,2,2,10,16,9,4,4,1]⟩,⟨[fr5,fr80,fr81,fr584,fr19,fr585,fr586,fr83,fr85,fr22,fr86,fr609,fr588,fr589],[4,1,1,2,9,2,1,1,5,7,8,5,2,2]⟩,⟨[fr5,fr57,fr35,fr58,fr8,fr60,fr2,fr61,fr656,fr62,fr657,fr63,fr31,fr100,fr66],[16,9,16,4,4,8,9,8,9,4,4,2,28,8,2]⟩,⟨[fr18,fr19,fr20,fr67,fr68,fr44,fr658,fr659,fr660,fr72,fr661,fr74,fr75,fr77,fr78,fr79],[6,6,16,4,4,28,2,2,3,4,1,14,22,8,6,2]⟩,⟨[fr5,fr80,fr81,fr82,fr10,fr83,fr84,fr85,fr22,fr86,fr9,fr15,fr87,fr88],[8,2,2,8,4,2,2,10,14,8,3,4,4,5]⟩,⟨[fr5,fr80,fr81,fr662,fr663,fr213,fr664,fr665,fr83,fr666,fr22,fr86,fr9,fr15,fr88],[8,2,2,5,4,5,4,5,2,2,14,8,1,4,1]⟩,⟨[fr18,fr36,fr20,fr667,fr68,fr134,fr127,fr668,fr669,fr318,fr75,fr24,fr77,fr670],[4,2,8,2,2,6,10,5,3,14,18,8,4,4]⟩,⟨[fr5,fr6,fr2,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17],[4,4,4,1,1,3,2,1,1,5,7,2,2,1]⟩,⟨[fr18,fr19,fr20,fr671,fr68,fr134,fr127,fr672,fr673,fr669,fr674,fr44,fr92,fr77,fr670],[4,10,8,2,2,4,6,1,2,2,8,14,3,4,4]⟩,⟨[fr5,fr6,fr675,fr507,fr9,fr584,fr585,fr676,fr401,fr14,fr677,fr588,fr589],[26,8,2,2,2,4,4,3,2,14,5,4,4]⟩,⟨[fr5,fr6,fr707,fr708,fr60,fr61,fr710,fr401,fr716,fr402,fr140,fr403,fr429,fr100,fr17],[2,8,2,2,4,4,1,2,1,8,14,10,5,4,1]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25,fr26,fr27,fr28,fr29,fr30,fr31,fr32,fr33],[8,14,16,2,2,4,4,10,16,4,5,20,28,9,8,8]⟩,⟨[fr5,fr57,fr35,fr58,fr8,fr59,fr60,fr2,fr61,fr62,fr63,fr31,fr64,fr65,fr66],[8,1,4,1,1,5,2,1,2,1,3,7,2,2,3]⟩,⟨[fr137,fr35,fr138,fr8,fr92,fr60,fr2,fr61,fr62,fr139,fr140,fr141,fr86,fr64,fr65],[1,4,1,1,1,2,1,2,1,3,7,8,3,2,2]⟩,⟨[fr137,fr35,fr138,fr8,fr59,fr60,fr2,fr61,fr62,fr139,fr140,fr141,fr64,fr65,fr66],[1,4,1,1,5,2,1,2,1,3,7,8,2,2,3]⟩,⟨[fr18,fr19,fr20,fr220,fr335,fr336,fr25,fr159,fr337,fr338,fr339,fr340,fr30,fr68,fr32,fr341],[4,4,8,2,2,2,4,6,1,2,2,10,14,5,4,4]⟩,⟨[fr5,fr6,fr2,fr348,fr349,fr59,fr60,fr61,fr62,fr350,fr31,fr64,fr65,fr66],[7,4,1,1,1,5,2,2,1,4,7,2,2,3]⟩,⟨[fr5,fr6,fr2,fr348,fr349,fr59,fr60,fr61,fr62,fr350,fr31,fr64,fr65,fr66],[7,4,1,1,1,5,2,2,1,4,7,2,2,3]⟩,⟨[fr5,fr6,fr398,fr399,fr400,fr60,fr61,fr401,fr402,fr140,fr403,fr64,fr65,fr17],[4,1,1,1,5,2,2,1,4,7,7,2,2,3]⟩,⟨[fr5,fr6,fr398,fr399,fr400,fr60,fr61,fr401,fr402,fr140,fr403,fr64,fr65,fr17],[4,1,1,1,5,2,2,1,4,7,7,2,2,3]⟩,⟨[fr5,fr6,fr463,fr36,fr464,fr92,fr60,fr465,fr466,fr61,fr467,fr468,fr469,fr31,fr64,fr65],[8,4,8,8,1,1,2,23,11,2,1,1,5,7,2,2]⟩,⟨[fr18,fr233,fr114,fr206,fr650,fr98,fr651,fr39,fr220,fr652,fr653,fr654,fr238,fr241,fr124,fr655],[4,3,16,8,12,12,2,2,3,66,32,5,2,14,4,4]⟩,⟨[fr5,fr57,fr35,fr58,fr8,fr59,fr60,fr2,fr61,fr62,fr63,fr31,fr64,fr65,fr66],[8,1,4,1,1,5,2,1,2,1,3,7,2,2,3]⟩,⟨[fr5,fr57,fr35,fr19,fr694,fr695,fr696,fr2,fr697,fr698,fr699,fr700,fr701,fr24,fr77,fr205],[20,5,4,16,4,4,8,5,8,7,4,2,6,28,8,2]⟩,⟨[fr18,fr19,fr20,fr220,fr702,fr560,fr30,fr70,fr71,fr703,fr536,fr704,fr705,fr181,fr32,fr706,fr568],[10,10,12,48,12,12,84,14,14,11,12,1,38,70,24,10,6]⟩,⟨[fr5,fr6,fr707,fr708,fr713,fr714,fr94,fr715,fr710,fr401,fr716,fr140,fr403,fr92,fr100,fr17],[2,8,2,2,4,4,4,4,5,2,1,14,10,3,4,1]⟩,⟨[fr5,fr57,fr35,fr19,fr723,fr724,fr696,fr2,fr697,fr698,fr699,fr700,fr701,fr24,fr77,fr205],[12,5,16,4,4,4,8,5,8,9,4,4,6,28,8,2]⟩,⟨[fr5,fr6,fr398,fr399,fr709,fr286,fr710,fr401,fr711,fr402,fr140,fr403,fr92,fr100,fr712,fr17],[8,2,2,2,8,4,2,2,2,8,14,6,7,4,4,5]⟩,⟨[fr5,fr6,fr2,fr348,fr349,fr59,fr60,fr61,fr62,fr350,fr31,fr64,fr65,fr66],[7,4,1,1,1,5,2,2,1,4,7,2,2,3]⟩,⟨[fr5,fr6,fr398,fr399,fr400,fr60,fr61,fr401,fr402,fr140,fr403,fr64,fr65,fr17],[4,1,1,1,5,2,2,1,4,7,7,2,2,3]⟩,⟨[fr18,fr19,fr20,fr220,fr335,fr336,fr25,fr159,fr337,fr338,fr339,fr340,fr30,fr68,fr32,fr341],[4,4,8,2,2,2,4,6,1,2,2,10,14,5,4,4]⟩,⟨[fr18,fr19,fr20,fr220,fr335,fr336,fr25,fr159,fr337,fr338,fr339,fr30,fr39,fr32,fr341],[2,7,4,1,1,1,2,3,3,1,1,7,5,2,2]⟩,⟨[fr18,fr19,fr20,fr220,fr335,fr336,fr25,fr159,fr338,fr339,fr340,fr30,fr75,fr68,fr32,fr341],[2,1,4,1,1,1,2,3,1,1,6,7,1,3,2,2]⟩,⟨[fr5,fr6,fr675,fr830,fr9,fr663,fr664,fr676,fr401,fr831,fr14,fr123,fr677,fr832,fr65],[20,8,2,2,2,4,4,3,2,2,14,2,3,4,4]⟩,⟨[fr5,fr6,fr2,fr348,fr349,fr59,fr60,fr61,fr62,fr350,fr31,fr64,fr65,fr66],[7,4,1,1,1,5,2,2,1,4,7,2,2,3]⟩,⟨[fr18,fr19,fr20,fr839,fr840,fr25,fr127,fr841,fr673,fr842,fr191,fr181,fr24,fr32,fr843],[2,4,1,1,1,2,3,3,1,1,7,7,5,2,2]⟩,⟨[fr5,fr6,fr398,fr399,fr400,fr60,fr61,fr401,fr402,fr140,fr403,fr64,fr65,fr17],[4,1,1,1,5,2,2,1,4,7,7,2,2,3]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr34,fr35,fr36,fr20,fr37,fr38,fr31,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46,fr47],[24,3,67,3,16,6,4,4,4,8,3,8,1,28,16,8,8]⟩,⟨[fr18,fr19,fr20,fr67,fr68,fr44,fr69,fr70,fr71,fr72,fr73,fr74,fr75,fr76,fr47,fr77,fr78,fr79],[1,5,8,2,2,14,2,1,1,2,1,9,11,1,1,3,3,3]⟩,⟨[fr89,fr2,fr35,fr90,fr9,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr99,fr100,fr101,fr66],[5,11,16,4,4,20,12,8,10,5,4,4,28,21,8,8,4]⟩,⟨[fr0,fr111,fr112,fr113,fr114,fr115,fr116,fr39,fr117,fr118,fr119,fr120,fr121,fr122,fr123,fr14,fr124,fr125],[40,18,5,9,36,10,9,9,5,22,35,11,25,63,81,11,18,18]⟩,⟨[fr5,fr142,fr143,fr19,fr144,fr145,fr146,fr147,fr31,fr148,fr35,fr149,fr150,fr39,fr151,fr47,fr152,fr153],[33,1,16,16,5,3,5,4,4,8,13,8,3,28,8,8,12,2]⟩,⟨[fr154,fr155,fr19,fr156,fr157,fr146,fr158,fr31,fr148,fr35,fr159,fr149,fr108,fr109,fr151,fr47,fr152,fr153],[4,16,16,2,3,2,4,4,8,13,12,8,28,36,8,8,12,8]⟩,⟨[fr18,fr19,fr20,fr220,fr369,fr140,fr370,fr255,fr118,fr165,fr238,fr371,fr372,fr170,fr24,fr124,fr373],[8,2,16,4,2,2,4,4,10,16,4,5,24,28,13,8,8]⟩,⟨[fr0,fr111,fr112,fr385,fr127,fr159,fr386,fr165,fr387,fr388,fr230,fr389,fr227,fr390,fr86,fr135,fr391,fr392],[8,16,7,12,9,32,2,8,8,8,56,7,8,20,47,16,16,4]⟩,⟨[fr18,fr112,fr220,fr114,fr206,fr419,fr405,fr420,fr421,fr422,fr26,fr423,fr122,fr123,fr124,fr424,fr245],[4,3,1,8,2,2,2,8,2,3,2,2,14,13,4,4,2]⟩,⟨[fr137,fr35,fr493,fr494,fr113,fr495,fr14,fr148,fr127,fr149,fr496,fr72,fr497,fr498,fr39,fr499,fr47,fr500],[1,4,2,1,2,1,1,2,13,2,2,1,2,7,7,2,2,7]⟩,⟨[fr154,fr155,fr19,fr20,fr610,fr611,fr612,fr148,fr127,fr149,fr613,fr614,fr615,fr108,fr109,fr616,fr499,fr47],[2,1,4,16,1,4,4,8,32,8,3,2,18,28,30,18,8,8]⟩,⟨[fr18,fr233,fr114,fr206,fr678,fr31,fr70,fr220,fr71,fr679,fr680,fr681,fr191,fr242,fr682,fr47,fr683,fr684],[10,3,10,32,8,8,6,3,6,8,5,24,56,74,16,16,10,4]⟩,⟨[fr5,fr142,fr143,fr19,fr144,fr145,fr146,fr147,fr31,fr148,fr35,fr149,fr150,fr39,fr151,fr47,fr152,fr153],[33,1,16,16,5,3,5,4,4,8,13,8,3,28,8,8,12,2]⟩,⟨[fr154,fr155,fr19,fr156,fr157,fr146,fr158,fr31,fr148,fr35,fr149,fr685,fr108,fr109,fr151,fr47,fr152,fr153],[1,16,16,5,3,5,4,4,8,13,8,3,28,33,8,8,12,2]⟩,⟨[fr5,fr6,fr707,fr708,fr709,fr286,fr287,fr288,fr710,fr401,fr711,fr402,fr140,fr403,fr92,fr100,fr712,fr17],[2,8,2,2,4,2,2,2,1,2,1,8,14,10,1,4,2,3]⟩,⟨[fr18,fr36,fr20,fr220,fr717,fr560,fr70,fr118,fr159,fr71,fr718,fr719,fr705,fr191,fr181,fr39,fr32,fr341],[1,1,1,4,1,1,1,2,3,1,2,1,1,7,8,2,2,1]⟩,⟨[fr89,fr595,fr747,fr220,fr114,fr748,fr327,fr309,fr749,fr310,fr750,fr751,fr752,fr318,fr753,fr75,fr32,fr684],[1,1,2,8,2,2,2,4,1,4,1,2,8,14,7,9,4,1]⟩,⟨[fr5,fr6,fr398,fr399,fr709,fr9,fr286,fr780,fr401,fr781,fr711,fr402,fr140,fr403,fr782,fr47,fr712],[4,1,1,1,4,7,2,1,1,1,1,4,7,7,2,2,2]⟩,⟨[fr5,fr142,fr143,fr19,fr20,fr787,fr788,fr763,fr148,fr35,fr149,fr311,fr789,fr108,fr499,fr47,fr766,fr568],[102,6,22,32,8,3,8,8,16,19,16,2,10,56,16,16,32,4]⟩,⟨[fr479,fr737,fr790,fr5,fr26,fr805,fr739,fr414,fr19,fr486,fr806,fr807,fr648,fr122,fr109,fr135,fr745],[1,8,4,7,16,4,4,1,5,46,20,12,4,28,21,8,8]⟩]
private theorem frk9:FQ.allOk 19 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr34,fr35,fr48,fr20,fr37,fr49,fr31,fr39,fr50,fr51,fr52,fr53,fr54,fr30,fr45,fr55,fr56],[48,3,107,3,32,12,8,8,8,16,3,16,8,12,56,20,16,16]⟩,⟨[fr89,fr102,fr19,fr20,fr103,fr68,fr104,fr14,fr105,fr106,fr72,fr107,fr108,fr109,fr77,fr110,fr79],[5,5,16,16,4,4,20,12,8,5,4,4,28,21,8,8,4]⟩,⟨[fr0,fr111,fr112,fr113,fr126,fr127,fr128,fr129,fr30,fr130,fr131,fr94,fr132,fr133,fr134,fr86,fr24,fr135,fr136],[80,16,5,8,5,32,20,8,8,5,24,40,12,20,56,77,32,16,16]⟩,⟨[fr0,fr34,fr35,fr19,fr20,fr37,fr160,fr140,fr161,fr162,fr163,fr164,fr165,fr166,fr167,fr168,fr169,fr170,fr135,fr171],[8,1,40,8,32,2,1,1,8,8,16,1,44,16,8,4,36,56,16,26]⟩,⟨[fr18,fr112,fr220,fr221,fr127,fr159,fr26,fr222,fr223,fr224,fr225,fr226,fr227,fr228,fr229,fr230,fr135,fr231,fr232],[28,11,119,22,17,16,64,16,16,4,11,4,16,6,36,112,32,28,8]⟩,⟨[fr18,fr233,fr114,fr206,fr127,fr234,fr235,fr236,fr220,fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr56,fr244,fr245],[6,1,6,8,32,8,8,10,1,10,8,7,24,56,78,16,16,6,4]⟩,⟨[fr0,fr34,fr35,fr48,fr20,fr220,fr246,fr247,fr248,fr163,fr249,fr165,fr166,fr250,fr251,fr252,fr170,fr135,fr253],[16,1,41,1,8,32,4,8,8,16,1,40,16,8,4,36,56,16,24]⟩,⟨[fr5,fr6,fr2,fr35,fr284,fr285,fr286,fr287,fr288,fr289,fr290,fr291,fr292,fr31,fr293,fr56,fr100,fr294,fr66],[84,20,12,48,12,12,10,14,14,12,5,5,48,84,12,12,12,10,16]⟩,⟨[fr18,fr233,fr114,fr206,fr127,fr234,fr235,fr236,fr220,fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr56,fr244,fr245],[6,1,6,8,32,8,8,10,1,10,8,7,24,56,78,16,16,6,4]⟩,⟨[fr5,fr142,fr143,fr19,fr20,fr305,fr306,fr22,fr307,fr308,fr309,fr35,fr310,fr311,fr44,fr312,fr56,fr313,fr314],[31,3,16,4,16,5,4,5,4,4,8,12,8,1,28,8,8,12,2]⟩,⟨[fr154,fr155,fr19,fr20,fr315,fr316,fr22,fr317,fr308,fr309,fr35,fr26,fr310,fr318,fr109,fr312,fr56,fr313,fr314],[1,4,1,4,1,1,1,1,1,2,3,1,2,7,8,2,2,3,1]⟩,⟨[fr89,fr2,fr325,fr20,fr220,fr114,fr326,fr327,fr31,fr328,fr329,fr330,fr331,fr332,fr333,fr44,fr32,fr334],[1,13,2,15,16,4,4,4,20,8,1,2,4,4,16,28,8,8]⟩,⟨[fr0,fr34,fr35,fr36,fr342,fr114,fr343,fr127,fr344,fr345,fr44,fr50,fr346,fr52,fr30,fr347,fr55,fr56],[12,2,30,2,1,8,3,2,2,2,2,4,2,4,14,7,4,4]⟩,⟨[fr0,fr34,fr35,fr48,fr20,fr37,fr206,fr351,fr352,fr163,fr114,fr51,fr166,fr250,fr353,fr252,fr170,fr135,fr171],[36,1,13,1,16,9,4,4,4,8,5,1,8,4,4,20,28,8,2]⟩,⟨[fr5,fr142,fr143,fr19,fr20,fr305,fr306,fr22,fr383,fr384,fr309,fr35,fr310,fr311,fr44,fr312,fr56,fr313,fr314],[31,3,16,16,4,5,4,5,4,4,8,12,8,1,28,8,8,16,2]⟩,⟨[fr0,fr34,fr35,fr393,fr220,fr394,fr395,fr186,fr24,fr174,fr396,fr188,fr189,fr190,fr191,fr181,fr124,fr397],[8,1,16,2,4,4,4,15,20,8,1,4,4,20,28,13,8,8]⟩,⟨[fr0,fr34,fr414,fr19,fr183,fr114,fr415,fr355,fr50,fr220,fr416,fr131,fr26,fr52,fr417,fr180,fr191,fr181,fr418,fr124],[18,2,3,12,3,3,3,3,6,2,2,4,5,6,2,10,21,24,3,6]⟩,⟨[fr154,fr155,fr19,fr20,fr315,fr316,fr22,fr457,fr384,fr309,fr35,fr26,fr310,fr318,fr109,fr312,fr56,fr313,fr314],[1,4,4,1,1,1,1,1,1,2,3,1,2,7,8,2,2,4,1]⟩,⟨[fr137,fr35,fr19,fr20,fr470,fr471,fr146,fr472,fr473,fr309,fr474,fr475,fr310,fr476,fr178,fr477,fr44,fr478,fr56],[1,28,4,16,30,1,30,4,4,8,88,42,8,3,4,18,28,8,8]⟩,⟨[fr154,fr155,fr19,fr20,fr315,fr316,fr22,fr317,fr308,fr309,fr26,fr310,fr501,fr502,fr503,fr44,fr312,fr56,fr314],[4,5,4,16,6,5,6,4,4,8,56,8,7,8,26,28,8,8,30]⟩,⟨[fr89,fr2,fr102,fr19,fr20,fr532,fr146,fr533,fr31,fr534,fr535,fr536,fr119,fr537,fr44,fr538,fr539,fr56,fr540,fr153],[3,41,3,26,32,26,26,8,8,3,20,8,16,52,56,4,16,16,16,4]⟩,⟨[fr89,fr2,fr102,fr19,fr20,fr532,fr146,fr533,fr31,fr534,fr535,fr536,fr119,fr557,fr537,fr44,fr558,fr539,fr56,fr540,fr153],[1,42,1,7,16,3,3,4,4,1,4,4,8,4,16,28,4,8,8,8,2]⟩,⟨[fr137,fr35,fr19,fr20,fr470,fr471,fr146,fr472,fr473,fr44,fr309,fr310,fr476,fr178,fr477,fr141,fr478,fr56,fr153],[1,6,4,16,8,1,8,4,4,28,8,8,3,4,18,22,8,8,2]⟩,⟨[fr89,fr102,fr19,fr20,fr618,fr619,fr140,fr620,fr39,fr621,fr622,fr623,fr624,fr94,fr241,fr109,fr625,fr56,fr626,fr171],[6,6,9,16,2,9,9,4,4,22,6,6,4,8,28,29,8,8,8,2]⟩,⟨[fr18,fr233,fr114,fr206,fr127,fr686,fr108,fr687,fr688,fr224,fr220,fr689,fr690,fr226,fr691,fr692,fr122,fr135,fr693],[2,3,14,2,8,12,12,2,2,2,3,62,30,2,5,2,14,4,2]⟩,⟨[fr5,fr6,fr2,fr35,fr284,fr285,fr286,fr287,fr288,fr720,fr289,fr291,fr292,fr31,fr293,fr56,fr100,fr294,fr66],[64,20,12,48,12,12,10,14,14,5,12,5,48,84,2,2,22,10,16]⟩,⟨[fr18,fr19,fr20,fr220,fr721,fr560,fr70,fr118,fr159,fr71,fr337,fr338,fr719,fr340,fr30,fr722,fr56,fr32,fr341],[6,56,8,32,8,8,10,6,4,10,9,8,3,20,56,2,2,14,6]⟩,⟨[fr18,fr233,fr114,fr206,fr127,fr234,fr235,fr236,fr220,fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr56,fr244,fr245],[6,1,6,8,32,8,8,10,1,10,8,7,24,56,78,16,16,6,4]⟩,⟨[fr5,fr142,fr143,fr19,fr20,fr305,fr306,fr22,fr307,fr308,fr309,fr35,fr310,fr311,fr44,fr312,fr56,fr313,fr314],[31,3,16,4,16,5,4,5,4,4,8,12,8,1,28,8,8,12,2]⟩,⟨[fr154,fr155,fr19,fr20,fr315,fr316,fr22,fr317,fr308,fr309,fr35,fr310,fr614,fr318,fr109,fr312,fr56,fr313,fr314],[3,16,4,16,5,4,5,4,4,8,12,8,1,28,31,8,8,12,2]⟩,⟨[fr479,fr737,fr5,fr159,fr738,fr739,fr518,fr414,fr740,fr19,fr741,fr742,fr648,fr743,fr744,fr109,fr135,fr745,fr746],[2,6,4,32,8,8,56,2,10,2,10,11,8,5,26,32,16,6,6]⟩,⟨[fr89,fr2,fr325,fr20,fr220,fr114,fr326,fr327,fr31,fr328,fr329,fr330,fr331,fr332,fr333,fr44,fr32,fr334],[1,13,2,15,16,4,4,4,20,8,1,2,4,4,16,28,8,8]⟩,⟨[fr479,fr737,fr790,fr5,fr26,fr791,fr191,fr792,fr793,fr414,fr19,fr486,fr794,fr795,fr796,fr230,fr282,fr797],[1,8,4,28,16,21,21,4,4,1,5,130,62,12,4,28,8,8]⟩,⟨[fr5,fr142,fr143,fr19,fr20,fr305,fr306,fr22,fr383,fr384,fr309,fr35,fr310,fr311,fr44,fr312,fr56,fr313,fr314],[31,3,16,16,4,5,4,5,4,4,8,12,8,1,28,8,8,16,2]⟩,⟨[fr479,fr737,fr790,fr26,fr805,fr739,fr414,fr19,fr131,fr486,fr806,fr807,fr648,fr808,fr122,fr109,fr135,fr745],[2,16,1,32,8,8,2,3,14,64,40,24,8,7,56,56,16,16]⟩,⟨[fr18,fr112,fr113,fr809,fr159,fr810,fr811,fr812,fr131,fr119,fr813,fr814,fr815,fr122,fr403,fr442,fr124,fr816],[20,12,10,24,40,10,10,12,18,26,5,9,2,70,80,10,20,20]⟩]
private theorem frk10:FQ.allOk 20 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr479,fr737,fr790,fr5,fr26,fr791,fr191,fr792,fr793,fr414,fr19,fr486,fr794,fr795,fr796,fr230,fr282,fr797],[1,8,4,28,16,21,21,4,4,1,5,130,62,12,4,28,8,8]⟩,⟨[fr5,fr142,fr143,fr19,fr20,fr305,fr306,fr22,fr383,fr384,fr309,fr35,fr310,fr311,fr44,fr312,fr56,fr313,fr314],[31,3,16,16,4,5,4,5,4,4,8,12,8,1,28,8,8,16,2]⟩,⟨[fr154,fr155,fr19,fr20,fr315,fr316,fr22,fr457,fr384,fr309,fr35,fr310,fr614,fr318,fr109,fr312,fr56,fr313,fr314],[3,16,16,4,5,4,5,4,4,8,12,8,1,28,31,8,8,16,2]⟩]
private theorem frk11:FQ.allOk 20 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr34,fr35,fr19,fr20,fr37,fr172,fr173,fr30,fr174,fr175,fr176,fr177,fr178,fr179,fr180,fr181,fr124,fr182,fr153],[8,1,15,8,32,2,8,8,56,8,8,1,8,8,4,36,41,16,8,12]⟩,⟨[fr0,fr34,fr35,fr19,fr183,fr184,fr185,fr186,fr174,fr175,fr187,fr177,fr188,fr189,fr190,fr191,fr181,fr124,fr192,fr193],[8,1,8,32,2,8,8,15,8,8,1,8,8,4,36,56,41,16,8,12]⟩,⟨[fr89,fr2,fr35,fr19,fr194,fr195,fr196,fr105,fr197,fr198,fr199,fr114,fr200,fr201,fr202,fr108,fr203,fr77,fr204,fr205],[5,3,4,16,4,4,18,4,4,8,5,4,4,4,2,28,25,8,4,8]⟩,⟨[fr0,fr111,fr112,fr113,fr114,fr206,fr207,fr208,fr209,fr210,fr211,fr212,fr213,fr214,fr215,fr216,fr134,fr217,fr135,fr218,fr219],[32,9,4,9,9,36,8,9,9,9,4,14,23,9,7,29,63,72,18,9,2]⟩,⟨[fr0,fr34,fr35,fr48,fr20,fr220,fr114,fr354,fr355,fr24,fr50,fr364,fr365,fr52,fr357,fr358,fr30,fr366,fr367,fr368],[8,1,20,1,4,4,1,1,1,19,2,1,9,2,1,4,7,4,2,2]⟩,⟨[fr0,fr34,fr35,fr48,fr20,fr220,fr114,fr354,fr355,fr24,fr50,fr364,fr365,fr52,fr357,fr358,fr30,fr366,fr367,fr368],[8,1,20,1,4,4,1,1,1,19,2,1,9,2,1,4,7,4,2,2]⟩,⟨[fr0,fr34,fr48,fr20,fr37,fr206,fr351,fr352,fr267,fr44,fr256,fr51,fr250,fr268,fr252,fr241,fr262,fr445,fr135,fr446],[16,1,1,16,4,4,4,4,16,28,8,1,4,4,20,28,13,4,8,8]⟩,⟨[fr479,fr113,fr521,fr206,fr481,fr522,fr98,fr523,fr524,fr414,fr525,fr6,fr526,fr527,fr528,fr529,fr30,fr530,fr531,fr368],[1,4,3,16,5,4,5,4,4,1,8,50,8,5,8,26,28,28,8,8]⟩,⟨[fr89,fr2,fr102,fr19,fr20,fr220,fr541,fr22,fr542,fr543,fr544,fr545,fr546,fr213,fr547,fr548,fr30,fr549,fr550,fr368,fr551,fr314],[3,57,3,18,8,32,18,18,8,8,3,16,8,16,4,44,56,4,16,16,16,4]⟩,⟨[fr89,fr2,fr102,fr19,fr20,fr220,fr559,fr560,fr309,fr561,fr310,fr562,fr536,fr119,fr563,fr564,fr44,fr565,fr566,fr368,fr567,fr568],[5,281,5,20,24,96,24,24,8,5,8,12,24,40,32,76,168,20,48,48,40,12]⟩,⟨[fr479,fr480,fr2,fr102,fr5,fr206,fr569,fr570,fr485,fr118,fr571,fr572,fr573,fr574,fr30,fr39,fr575,fr576,fr577,fr368,fr551,fr578],[4,9,217,5,28,64,16,16,9,32,4,16,32,36,112,52,32,32,32,32,32,12]⟩,⟨[fr479,fr480,fr2,fr22,fr127,fr579,fr580,fr414,fr525,fr485,fr526,fr581,fr468,fr582,fr30,fr181,fr577,fr368,fr583],[4,1,116,4,64,16,16,3,32,1,32,4,12,68,112,44,32,32,12]⟩,⟨[fr479,fr480,fr22,fr127,fr579,fr580,fr414,fr525,fr485,fr6,fr526,fr581,fr468,fr582,fr191,fr109,fr617,fr577,fr368],[4,1,4,64,16,16,3,32,1,88,32,4,12,68,112,116,56,32,32]⟩,⟨[fr89,fr102,fr19,fr20,fr618,fr627,fr628,fr98,fr629,fr630,fr631,fr622,fr632,fr227,fr633,fr134,fr109,fr462,fr634,fr368,fr635,fr636],[11,11,8,32,4,4,2,4,8,8,42,11,10,8,16,56,67,24,16,16,16,4]⟩,⟨[fr479,fr480,fr22,fr127,fr637,fr638,fr318,fr639,fr512,fr640,fr414,fr485,fr515,fr198,fr122,fr109,fr9,fr641,fr368,fr642,fr520],[9,7,2,8,1,7,7,2,2,18,2,7,10,4,14,16,34,4,4,4,10]⟩,⟨[fr479,fr480,fr102,fr206,fr643,fr644,fr108,fr645,fr608,fr646,fr485,fr647,fr648,fr198,fr122,fr109,fr530,fr590,fr641,fr368,fr649],[2,11,9,32,4,2,2,8,8,38,11,6,8,16,56,65,6,18,16,16,16]⟩,⟨[fr5,fr57,fr35,fr19,fr725,fr726,fr727,fr728,fr729,fr2,fr730,fr731,fr732,fr733,fr39,fr734,fr368,fr735,fr736,fr79],[24,20,16,4,6,4,4,6,2,14,2,4,1,3,28,8,8,16,6,8]⟩,⟨[fr154,fr155,fr19,fr20,fr610,fr762,fr763,fr728,fr729,fr35,fr730,fr614,fr764,fr108,fr109,fr765,fr368,fr766,fr767,fr568],[2,74,64,16,21,16,16,20,12,53,12,14,10,112,114,32,32,64,20,28]⟩,⟨[fr18,fr112,fr220,fr221,fr127,fr159,fr798,fr799,fr224,fr800,fr226,fr801,fr377,fr230,fr802,fr803,fr368,fr135,fr804,fr232],[6,6,82,12,32,8,8,8,10,6,10,7,8,56,13,10,10,6,6,4]⟩,⟨[fr154,fr155,fr19,fr20,fr315,fr316,fr22,fr457,fr384,fr309,fr35,fr131,fr310,fr825,fr318,fr109,fr826,fr368,fr313],[4,15,16,4,6,4,6,4,4,8,11,2,8,1,28,32,8,8,16]⟩,⟨[fr479,fr480,fr2,fr22,fr127,fr579,fr580,fr435,fr525,fr485,fr526,fr829,fr468,fr582,fr30,fr507,fr379,fr577,fr368],[4,1,172,4,64,16,16,24,32,1,32,24,12,12,112,3,28,32,32]⟩]
private theorem frk12:FQ.allOk 21 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr34,fr48,fr20,fr220,fr114,fr115,fr254,fr255,fr270,fr256,fr257,fr258,fr259,fr260,fr271,fr261,fr241,fr262,fr135,fr265,fr266],[24,15,15,20,12,48,6,12,12,54,10,14,15,14,12,1,5,84,75,24,10,16]⟩,⟨[fr0,fr34,fr35,fr48,fr20,fr220,fr114,fr354,fr355,fr24,fr174,fr356,fr357,fr358,fr359,fr54,fr30,fr360,fr361,fr362,fr124,fr363],[16,3,67,3,64,64,16,16,16,80,32,3,16,4,16,76,112,4,8,8,24,32]⟩,⟨[fr0,fr111,fr112,fr113,fr114,fr206,fr404,fr405,fr406,fr407,fr212,fr165,fr408,fr409,fr410,fr122,fr123,fr411,fr412,fr362,fr124,fr413],[80,77,30,39,156,39,39,39,1,30,86,133,1,43,113,273,312,20,1,1,77,77]⟩,⟨[fr0,fr111,fr112,fr295,fr206,fr127,fr128,fr165,fr425,fr426,fr303,fr275,fr298,fr278,fr427,fr428,fr429,fr430,fr362,fr282,fr431,fr432],[80,20,5,5,20,96,20,24,24,24,168,28,5,28,24,96,153,28,28,20,20,12]⟩,⟨[fr0,fr34,fr48,fr20,fr37,fr206,fr351,fr352,fr267,fr163,fr51,fr212,fr166,fr250,fr409,fr252,fr241,fr262,fr454,fr455,fr362,fr135],[288,23,23,192,52,48,48,48,16,96,23,24,96,48,12,180,336,343,40,16,16,80]⟩,⟨[fr0,fr111,fr112,fr295,fr206,fr127,fr128,fr165,fr425,fr426,fr456,fr275,fr298,fr278,fr427,fr25,fr429,fr430,fr362,fr282,fr431,fr432],[80,20,29,29,20,96,20,24,24,24,96,28,29,28,24,168,177,28,28,20,20,12]⟩,⟨[fr479,fr480,fr5,fr206,fr481,fr98,fr482,fr483,fr414,fr484,fr485,fr486,fr487,fr488,fr489,fr490,fr491,fr170,fr492,fr362],[4,1,112,64,116,116,16,16,3,32,1,376,176,32,4,16,68,112,32,32]⟩,⟨[fr479,fr480,fr22,fr127,fr509,fr510,fr108,fr511,fr512,fr414,fr513,fr485,fr514,fr515,fr516,fr517,fr518,fr9,fr519,fr362,fr520],[52,11,8,32,60,8,60,8,8,41,16,11,16,60,16,108,56,200,16,16,56]⟩,⟨[fr479,fr480,fr2,fr102,fr5,fr206,fr481,fr98,fr482,fr483,fr485,fr131,fr489,fr490,fr491,fr170,fr552,fr553,fr492,fr362,fr554,fr555],[4,13,71,9,50,64,54,54,16,16,13,32,52,16,116,112,32,16,32,32,32,12]⟩,⟨[fr479,fr480,fr2,fr5,fr206,fr481,fr98,fr482,fr483,fr414,fr484,fr485,fr489,fr490,fr94,fr491,fr170,fr556,fr492,fr362,fr555],[4,1,94,18,64,22,22,16,16,3,32,1,4,16,64,68,112,32,32,32,12]⟩,⟨[fr479,fr480,fr2,fr5,fr206,fr481,fr98,fr482,fr483,fr414,fr484,fr485,fr489,fr490,fr94,fr491,fr170,fr556,fr492,fr362,fr555],[4,1,94,18,64,22,22,16,16,3,32,1,4,16,64,68,112,32,32,32,12]⟩,⟨[fr479,fr480,fr206,fr481,fr98,fr482,fr483,fr170,fr414,fr484,fr485,fr488,fr489,fr490,fr491,fr109,fr590,fr492,fr362,fr555],[4,1,64,4,4,16,16,112,3,32,1,32,4,16,68,112,36,32,32,12]⟩,⟨[fr479,fr480,fr22,fr127,fr509,fr108,fr596,fr30,fr414,fr484,fr485,fr488,fr597,fr598,fr241,fr109,fr9,fr492,fr362,fr520],[52,13,8,32,44,44,8,8,39,16,13,16,60,92,56,72,208,16,16,56]⟩,⟨[fr479,fr480,fr22,fr127,fr509,fr108,fr596,fr608,fr414,fr484,fr485,fr488,fr597,fr598,fr241,fr109,fr9,fr492,fr362,fr520],[36,9,8,32,28,28,8,8,27,16,9,16,36,68,56,64,136,16,16,40]⟩,⟨[fr479,fr480,fr5,fr206,fr569,fr570,fr754,fr755,fr414,fr756,fr19,fr757,fr758,fr572,fr759,fr760,fr191,fr109,fr124,fr761,fr578],[6,36,26,96,24,24,120,34,6,14,54,36,14,24,7,17,168,114,48,34,52]⟩,⟨[fr479,fr737,fr768,fr769,fr5,fr119,fr770,fr771,fr303,fr435,fr414,fr772,fr773,fr774,fr775,fr776,fr777,fr109,fr778,fr362,fr779],[1,6,1,1,4,16,4,4,28,6,1,2,1,2,4,3,12,36,8,8,6]⟩,⟨[fr89,fr2,fr35,fr19,fr783,fr784,fr196,fr68,fr105,fr197,fr198,fr199,fr200,fr201,fr785,fr202,fr108,fr203,fr786,fr362,fr204],[4,8,16,4,4,4,16,16,6,2,8,4,2,4,3,3,28,32,8,8,6]⟩,⟨[fr18,fr112,fr113,fr809,fr159,fr26,fr817,fr818,fr224,fr819,fr212,fr226,fr820,fr821,fr134,fr403,fr822,fr823,fr362,fr135,fr824],[38,16,20,32,80,20,20,20,2,16,42,2,27,21,140,160,32,2,2,38,38]⟩,⟨[fr479,fr737,fr768,fr5,fr165,fr834,fr771,fr303,fr414,fr772,fr835,fr774,fr836,fr775,fr837,fr109,fr778,fr362,fr282,fr779,fr838],[12,44,3,32,192,48,48,336,9,52,3,52,32,48,160,304,52,52,44,44,36]⟩,⟨[fr479,fr480,fr22,fr127,fr579,fr580,fr414,fr525,fr485,fr212,fr526,fr829,fr844,fr582,fr191,fr109,fr181,fr845,fr362],[4,1,16,64,16,16,3,32,1,12,32,2,6,56,112,128,44,32,32]⟩,⟨[fr479,fr737,fr768,fr102,fr165,fr834,fr771,fr640,fr772,fr835,fr6,fr774,fr775,fr25,fr109,fr778,fr362,fr282,fr779,fr838],[4,4,17,13,64,16,16,64,28,17,64,28,16,112,125,28,28,4,4,44]⟩]
private theorem frk13:FQ.allOk 22 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr0,fr34,fr48,fr20,fr220,fr114,fr115,fr254,fr255,fr170,fr256,fr257,fr258,fr259,fr260,fr261,fr169,fr262,fr263,fr264,fr135,fr265,fr266],[80,5,5,80,48,192,20,48,48,336,40,56,5,56,48,20,212,261,8,8,88,40,64]⟩,⟨[fr0,fr34,fr48,fr20,fr220,fr246,fr247,fr248,fr267,fr256,fr257,fr249,fr259,fr250,fr268,fr252,fr241,fr262,fr263,fr264,fr135,fr269,fr253],[80,5,5,48,192,20,48,48,80,40,56,5,56,48,20,212,336,261,8,8,88,40,64]⟩,⟨[fr0,fr111,fr112,fr113,fr126,fr127,fr159,fr272,fr273,fr274,fr275,fr276,fr277,fr198,fr278,fr279,fr280,fr25,fr86,fr281,fr264,fr282,fr283],[80,8,5,16,5,16,64,20,16,16,24,5,24,32,24,12,52,112,133,8,8,24,8]⟩,⟨[fr0,fr111,fr112,fr220,fr295,fr206,fr127,fr128,fr296,fr297,fr275,fr298,fr277,fr94,fr278,fr299,fr300,fr301,fr302,fr303,fr281,fr264,fr304],[16,12,1,169,1,16,64,4,16,16,20,1,12,8,20,16,14,6,44,112,32,32,12]⟩,⟨[fr0,fr111,fr112,fr220,fr295,fr206,fr127,fr374,fr375,fr30,fr210,fr376,fr277,fr214,fr377,fr378,fr230,fr379,fr380,fr381,fr264,fr135,fr382],[112,4,21,317,21,80,20,20,20,12,36,21,4,36,20,2,140,78,28,36,36,4,4]⟩,⟨[fr0,fr34,fr48,fr20,fr37,fr49,fr436,fr437,fr39,fr438,fr439,fr51,fr440,fr53,fr441,fr54,fr191,fr262,fr442,fr443,fr264,fr124,fr444],[48,3,3,64,12,16,16,48,64,24,8,3,8,16,12,76,112,67,16,8,8,24,24]⟩,⟨[fr0,fr111,fr112,fr113,fr126,fr127,fr159,fr447,fr448,fr210,fr449,fr277,fr213,fr214,fr450,fr451,fr134,fr86,fr452,fr381,fr264,fr135,fr453],[80,32,15,24,15,96,24,24,24,16,15,56,88,16,28,68,168,207,20,16,16,32,32]⟩,⟨[fr479,fr480,fr22,fr127,fr159,fr599,fr600,fr318,fr601,fr602,fr414,fr603,fr485,fr604,fr605,fr606,fr134,fr109,fr9,fr607,fr264,fr578],[80,19,16,16,64,72,4,72,16,16,61,32,19,32,92,156,112,128,320,32,32,88]⟩,⟨[fr479,fr480,fr2,fr5,fr206,fr569,fr570,fr435,fr755,fr414,fr756,fr485,fr758,fr827,fr572,fr760,fr574,fr30,fr828,fr264,fr124,fr761],[4,1,60,52,64,16,16,80,28,3,4,1,4,10,16,14,68,112,4,4,28,28]⟩,⟨[fr479,fr480,fr206,fr569,fr570,fr592,fr435,fr755,fr414,fr756,fr485,fr758,fr827,fr572,fr760,fr574,fr191,fr109,fr828,fr264,fr124,fr761],[4,1,64,16,16,52,80,28,3,4,1,4,10,16,14,68,112,60,4,4,28,28]⟩]
private theorem frk14:FQ.allOk 23 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem tree67NrRoot {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (Q:0≤ k+2*i-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (a1:0≤ zd)
 (n:0≤ yy)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (r:0≤ -a+o+yy-R+g-zz)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (e0:0≤ 1-rB)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (c2:0≤ -d∨0≤ -1+d)
 (n2:0≤ -k-2*o-2*R∨0≤ -4+k+2*o+2*R)
 (e9:0≤ yy+g-rA∨0≤ -2-yy-g+rA)
 (g5:0≤ -4-k-2*o-4*i-2*T∨0≤ k+2*o+4*i+2*T)
 (n4:0≤ -k-2*a+4*d-2*rB∨0≤ -4+k+2*a-4*d+2*rB)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusintO2:0≤ -o∨0≤ o-1)
 (plusmn6795:0≤ 0-(g-yy-rA)∨0≤ (g-yy-rA)-(2))
 (plusparK2:0≤ -k∨0≤ k-2)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrcap:0≤ Pay-R+T+rem67)
 (plusrhi:0≤ 2-rem67)
 (plusrr4:0≤ Pay-(0)∨0≤ (-2)-R+T):
 0≤4*k-1*s+1*a-1*d+3*o-1*z+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay:=by
 by_contra! bad62
 rcases e9 with e9|e9
 ·rcases A with A|A
  ·rcases e1 with e1|e1
   ·exact FQ.f4 frk2 0 ⟨A,a9,d4,e1,e2,trivial⟩
   ·rcases c with c|c|c
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases c2 with c2|c2
       ·rcases n4 with n4|n4
        ·exact FQ.f17 frk7 0 ⟨M,a0,a4,bad62,c,c2,c9,j,n4,p,plusaug24,plusrr4,r,w,trivial⟩
        ·rcases plusparK2 with plusparK2|plusparK2
         ·exact FQ.f18 frk8 0 ⟨K,M,a4,b1,b9,bad62,c,e0,e1,j,n4,p,plusaug24,plusparK2,plusrr4,r,trivial⟩
         ·rcases d6 with d6|d6
          ·exact FQ.f19 frk9 0 ⟨A,L,M,N,a4,a9,bad62,c,c2,d2,d6,e9,j,plusaug24,plusparK2,plusrcap,plusrhi,trivial⟩
          ·exact FQ.f20 frk10 0 ⟨A,L,M,U,a4,a9,bad62,c,c2,d2,d6,e9,j,p,plusaug24,plusparK2,plusrcap,plusrhi,trivial⟩
       ·exact FQ.f18 frk8 1 ⟨M,Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
      ·rcases c2 with c2|c2
       ·rcases plusintO2 with plusintO2|plusintO2
        ·rcases n4 with n4|n4
         ·rcases c1 with c1|c1|c1
          ·exact FQ.f19 frk9 1 ⟨K,a0,a4,bad62,c,c1,c9,d2,e9,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
          ·exact FQ.f17 frk7 1 ⟨a4,bad62,c,c1,c9,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w,trivial⟩
          ·rcases d6 with d6|d6
           ·exact FQ.f19 frk9 2 ⟨L,a0,a4,bad62,c,c1,c2,c9,d4,d6,j,n4,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
           ·exact FQ.f20 frk10 1 ⟨L,U,a0,a4,bad62,c,c1,c2,c9,d6,j,n4,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
         ·rcases d6 with d6|d6
          ·exact FQ.f19 frk9 3 ⟨A,K,L,N,a4,a9,bad62,c,d6,e0,e1,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,trivial⟩
          ·exact FQ.f20 frk10 2 ⟨A,K,L,N,U,a4,a9,bad62,c,d6,e0,e1,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,trivial⟩
        ·exact FQ.f18 frk8 2 ⟨Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug23,plusaug24,plusintO2,plusrcap,plusrhi,trivial⟩
       ·exact FQ.f18 frk8 3 ⟨Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w,trivial⟩
     ·rcases plusaug24 with plusaug24|plusaug24
      ·exact FQ.f19 frk9 4 ⟨M,N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
      ·exact FQ.f19 frk9 5 ⟨N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases d6 with d6|d6
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·exact FQ.f20 frk10 3 ⟨A,L,M,a1,a4,a9,b1,b9,bad62,c,d2,d6,e1,e9,j,n2,p,plusaug24,plusrr4,w,trivial⟩
        ·rcases n4 with n4|n4
         ·rcases c1 with c1|c1|c1
          ·exact FQ.f21 frk12 0 ⟨A,L,a0,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug24,plusrr4,r,w,trivial⟩
          ·exact FQ.f21 frk12 1 ⟨A,L,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
          ·exact FQ.f21 frk12 2 ⟨L,a0,a1,a4,bad62,c,c1,c9,d2,d4,d6,e1,e9,j,n4,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
         ·exact FQ.f21 frk12 3 ⟨A,K,L,N,a1,a4,a9,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
       ·rcases plusaug24 with plusaug24|plusaug24
        ·exact FQ.f20 frk10 4 ⟨K,L,M,Q,a0,a1,a4,bad62,c,d2,d6,e9,j,n2,p,plusaug24,plusrr4,r,w,trivial⟩
        ·exact FQ.f20 frk10 5 ⟨K,Q,a0,a1,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w,trivial⟩
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·exact FQ.f20 frk10 6 ⟨A,L,M,U,a1,a4,a9,bad62,c,d2,d6,e1,e9,j,n2,p,plusaug24,plusrr4,w,trivial⟩
        ·rcases n4 with n4|n4
         ·rcases c1 with c1|c1|c1
          ·exact FQ.f23 frk14 0 ⟨A,L,U,a0,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
          ·exact FQ.f23 frk14 1 ⟨A,L,U,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
          ·exact FQ.f22 frk13 0 ⟨A,L,U,a0,a1,a4,a9,bad62,c,c1,c9,d2,d6,e9,j,n2,n4,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
         ·exact FQ.f23 frk14 2 ⟨A,K,L,N,U,a1,a4,a9,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,trivial⟩
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases n4 with n4|n4
         ·exact FQ.f20 frk10 7 ⟨M,a0,a1,a4,bad62,c,c9,d2,e9,j,n2,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
         ·exact FQ.f23 frk14 3 ⟨A,K,L,M,U,a1,a4,a9,bad62,c,d2,d6,e0,e1,e9,j,n2,n4,p,plusaug24,plusrcap,plusrhi,r,trivial⟩
        ·exact FQ.f20 frk10 8 ⟨K,Q,a0,a1,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w,trivial⟩
     ·rcases plusaug24 with plusaug24|plusaug24
      ·exact FQ.f20 frk10 9 ⟨M,N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
      ·exact FQ.f20 frk10 10 ⟨N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases plusrr4 with plusrr4|plusrr4
      ·rcases d6 with d6|d6
       ·rcases g5 with g5|g5
        ·exact FQ.f10 frk5 0 ⟨A,L,a9,b1,b9,d6,e1,g5,p,w,trivial⟩
        ·rcases c2 with c2|c2
         ·rcases n4 with n4|n4
          ·exact FQ.f20 frk10 11 ⟨L,M,Q,a0,a4,b0,bad62,c,c2,c9,d6,g5,j,n4,p,plusaug24,plusrr4,r,trivial⟩
          ·rcases plusparK2 with plusparK2|plusparK2
           ·exact FQ.f18 frk8 4 ⟨K,M,a4,b0,bad62,c,e0,e1,g5,j,n4,p,plusaug24,plusparK2,plusrr4,r,trivial⟩
           ·exact FQ.f20 frk10 12 ⟨A,L,M,N,Q,a4,a9,b0,bad62,c,c2,d2,d6,e9,plusaug24,plusparK2,plusrcap,plusrhi,trivial⟩
         ·exact FQ.f18 frk8 5 ⟨M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
       ·rcases c2 with c2|c2
        ·rcases n2 with n2|n2
         ·exact FQ.f20 frk10 13 ⟨A,L,M,U,a4,a9,b0,bad62,c,d2,d4,d6,e9,j,n2,p,plusaug24,plusrr4,w,trivial⟩
         ·rcases n4 with n4|n4
          ·rcases pluspolar62 with pluspolar62|pluspolar62
           ·exact FQ.f22 frk13 1 ⟨A,L,M,U,a0,a4,b0,bad62,c,c2,c9,d6,j,n2,n4,p,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4,r,trivial⟩
           ·exact FQ.f21 frk12 4 ⟨A,L,M,U,a0,a4,b0,bad62,c,c2,d2,d6,e2,e9,j,n2,plusaug24,pluspolar62.1,plusrcap,plusrhi,trivial⟩
          ·rcases plusparK2 with plusparK2|plusparK2
           ·exact FQ.f19 frk9 6 ⟨K,M,a4,b0,b1,b9,bad62,c,e0,e1,j,n4,p,plusaug24,plusparK2,plusrr4,r,trivial⟩
           ·rcases pluspolar62 with pluspolar62|pluspolar62
            ·exact FQ.f23 frk14 4 ⟨A,K,L,M,U,a4,b0,bad62,c,c2,d2,d6,e0,e9,j,n4,plusaug24,plusparK2,pluspolar62,plusrcap,plusrhi,plusrr4,r,trivial⟩
            ·exact FQ.f21 frk12 5 ⟨A,L,M,U,a0,a4,b0,bad62,c,c2,d2,d6,e2,e9,j,n2,plusaug24,pluspolar62.1,plusrcap,plusrhi,trivial⟩
        ·exact FQ.f18 frk8 6 ⟨M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
      ·exact FQ.f20 frk10 14 ⟨M,N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
     ·rcases plusrr4 with plusrr4|plusrr4
      ·rcases d6 with d6|d6
       ·rcases c1 with c1|c1|c1
        ·exact FQ.f19 frk9 7 ⟨A,K,L,Q,a0,a4,a9,b0,bad62,c,c1,d6,j,p,plusaug24,plusrr4,r,w,trivial⟩
        ·rcases n4 with n4|n4
         ·rcases c2 with c2|c2
          ·exact FQ.f20 frk10 15 ⟨A,L,a4,a9,b0,bad62,c,c1,c2,c9,d6,j,n4,p,plusaug23,plusaug24,plusrr4,r,trivial⟩
          ·exact FQ.f18 frk8 7 ⟨a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w,trivial⟩
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·exact FQ.f22 frk13 2 ⟨A,K,L,N,a4,b0,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4,r,trivial⟩
          ·exact FQ.f20 frk10 16 ⟨A,L,N,a4,a9,b0,bad62,c,d2,d4,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,pluspolar62.1,plusrr4,trivial⟩
        ·exact FQ.f19 frk9 8 ⟨K,L,a0,a4,b0,bad62,c,c1,d4,d6,e1,j,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
       ·rcases c1 with c1|c1|c1
        ·exact FQ.f22 frk13 3 ⟨A,K,L,U,a0,a4,a9,b0,bad62,c,c1,d2,d6,e9,j,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
        ·rcases n4 with n4|n4
         ·rcases c2 with c2|c2
          ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
           ·exact FQ.f2 frk0 0 ⟨U,plusaug24,plusaug42,trivial⟩
           ·exact FQ.f23 frk14 5 ⟨A,L,U,a4,a9,bad62,c,c1,c2,c9,d2,d6,e9,j,n4,p,plusaug23,plusaug24,plusaug42,plusrcap,plusrhi,plusrr4,r,trivial⟩
           ·exact FQ.f21 frk12 6 ⟨A,L,U,a4,a9,b0,bad62,c,c1,c2,c9,d6,j,n4,p,plusaug23,plusaug24,plusaug42,plusrr4,r,trivial⟩
          ·exact FQ.f18 frk8 8 ⟨a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w,trivial⟩
         ·rcases pluspolar62 with pluspolar62|pluspolar62
          ·exact FQ.f23 frk14 6 ⟨A,K,L,N,U,a4,b0,bad62,c,d2,d6,e0,e1,e9,n4,p,plusaug23,plusaug24,pluspolar62,plusrcap,plusrhi,plusrr4,r,trivial⟩
          ·exact FQ.f22 frk13 4 ⟨A,L,U,a4,a9,b0,bad62,c,c1,d2,d6,e0,e9,j,n4,p,plusaug23,plusaug24,pluspolar62.1,plusrcap,plusrhi,plusrr4,trivial⟩
        ·exact FQ.f22 frk13 5 ⟨A,K,L,U,a0,a4,a9,b0,bad62,c,c1,d2,d6,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
      ·exact FQ.f20 frk10 17 ⟨N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e1,e9,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
  ·rcases g5 with g5|g5
   ·rcases d6 with d6|d6
    ·exact FQ.f8 frk4 0 ⟨L,Q,b1,b9,d6,g5,plusaug8,trivial⟩
    ·rcases plusaug24 with plusaug24|plusaug24
     ·rcases n2 with n2|n2
      ·rcases e1 with e1|e1
       ·rcases c with c|c|c
        ·exact FQ.f18 frk8 9 ⟨a0,a4,b1,b9,bad62,c,d2,e1,e2,e9,g5,j,p,plusaug24,plusrcap,plusrhi,trivial⟩
        ·exact FQ.f20 frk10 18 ⟨Q,a0,a1,a4,b1,b8,b9,bad62,c,d2,e1,e2,e9,g5,j,p,plusaug24,plusrcap,plusrhi,trivial⟩
        ·exact FQ.f22 frk13 6 ⟨A,L,a0,a4,b1,b9,bad62,c,d0,d2,d6,e1,e2,e9,g5,j,p,plusaug24,plusrcap,plusrhi,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f19 frk9 9 ⟨Q,a4,b1,b8,b9,bad62,c,d2,e1,e9,g5,j,n2,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
        ·exact FQ.f20 frk10 19 ⟨N,Q,a1,a4,b1,b8,b9,bad62,c,d2,e1,e9,g5,n2,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
        ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
         ·exact FQ.f10 frk5 1 ⟨Q,U,b1,b8,b9,e1,g5,n2,p,plusaug41,w,trivial⟩
         ·exact FQ.f22 frk13 7 ⟨A,L,N,a4,b1,b8,b9,bad62,c,d0,d2,d6,e9,g5,n2,p,plusaug24,plusaug41,plusrcap,plusrhi,w,trivial⟩
         ·exact FQ.f21 frk12 7 ⟨A,N,Q,a4,b1,b8,b9,bad62,c,d0,d2,e1,e9,g5,n2,p,plusaug24,plusaug41,plusrcap,plusrhi,trivial⟩
      ·rcases pluspolar62 with pluspolar62|pluspolar62
       ·rcases c with c|c|c
        ·exact FQ.f20 frk10 20 ⟨L,M,U,a0,a4,b1,b9,bad62,c,d6,g5,j,n,p,plusaug24,pluspolar62,plusrcap,plusrhi,q,w,trivial⟩
        ·exact FQ.f21 frk12 8 ⟨L,M,U,a0,a1,a4,b1,b9,bad62,c,d6,g5,j,n,n2,p,plusaug24,pluspolar62,plusrcap,plusrhi,q,w,trivial⟩
        ·rcases plusmn6795 with plusmn6795|plusmn6795
         ·exact FQ.f22 frk13 8 ⟨A,L,M,U,a0,a4,b1,b9,bad62,c,d6,d7,g5,j,p,plusaug24,plusmn6795,pluspolar62,plusrcap,plusrhi,q,w,trivial⟩
         ·exact FQ.f22 frk13 9 ⟨A,L,M,a0,a4,b1,b9,bad62,c,d0,d2,d6,g5,j,n,p,plusaug24,plusmn6795,plusrcap,plusrhi,w,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f20 frk10 21 ⟨L,M,U,a0,a4,b1,b9,bad62,c,d6,g5,j,n,n2,p,plusaug24,pluspolar62.1,plusrcap,plusrhi,q,w,trivial⟩
        ·exact FQ.f21 frk12 9 ⟨L,M,U,a0,a1,a4,bad62,c,d2,d6,e9,g5,j,n,n2,p,plusaug24,pluspolar62.1,plusrcap,plusrhi,q,w,trivial⟩
        ·rcases plusintO2 with plusintO2|plusintO2
         ·rcases plusmn6795 with plusmn6795|plusmn6795
          ·exact FQ.f21 frk12 10 ⟨A,L,M,U,a0,a4,bad62,c,d6,d7,g5,j,n2,p,plusaug24,plusintO2,plusmn6795,pluspolar62.1,plusrcap,plusrhi,q,w,trivial⟩
          ·exact FQ.f22 frk13 10 ⟨A,L,M,a0,a4,b1,b9,bad62,c,d0,d2,d6,g5,j,n,p,plusaug24,plusmn6795,plusrcap,plusrhi,w,trivial⟩
         ·exact FQ.f21 frk12 11 ⟨A,L,M,N,a4,bad62,c,d0,d2,d6,e9,g5,j,p,plusaug24,plusintO2,plusrcap,plusrhi,w,trivial⟩
     ·rcases c1 with c1|c1|c1
      ·rcases c with c|c|c
       ·exact FQ.f17 frk7 2 ⟨a4,bad62,c,c1,d2,e9,g5,j,p,plusaug24,plusaug8,plusrcap,plusrhi,w,trivial⟩
       ·exact FQ.f20 frk10 22 ⟨Q,a0,a1,a4,b1,b8,b9,bad62,c,c1,d2,e9,g5,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
       ·exact FQ.f22 frk13 11 ⟨A,L,a4,b1,b9,bad62,c,c1,d0,d2,d6,e9,g5,j,p,plusaug24,plusaug8,plusrcap,plusrhi,w,trivial⟩
      ·rcases e1 with e1|e1
       ·exact FQ.f5 frk3 0 ⟨b1,b9,c1,e1,e2,plusaug20,trivial⟩
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·exact FQ.f2 frk0 1 ⟨U,plusaug24,plusaug41,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f22 frk13 12 ⟨A,L,N,a4,b1,b9,bad62,c,d0,d2,d6,e9,g5,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,w,trivial⟩
         ·exact FQ.f23 frk14 7 ⟨A,L,N,a1,a4,b1,b8,b9,bad62,c,d0,d2,d6,e9,g5,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,w,trivial⟩
         ·exact FQ.f22 frk13 13 ⟨A,L,N,a4,b1,b9,bad62,c,d0,d2,d6,e9,g5,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,w,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f17 frk7 3 ⟨a4,bad62,c,d2,e1,e9,g5,j,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,trivial⟩
         ·exact FQ.f19 frk9 10 ⟨N,Q,a1,a4,b8,bad62,c,d2,e1,e9,g5,j,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,trivial⟩
         ·exact FQ.f21 frk12 12 ⟨A,L,N,a4,bad62,c,d0,d2,d6,e1,e9,g5,j,p,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f20 frk10 23 ⟨L,U,a0,a4,a9,b1,b9,bad62,c,c1,d6,g5,j,n,plusaug23,plusaug24,plusrcap,plusrhi,q,w,trivial⟩
       ·exact FQ.f21 frk12 13 ⟨L,U,a1,a4,a9,b1,b8,b9,bad62,c,c1,d6,g5,j,n,plusaug23,plusaug24,plusaug8,plusrcap,plusrhi,q,w,trivial⟩
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·exact FQ.f2 frk0 2 ⟨U,plusaug24,plusaug41,trivial⟩
        ·exact FQ.f21 frk12 14 ⟨A,L,N,a4,a9,b1,b9,bad62,c,c1,d0,d6,g5,n,plusaug23,plusaug24,plusaug41,plusrcap,plusrhi,q,w,trivial⟩
        ·exact FQ.f21 frk12 15 ⟨A,L,U,a4,a9,b1,b9,bad62,c,c1,d6,g5,j,n,plusaug23,plusaug24,plusaug41,plusaug8,plusrcap,plusrhi,q,trivial⟩
   ·rcases c with c|c|c
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases e1 with e1|e1
      ·exact FQ.f18 frk8 10 ⟨K,Q,a0,a4,b1,b9,bad62,c,d4,e1,e2,g5,j,plusaug23,plusrr4,r,trivial⟩
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·exact FQ.f17 frk7 4 ⟨M,Q,a4,bad62,c,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,w,trivial⟩
        ·rcases plusintO2 with plusintO2|plusintO2
         ·rcases n4 with n4|n4
          ·rcases c1 with c1|c1|c1
           ·exact FQ.f17 frk7 5 ⟨K,a0,a4,bad62,c,c1,d2,e9,g5,j,n2,p,plusaug24,plusrr4,r,w,trivial⟩
           ·exact FQ.f17 frk7 6 ⟨a4,bad62,c,c1,c9,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w,trivial⟩
           ·exact FQ.f17 frk7 7 ⟨a4,bad62,c,c1,d2,d4,e9,g5,j,n2,plusaug23,plusaug24,plusintO2,plusrr4,w,trivial⟩
          ·exact FQ.f17 frk7 8 ⟨K,N,a4,bad62,c,e0,e1,g5,n4,plusaug23,plusaug24,plusintO2,plusrr4,r,trivial⟩
         ·exact FQ.f16 frk6 0 ⟨a4,bad62,c,d2,e9,j,n2,p,plusaug23,plusaug24,plusintO2,plusrr4,w,trivial⟩
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases c2 with c2|c2
         ·rcases plusparK2 with plusparK2|plusparK2
          ·rcases n4 with n4|n4
           ·exact FQ.f17 frk7 9 ⟨M,a0,a4,bad62,c,c2,c9,j,n4,p,plusaug24,plusrr4,r,w,trivial⟩
           ·exact FQ.f17 frk7 10 ⟨K,M,a4,bad62,c,e0,e1,g5,j,n4,p,plusaug24,plusparK2,plusrr4,r,trivial⟩
          ·exact FQ.f17 frk7 11 ⟨M,a4,bad62,c,c2,d2,e9,g5,j,plusaug24,plusparK2,plusrcap,plusrhi,trivial⟩
         ·exact FQ.f18 frk8 11 ⟨M,Q,a4,bad62,c,c2,d2,d4,e9,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
        ·exact FQ.f19 frk9 11 ⟨K,Q,a0,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w,trivial⟩
     ·rcases plusaug24 with plusaug24|plusaug24
      ·exact FQ.f19 frk9 12 ⟨M,N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
      ·exact FQ.f19 frk9 13 ⟨N,Q,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
    ·rcases plusrr4 with plusrr4|plusrr4
     ·rcases e1 with e1|e1
      ·exact FQ.f20 frk10 24 ⟨K,Q,a0,a1,a4,b1,b9,bad62,c,d2,d4,e1,e2,e9,g5,j,plusaug23,plusrr4,r,trivial⟩
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·exact FQ.f18 frk8 12 ⟨M,Q,a1,a4,bad62,c,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,w,trivial⟩
        ·rcases plusintO2 with plusintO2|plusintO2
         ·rcases n4 with n4|n4
          ·rcases c1 with c1|c1|c1
           ·exact FQ.f18 frk8 13 ⟨K,a0,a1,a4,bad62,c,c1,d2,e9,g5,j,n2,p,plusaug24,plusrr4,r,w,trivial⟩
           ·exact FQ.f19 frk9 14 ⟨a1,a4,bad62,c,c1,c9,d2,e9,g5,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w,trivial⟩
           ·exact FQ.f18 frk8 14 ⟨a1,a4,bad62,c,c1,d2,d4,e9,g5,j,n2,plusaug23,plusaug24,plusintO2,plusrr4,w,trivial⟩
          ·exact FQ.f19 frk9 15 ⟨K,N,a1,a4,bad62,c,d2,e0,e1,e9,g5,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,trivial⟩
         ·exact FQ.f17 frk7 12 ⟨a1,a4,bad62,c,d2,e9,g5,j,n2,p,plusaug23,plusaug24,plusintO2,plusrr4,w,trivial⟩
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases n4 with n4|n4
         ·exact FQ.f20 frk10 25 ⟨M,a0,a1,a4,bad62,c,c9,d2,e9,g5,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
         ·exact FQ.f20 frk10 26 ⟨K,M,a1,a4,bad62,c,d2,e0,e1,e9,g5,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,trivial⟩
        ·exact FQ.f20 frk10 27 ⟨K,Q,a0,a1,a4,bad62,c,d2,d4,e9,j,n2,p,plusaug23,plusaug24,plusrcap,plusrhi,r,w,trivial⟩
     ·rcases plusaug24 with plusaug24|plusaug24
      ·exact FQ.f20 frk10 28 ⟨M,N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
      ·exact FQ.f20 frk10 29 ⟨N,Q,a1,a4,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
    ·rcases d6 with d6|d6
     ·rcases n4 with n4|n4
      ·rcases n2 with n2|n2
       ·rcases plusaug24 with plusaug24|plusaug24
        ·rcases plusrr4 with plusrr4|plusrr4
         ·exact FQ.f18 frk8 15 ⟨M,Q,a4,b0,bad62,c,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,w,trivial⟩
         ·exact FQ.f21 frk12 16 ⟨M,Q,a4,b0,b8,bad62,c,c9,d2,d4,e9,j,n2,n4,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
        ·rcases plusrr4 with plusrr4|plusrr4
         ·rcases c1 with c1|c1|c1
          ·exact FQ.f20 frk10 30 ⟨A,K,a0,a4,bad62,c,c1,d0,d2,d4,e9,g5,j,n2,p,plusaug24,plusrr4,r,w,trivial⟩
          ·rcases plusintO2 with plusintO2|plusintO2
           ·exact FQ.f18 frk8 16 ⟨a4,b0,bad62,c,c1,c9,g5,j,n4,p,plusaug23,plusaug24,plusintO2,plusrr4,r,w,trivial⟩
           ·exact FQ.f19 frk9 16 ⟨L,N,Q,a4,b0,bad62,c,d2,d6,e9,j,n2,p,plusaug23,plusaug24,plusintO2,plusrr4,w,trivial⟩
          ·exact FQ.f22 frk13 14 ⟨A,L,a0,a4,bad62,c,c1,c9,d0,d2,d4,d6,e9,j,n2,n4,plusaug23,plusaug24,plusrr4,r,w,trivial⟩
         ·exact FQ.f21 frk12 17 ⟨N,Q,a4,b0,b8,bad62,c,c9,d2,d4,e9,j,n4,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases c2 with c2|c2
         ·rcases plusaug24 with plusaug24|plusaug24
          ·exact FQ.f20 frk10 31 ⟨L,M,Q,a0,a4,b0,bad62,c,c2,c9,d6,g5,j,n4,p,plusaug24,plusrr4,r,trivial⟩
          ·rcases c1 with c1|c1|c1
           ·exact FQ.f22 frk13 15 ⟨A,K,L,Q,a0,a4,bad62,c,c1,c2,d0,d2,d6,e9,j,n2,p,plusaug24,plusrcap,plusrhi,r,trivial⟩
           ·exact FQ.f19 frk9 17 ⟨a4,b0,bad62,c,c1,c2,c9,e2,j,n2,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,r,trivial⟩
           ·exact FQ.f22 frk13 16 ⟨L,a0,a4,b0,bad62,c,c1,c2,c9,d2,d4,d6,e9,j,n2,n4,plusaug23,plusaug24,plusrcap,plusrhi,r,trivial⟩
         ·rcases plusaug24 with plusaug24|plusaug24
          ·exact FQ.f18 frk8 17 ⟨M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
          ·exact FQ.f18 frk8 18 ⟨a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w,trivial⟩
        ·exact FQ.f19 frk9 18 ⟨M,N,Q,a4,b0,b8,bad62,c,d2,d4,e9,j,n2,plusaug23,plusrcap,plusrhi,plusrr4,w,trivial⟩
      ·rcases plusaug24 with plusaug24|plusaug24
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases e1 with e1|e1
         ·exact FQ.f20 frk10 32 ⟨A,K,Q,a0,a4,b1,b9,bad62,c,d0,d4,e1,e2,g5,j,plusaug24,plusrr4,r,trivial⟩
         ·rcases plusparK2 with plusparK2|plusparK2
          ·exact FQ.f18 frk8 19 ⟨K,M,a4,b0,bad62,c,e0,e1,g5,j,n4,p,plusaug24,plusparK2,plusrr4,r,trivial⟩
          ·exact FQ.f21 frk12 18 ⟨K,L,M,Q,a4,b0,bad62,c,d2,d6,e9,g5,j,plusaug24,plusparK2,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
        ·exact FQ.f20 frk10 33 ⟨M,N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases e1 with e1|e1
         ·exact FQ.f20 frk10 34 ⟨A,K,Q,a4,bad62,c,d0,d4,e0,e1,e2,g5,j,n4,plusaug23,plusaug24,plusrr4,r,trivial⟩
         ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
          ·exact FQ.f2 frk0 3 ⟨U,plusaug24,plusaug42,trivial⟩
          ·exact FQ.f20 frk10 35 ⟨K,L,N,Q,a4,bad62,c,d6,e0,e1,g5,n4,p,plusaug23,plusaug24,plusaug42,plusrr4,r,trivial⟩
          ·exact FQ.f22 frk13 17 ⟨K,L,N,Q,a4,b0,bad62,c,d2,d6,e0,e9,g5,n4,plusaug23,plusaug24,plusaug42,plusrcap,plusrhi,plusrr4,r,trivial⟩
        ·exact FQ.f21 frk12 19 ⟨N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e0,e9,n4,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,trivial⟩
     ·rcases plusaug24 with plusaug24|plusaug24
      ·rcases plusrr4 with plusrr4|plusrr4
       ·rcases c2 with c2|c2
        ·rcases n4 with n4|n4
         ·exact FQ.f23 frk14 8 ⟨A,L,M,a0,a4,bad62,c,c2,c9,d0,d2,d6,e9,g5,j,n4,p,plusaug24,plusrcap,plusrhi,plusrr4,r,trivial⟩
         ·rcases e1 with e1|e1
          ·exact FQ.f20 frk11 0 ⟨A,K,Q,a0,a4,b1,b9,bad62,c,d0,d4,e1,e2,g5,j,plusaug24,plusrr4,r,trivial⟩
          ·rcases plusintO2 with plusintO2|plusintO2
           ·exact FQ.f18 frk8 20 ⟨K,M,a4,b0,bad62,c,e0,e1,g5,j,n4,plusaug24,plusintO2,plusrr4,r,trivial⟩
           ·rcases plusparK2 with plusparK2|plusparK2
            ·exact FQ.f18 frk8 21 ⟨K,M,a4,b0,bad62,c,e0,e1,j,n4,p,plusaug24,plusintO2,plusparK2,plusrr4,r,trivial⟩
            ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
             ·exact FQ.f21 frk12 20 ⟨A,L,M,N,a4,bad62,c,c2,d2,d6,e9,g5,j,p,plusaug24,plusaug42,plusparK2,plusrcap,plusrhi,trivial⟩
             ·exact FQ.f18 frk8 22 ⟨M,a4,bad62,c,c2,d2,e9,g5,j,p,plusaug24,plusaug42,plusparK2,plusrcap,plusrhi,trivial⟩
             ·exact FQ.f2 frk0 4 ⟨c2,plusaug42,plusintO2,trivial⟩
        ·exact FQ.f18 frk8 23 ⟨M,a4,b0,bad62,c,c2,d2,e9,j,p,plusaug24,plusrcap,plusrhi,w,trivial⟩
       ·exact FQ.f20 frk11 1 ⟨M,N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
      ·rcases c2 with c2|c2
       ·rcases plusrr4 with plusrr4|plusrr4
        ·rcases e1 with e1|e1
         ·exact FQ.f19 frk9 19 ⟨A,K,Q,a0,a4,bad62,c,d0,d4,e1,e2,g5,j,plusaug23,plusaug24,plusrr4,r,trivial⟩
         ·rcases c1 with c1|c1|c1
          ·exact FQ.f22 frk13 18 ⟨A,K,L,a0,a4,bad62,c,c1,d0,d2,d6,e9,g5,j,p,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
          ·rcases n4 with n4|n4
           ·exact FQ.f23 frk14 9 ⟨A,L,a4,bad62,c,c1,c2,c9,d0,d2,d6,e9,g5,j,n4,p,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,trivial⟩
           ·rcases plusintO2 with plusintO2|plusintO2
            ·exact FQ.f18 frk8 24 ⟨K,a4,b0,bad62,c,e0,e1,g5,j,n4,plusaug23,plusaug24,plusintO2,plusrr4,r,trivial⟩
            ·exact FQ.f22 frk13 19 ⟨A,L,N,a4,bad62,c,d0,d2,d6,e0,e9,g5,n4,p,plusaug23,plusaug24,plusintO2,plusrcap,plusrhi,trivial⟩
          ·exact FQ.f22 frk13 20 ⟨A,K,L,U,a4,bad62,c,c1,d2,d6,e1,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,r,w,trivial⟩
        ·exact FQ.f20 frk11 2 ⟨N,Q,a4,b0,b1,b8,b9,bad62,c,d2,d4,e9,j,plusaug23,plusaug24,plusrcap,plusrhi,plusrr4,w,trivial⟩
       ·exact FQ.f18 frk8 25 ⟨a4,b0,bad62,c,c2,d2,e9,j,p,plusaug23,plusaug24,plusrcap,plusrhi,w,trivial⟩
 ·exact FQ.f3 frk1 0 ⟨b3,d7,e9,n,trivial⟩

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r67NrRoot (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (rootLoc:R-T-(R-T)%4≤Pay)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤4*k-1*s+1*a-1*d+3*o-1*(a%2)+19*i-7*b+4*yy-2*R+4*H+5*T+2*v+2*Pay:=by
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine tree67NrRoot (Pay:=Pay) (rem67:=((R-T)%4)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r0 r3 r33 r5;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ez;omega
 ·clear * - ext₀;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ext₀;omega
 ·clear * - ;omega
 ·clear * - nc;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ;omega
 ·clear * - eu ex nb;omega
 ·clear * - ex;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - ;omega
 ·clear * - na nb;omega
 ·clear * - r32;omega
 ·clear * - r20 r8;omega
 ·clear * - rootLoc;omega
 ·clear * - rootLoc na;omega
 ·clear * - rootLoc na;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
