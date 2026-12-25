import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def fr1:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 0)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.v 3)) (.mul 11 (.v 4))) (.mul 4 (.v 5))) (.v 6)) (.mul 28 (.v 7))) (.mul 6 (.v 8))) (.mul 3 (.v 9)))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 6))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 11))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.v 10))
private noncomputable def fr9:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 15))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 14)) (.mul 2 (.v 17)))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 16))) (.v 10))
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 15))
private noncomputable def fr13:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 16)) (.v 12))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 14)) (.v 20)) (.v 21))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 22))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.neg (.v 14))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fr20:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.k 2))
private noncomputable def fr21:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 16) (.v 23)))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 16)) (.v 14)) (.v 20))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 17))) (.v 9))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 22))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 9))
private noncomputable def fr26:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr27:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 2))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 3))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.add (.v 4) (.v 5))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr31:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 10))) (.v 3))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 9)) (.mul 4 (.v 12))) (.mul 2 (.v 10))) (.mul 2 (.v 13)))
private noncomputable def fr35:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.v 4)) (.v 9)) (.v 12)) (.v 10)) (.mul 2 (.v 14)))
private noncomputable def fr36:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.mul 4 (.v 8))) (.mul 2 (.v 15)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 11)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.v 3))
private noncomputable def fr38:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 7))) (.mul 28 (.v 16))) (.mul 6 (.v 11))) (.mul 12 (.v 4))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 5))) (.mul 2 (.v 12))) (.mul 21 (.v 8))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 12)) (.v 6))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 10)) (.v 20)) (.v 21))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 11)) (.v 9)) (.v 22)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 13))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 22))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.sub (.v 16) (.k 1))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.neg (.v 17))
private noncomputable def fr47:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 11))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 9)) (.v 18)) (.v 12)) (.v 10)) (.v 20))
private noncomputable def fr49:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def fr56:FQ.R:=.le (.k 0) (.add (.v 4) (.v 9))
private noncomputable def fr57:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 11)))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.v 11))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 14)) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.v 11))
private noncomputable def fr62:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 12))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 10))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 13)) (.v 18)) (.v 19))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.neg (.v 13))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 0)) (.v 3)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 20)) (.mul 4 (.v 15))) (.v 19))
private noncomputable def fr68:FQ.R:=.le (.k 0) (.neg (.v 11))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr72:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 20)))
private noncomputable def fr73:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 14)) (.v 13)) (.v 18))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr76:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr78:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.k 3))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 0))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def fr81:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr82:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.v 5)) (.mul 11 (.v 6))) (.mul 4 (.v 7))) (.v 8)) (.mul 28 (.v 9))) (.mul 6 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr83:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 7)) (.mul 2 (.v 12))) (.v 13)) (.mul 2 (.v 14))) (.v 1))
private noncomputable def fr84:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 15))
private noncomputable def fr85:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr86:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 17)))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 19))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 12))) (.mul 2 (.v 14))) (.mul 2 (.v 0)))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr91:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 20))) (.mul 2 (.v 21)))
private noncomputable def fr92:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 19))
private noncomputable def fr93:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 22))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 20))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr94:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 16))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 22) (.v 23)) (.v 14)) (.v 24)) (.v 25))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 17))) (.v 26))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 13)) (.mul 4 (.v 18))) (.v 25))
private noncomputable def fr98:FQ.R:=.le (.k 0) (.sub (.v 21) (.v 0))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 13))
private noncomputable def fr100:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 3))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 7)) (.v 22)) (.v 12)) (.v 14)) (.v 24))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 18))) (.v 11))
private noncomputable def fr104:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 15)) (.v 26))
private noncomputable def fr105:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 11))
private noncomputable def fr106:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 10)))
private noncomputable def fr107:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr108:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 12))
private noncomputable def fr110:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 14)) (.v 19)) (.v 20))
private noncomputable def fr111:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 21))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 16))) (.v 20))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 22))
private noncomputable def fr114:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def fr115:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 15)) (.v 14)) (.v 19))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 16))) (.v 9))
private noncomputable def fr118:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 21))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 14))
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 14))
private noncomputable def fr121:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 18)) (.v 19)) (.v 20))
private noncomputable def fr123:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 23))) (.v 20))
private noncomputable def fr124:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 7))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 2))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 16)) (.v 18)) (.v 19))
private noncomputable def fr127:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 23))) (.v 9))
private noncomputable def fr128:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 21))
private noncomputable def fr129:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 10))
private noncomputable def fr130:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr131:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 17)))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 16))) (.mul 4 (.v 12))) (.mul 2 (.v 18)))
private noncomputable def fr134:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 16)) (.v 11))
private noncomputable def fr136:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 13)) (.v 21)) (.v 22))
private noncomputable def fr137:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 14))) (.v 23))
private noncomputable def fr138:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 24)) (.mul 4 (.v 25))) (.v 22))
private noncomputable def fr139:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 17))
private noncomputable def fr140:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 24))
private noncomputable def fr141:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 16)) (.v 13)) (.v 21))
private noncomputable def fr142:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 25))) (.v 9))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 10)) (.v 23))
private noncomputable def fr144:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 5))
private noncomputable def fr145:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 13))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 15))) (.v 12))
private noncomputable def fr149:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 16))
private noncomputable def fr150:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 17)) (.v 15)) (.mul 2 (.v 18)))
private noncomputable def fr151:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.v 12))
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 16))
private noncomputable def fr153:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 18))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 15)) (.v 21)) (.v 22))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 11))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 18))) (.v 22))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 17) (.v 10)))
private noncomputable def fr159:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 17)) (.v 15)) (.v 21))
private noncomputable def fr160:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 18))) (.v 9))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 13)) (.v 11))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.add (.v 3) (.v 4))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr164:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 8))) (.v 2))
private noncomputable def fr165:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 3)) (.v 7)) (.v 10)) (.v 8)) (.mul 2 (.v 11)))
private noncomputable def fr166:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 5))) (.mul 28 (.v 12))) (.mul 6 (.v 9))) (.mul 12 (.v 3))) (.mul 6 (.v 13))) (.mul 87 (.v 1))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 4))) (.mul 2 (.v 10))) (.mul 21 (.v 6))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr167:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 11))
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 16)) (.v 8)) (.v 18)) (.v 19))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 13))
private noncomputable def fr170:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 0)) (.v 9)) (.v 13)) (.mul 2 (.v 1)))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 9)) (.v 7)) (.v 17)) (.mul 4 (.v 11))) (.v 19))
private noncomputable def fr172:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 17))
private noncomputable def fr173:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 1))
private noncomputable def fr174:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 10) (.v 17)))
private noncomputable def fr175:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 9)) (.v 7)) (.v 15)) (.v 10)) (.v 8)) (.v 18))
private noncomputable def fr176:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 11))) (.v 4))
private noncomputable def fr177:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 14))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 12))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr178:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 18))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 13)) (.v 19)) (.v 20))
private noncomputable def fr180:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 11))) (.v 21))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 17)) (.mul 4 (.v 18))) (.v 20))
private noncomputable def fr182:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 17))
private noncomputable def fr183:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 17)))
private noncomputable def fr184:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 14)) (.v 15)) (.v 13)) (.v 19))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 10)) (.v 21))
private noncomputable def fr186:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 4 (.v 1))) (.v 2))
private noncomputable def fr187:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 0)) (.v 5)) (.v 1)) (.mul 2 (.v 6)))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 5))) (.v 2))
private noncomputable def fr189:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 9)) (.v 6))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 1))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 5) (.v 9)))
private noncomputable def fr193:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 4)) (.v 0))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr195:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 14))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 11))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr196:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 12)) (.v 19)) (.v 20))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 13))) (.v 21))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.neg (.v 12))
private noncomputable def fr199:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 14)) (.v 15)) (.v 12)) (.v 19))
private noncomputable def fr200:FQ.R:=.le (.k 0) (.add (.v 0) (.v 1))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 4))
private noncomputable def fr202:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr203:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 5) (.v 3)))
private noncomputable def fr204:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 0)) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr206:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 18))) (.mul 21 (.v 13))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr207:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 12))
private noncomputable def fr208:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 19)) (.v 14)) (.v 20)) (.v 21))
private noncomputable def fr209:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr210:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 15))) (.v 21))
private noncomputable def fr211:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 23))
private noncomputable def fr212:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 18)) (.v 14)) (.v 20))
private noncomputable def fr213:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 15))) (.v 9))
private noncomputable def fr214:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 18))) (.v 11)) (.v 22))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 17))) (.mul 5 (.v 9))) (.mul 8 (.v 18))) (.v 23)) (.mul 24 (.v 19)))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 13))) (.v 10))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr218:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 12))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 14))
private noncomputable def fr220:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 13)) (.v 19)) (.v 20))
private noncomputable def fr221:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 18)) (.mul 4 (.v 14))) (.v 20))
private noncomputable def fr222:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 18))
private noncomputable def fr223:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 18)))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 15)) (.v 13)) (.v 19))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 14))) (.v 9))
private noncomputable def fr226:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 16))) (.mul 5 (.v 9))) (.mul 8 (.v 15))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr227:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 15))
private noncomputable def fr228:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 16))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr230:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 6)) (.v 7)) (.v 12)) (.v 14)) (.mul 2 (.v 18)))
private noncomputable def fr231:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr232:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 21))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 19))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr233:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 17))
private noncomputable def fr234:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 21) (.v 22)) (.v 14)) (.v 23)) (.v 24))
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 16)) (.mul 4 (.v 15))) (.v 25))
private noncomputable def fr236:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 2)) (.v 5)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 13)) (.mul 4 (.v 18))) (.v 24))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.v 20) (.v 0))
private noncomputable def fr239:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def fr240:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 14))) (.mul 3 (.v 15)))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 13)))
private noncomputable def fr242:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 18))
private noncomputable def fr243:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 7)) (.v 21)) (.v 12)) (.v 14)) (.v 23))
private noncomputable def fr244:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 16)) (.v 25))
private noncomputable def fr245:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 21))) (.mul 5 (.v 11))) (.mul 8 (.v 12))) (.v 13)) (.mul 24 (.v 22)))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.add (.v 6) (.v 11))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 6)) (.v 7)) (.v 12)) (.v 14)) (.mul 2 (.v 17)))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 12))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr249:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 20))) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr250:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 13)) (.v 17))
private noncomputable def fr251:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 14)) (.v 22)) (.v 23))
private noncomputable def fr252:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 16)) (.mul 4 (.v 15))) (.v 24))
private noncomputable def fr253:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 13)) (.mul 4 (.v 17))) (.v 23))
private noncomputable def fr254:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 0))
private noncomputable def fr255:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 7)) (.v 20)) (.v 12)) (.v 14)) (.v 22))
private noncomputable def fr256:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 17))) (.v 11))
private noncomputable def fr257:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 16)) (.v 24))
private noncomputable def fr258:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 20))) (.mul 5 (.v 11))) (.mul 8 (.v 12))) (.v 13)) (.mul 24 (.v 21)))
private noncomputable def fr259:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 22))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 13)) (.mul 2 (.v 16)))
private noncomputable def fr261:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.v 10))
private noncomputable def fr262:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 12))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 19)) (.v 16))
private noncomputable def fr264:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 13)) (.v 20)) (.v 21))
private noncomputable def fr265:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 19)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr266:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 19))
private noncomputable def fr267:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 19)))
private noncomputable def fr268:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 15)) (.v 13)) (.v 20))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 22))
private noncomputable def fr270:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.v 1))
private noncomputable def fr271:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 4)) (.v 2))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 5))) (.v 6))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.neg (.v 5))
private noncomputable def fr274:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 4))) (.v 1)) (.v 6))
private noncomputable def fr276:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def fr277:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 7)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 11))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 12)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr283:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 17))) (.mul 87 (.v 9))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr284:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 7)) (.v 13))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 11)) (.mul 4 (.v 10))) (.v 22))
private noncomputable def fr286:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 8)) (.v 1)) (.v 17)) (.mul 2 (.v 9)))
private noncomputable def fr287:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 5))
private noncomputable def fr288:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 18))
private noncomputable def fr289:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 10)) (.v 9)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr290:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 7)))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 12)) (.mul 2 (.v 13))) (.v 20))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 11)) (.v 22))
private noncomputable def fr293:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 8)) (.mul 15 (.v 0))) (.mul 93 (.v 16))) (.mul 22 (.v 1))) (.mul 27 (.v 12))) (.mul 13 (.v 2))) (.mul 22 (.v 17))) (.mul 299 (.v 9))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 21)))
private noncomputable def fr294:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 2))
private noncomputable def fr295:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 20))
private noncomputable def fr296:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr297:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr298:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 11)) (.mul 4 (.v 10))) (.v 21))
private noncomputable def fr299:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 15))) (.v 20))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 16)) (.v 14)) (.v 19))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 17))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 22)) (.mul 24 (.v 18)))
private noncomputable def fr302:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 12))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr303:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 21))) (.v 22))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.neg (.v 18))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 13))) (.v 20))
private noncomputable def fr306:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 18))) (.mul 3 (.v 21)))
private noncomputable def fr307:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 23))) (.mul 4 (.v 13)))
private noncomputable def fr308:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr309:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 10)) (.v 22))
private noncomputable def fr310:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 4))
private noncomputable def fr311:FQ.R:=.le (.k 0) (.add (.v 5) (.v 6))
private noncomputable def fr312:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr314:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 8))) (.mul 28 (.v 13))) (.mul 6 (.v 11))) (.mul 12 (.v 5))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 6))) (.mul 2 (.v 12))) (.mul 21 (.v 9))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr315:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 12)) (.v 7))
private noncomputable def fr316:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 16)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr317:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 20))
private noncomputable def fr318:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 11)) (.v 21)) (.v 22)) (.mul 4 (.v 10))) (.v 19))
private noncomputable def fr319:FQ.R:=.le (.k 0) (.add (.neg (.v 21)) (.mul 2 (.v 5)))
private noncomputable def fr320:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 1))
private noncomputable def fr321:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 21)) (.mul 4 (.v 17))) (.mul 3 (.v 3)))
private noncomputable def fr322:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 21)) (.v 15)) (.v 12)) (.v 17)) (.v 18))
private noncomputable def fr323:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 4)) (.v 20))
private noncomputable def fr324:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 6))
private noncomputable def fr325:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 12)))
private noncomputable def fr326:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr327:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 14))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr328:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 13)) (.v 11))
private noncomputable def fr329:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 18)) (.v 19)) (.v 20))
private noncomputable def fr330:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 21))
private noncomputable def fr331:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 4)))
private noncomputable def fr332:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 18))) (.mul 3 (.v 12)))
private noncomputable def fr333:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 23))
private noncomputable def fr334:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 13)) (.v 18)) (.v 19))
private noncomputable def fr335:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 10)) (.v 21))
private noncomputable def fr336:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.mul 2 (.v 6)))
private noncomputable def fr337:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 7))) (.mul 4 (.v 4))) (.v 8))
private noncomputable def fr338:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 4)) (.v 0))
private noncomputable def fr339:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 1))
private noncomputable def fr340:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 5))) (.mul 3 (.v 8)))
private noncomputable def fr341:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 2)) (.v 3))
private noncomputable def fr342:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr343:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 12))) (.mul 21 (.v 13))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr344:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 12)) (.v 11))
private noncomputable def fr345:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 20))) (.v 21))
private noncomputable def fr346:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 23))) (.v 19))
private noncomputable def fr347:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 17))) (.mul 3 (.v 20)))
private noncomputable def fr348:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 22)))
private noncomputable def fr349:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 23))
private noncomputable def fr350:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 12)) (.v 17)) (.v 18))
private noncomputable def fr351:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 10)) (.v 21))
private noncomputable def fr352:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 12))) (.v 22)) (.mul 24 (.v 16)))
private noncomputable def fr353:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr354:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 6) (.v 0)) (.v 7)) (.v 8)) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 11) (.mul 2 (.v 6))) (.mul 4 (.v 8))) (.mul 4 (.v 5))) (.mul 2 (.v 12)))
private noncomputable def fr356:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 11)) (.mul 5 (.v 2))) (.mul 28 (.v 13))) (.mul 6 (.v 6))) (.mul 12 (.v 0))) (.mul 6 (.v 14))) (.mul 87 (.v 3))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 1))) (.mul 2 (.v 8))) (.mul 21 (.v 5))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr357:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 18)) (.v 10))
private noncomputable def fr358:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 9)) (.v 19))
private noncomputable def fr359:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 9)) (.v 19))
private noncomputable def fr360:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 14))
private noncomputable def fr361:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def fr362:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 11)) (.v 6)) (.v 14)) (.mul 2 (.v 3)))
private noncomputable def fr363:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 3))) (.v 18))
private noncomputable def fr364:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 0)))
private noncomputable def fr365:FQ.R:=.le (.k 0) (.neg (.v 15))
private noncomputable def fr366:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 9))) (.mul 3 (.v 4)))
private noncomputable def fr367:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 0)) (.mul 2 (.v 10))) (.v 1))
private noncomputable def fr368:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 2))
private noncomputable def fr369:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 1))) (.mul 3 (.v 4)))
private noncomputable def fr370:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 6))) (.v 1)) (.v 7))
private noncomputable def fr371:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 8) (.mul 2 (.v 5))) (.mul 4 (.v 9))) (.mul 4 (.v 10))) (.mul 2 (.v 11)))
private noncomputable def fr372:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 3))) (.mul 28 (.v 12))) (.mul 6 (.v 5))) (.mul 12 (.v 13))) (.mul 6 (.v 0))) (.mul 87 (.v 1))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 9))) (.mul 21 (.v 10))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr373:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 18)) (.v 19))
private noncomputable def fr374:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 20)) (.v 21)) (.v 22))
private noncomputable def fr375:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 1))) (.mul 2 (.v 4))) (.v 23))
private noncomputable def fr376:FQ.R:=.le (.k 0) (.neg (.v 20))
private noncomputable def fr377:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 6)) (.v 18)) (.mul 4 (.v 19))) (.v 22))
private noncomputable def fr378:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 1))) (.v 18))
private noncomputable def fr379:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 13)))
private noncomputable def fr380:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 2))
private noncomputable def fr381:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 20))) (.mul 3 (.v 4)))
private noncomputable def fr382:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 9) (.v 18)))
private noncomputable def fr383:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 6)) (.v 15)) (.v 9)) (.v 20)) (.v 21))
private noncomputable def fr384:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 19))) (.v 16))
private noncomputable def fr385:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 9))) (.v 2)) (.v 23))
private noncomputable def fr386:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 16))
private noncomputable def fr387:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 16)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr388:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 11))) (.v 22))
private noncomputable def fr389:FQ.R:=.le (.k 0) (.neg (.v 19))
private noncomputable def fr390:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 17)) (.mul 4 (.v 18))) (.v 21))
private noncomputable def fr391:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 19))) (.mul 3 (.v 11)))
private noncomputable def fr392:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 17)))
private noncomputable def fr393:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 12)) (.v 19)) (.v 20))
private noncomputable def fr394:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 10)) (.v 22))
private noncomputable def fr395:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 12))) (.v 17)) (.mul 24 (.v 16)))
private noncomputable def fr396:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 11)) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def fr397:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr398:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 11))) (.mul 21 (.v 14))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr399:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 13))
private noncomputable def fr400:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 12)) (.v 19)) (.v 20))
private noncomputable def fr401:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 18)) (.mul 4 (.v 13))) (.v 20))
private noncomputable def fr402:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.mul 2 (.v 4))) (.k 1))
private noncomputable def fr403:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 12))) (.mul 3 (.v 21)))
private noncomputable def fr404:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 11) (.v 18)))
private noncomputable def fr405:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 11)) (.v 12)) (.v 19))
private noncomputable def fr406:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 11))) (.v 10)) (.v 22))
private noncomputable def fr407:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 16))) (.mul 5 (.v 9))) (.mul 8 (.v 11))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr408:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr409:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 9))) (.v 3))
private noncomputable def fr410:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 6))) (.mul 28 (.v 13))) (.mul 6 (.v 11))) (.mul 12 (.v 14))) (.mul 6 (.v 0))) (.mul 87 (.v 2))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 12))) (.mul 21 (.v 7))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr411:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 12)) (.v 5))
private noncomputable def fr412:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 18)) (.v 9)) (.v 19)) (.v 20))
private noncomputable def fr413:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 2))) (.mul 2 (.v 3))) (.v 21))
private noncomputable def fr414:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 11)) (.v 8)) (.v 22)) (.mul 4 (.v 10))) (.v 20))
private noncomputable def fr415:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.mul 2 (.v 14)))
private noncomputable def fr416:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 8)) (.v 16)) (.v 12)) (.v 9)) (.v 19))
private noncomputable def fr417:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 10))) (.v 17))
private noncomputable def fr418:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 12))) (.v 4)) (.v 21))
private noncomputable def fr419:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 17))
private noncomputable def fr420:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 2) (.mul 3 (.v 0))) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr421:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr422:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 2))
private noncomputable def fr423:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 5))) (.v 3)) (.v 0)) (.v 2)) (.mul 2 (.v 8)))
private noncomputable def fr424:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 9))
private noncomputable def fr425:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 7)) (.mul 2 (.v 9))) (.v 10))
private noncomputable def fr426:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 8))) (.v 1)) (.v 4))
private noncomputable def fr427:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 2))) (.v 3))
private noncomputable def fr428:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.v 5)) (.v 1)) (.v 6)) (.v 2)) (.mul 2 (.v 7)))
private noncomputable def fr429:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 4)) (.mul 2 (.v 8))) (.mul 4 (.v 6))) (.v 3))
private noncomputable def fr430:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 6)) (.v 0))
private noncomputable def fr431:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr432:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 7))
private noncomputable def fr433:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 5)) (.v 1))
private noncomputable def fr434:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.v 12))
private noncomputable def fr435:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 18))
private noncomputable def fr436:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 14))) (.v 12)) (.v 7)) (.v 3)) (.mul 2 (.v 16)))
private noncomputable def fr437:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 19))
private noncomputable def fr438:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 19))) (.v 9))
private noncomputable def fr439:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 10)) (.v 18))
private noncomputable def fr440:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 16)) (.mul 2 (.add (.v 17) (.mul 2 (.v 15)))))
private noncomputable def fr441:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr442:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr443:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 6))) (.v 2))
private noncomputable def fr444:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 9)) (.v 5)) (.v 10)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr445:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 3))) (.mul 28 (.v 11))) (.mul 6 (.v 8))) (.mul 12 (.v 9))) (.mul 6 (.v 12))) (.mul 87 (.v 1))) (.mul 9 (.v 13))) (.mul 8 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 10))) (.mul 21 (.v 4))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr446:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 17)) (.v 7))
private noncomputable def fr447:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 16)) (.v 6)) (.v 18))
private noncomputable def fr448:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 6)) (.v 18))
private noncomputable def fr449:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 0)) (.v 8)) (.v 12)) (.mul 2 (.v 1)))
private noncomputable def fr450:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.mul 2 (.v 9)))
private noncomputable def fr451:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 1))
private noncomputable def fr452:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 6))) (.v 2)) (.v 1)) (.v 8)) (.mul 2 (.v 10)))
private noncomputable def fr453:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 11))) (.v 19))
private noncomputable def fr454:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 13))) (.v 11)) (.v 7)) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr455:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 18))
private noncomputable def fr456:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 10)) (.v 19))
private noncomputable def fr457:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 16) (.mul 2 (.v 14)))))
private noncomputable def fr458:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr459:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 2)))
private noncomputable def fr460:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 3))
private noncomputable def fr461:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 0))
private noncomputable def fr462:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 15)) (.mul 2 (.v 14)))
private noncomputable def fr463:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 15)) (.v 19)) (.v 20))
private noncomputable def fr464:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 14))) (.v 20))
private noncomputable def fr465:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 5)) (.mul 2 (.v 15))) (.v 10)) (.v 7)) (.v 3)) (.mul 2 (.v 16)))
private noncomputable def fr466:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 16)) (.v 15)) (.v 19))
private noncomputable def fr467:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 12))
private noncomputable def fr468:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 16))
private noncomputable def fr469:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 21))) (.v 11))
private noncomputable def fr470:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 16))) (.v 20))
private noncomputable def fr471:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 10))
private noncomputable def fr472:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 14))) (.v 21)) (.v 7)) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr473:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 10)))
private noncomputable def fr474:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 2 (.v 1))) (.k 1))
private noncomputable def fr475:FQ.R:=.le (.k 0) (.add (.neg (.v 0)) (.mul 2 (.v 1)))
private noncomputable def fr476:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 17))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr477:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 18)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr478:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr479:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 17))
private noncomputable def fr480:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 16)) (.v 19)) (.v 20))
private noncomputable def fr481:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 23)) (.mul 24 (.v 18)))
private noncomputable def fr482:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 11))) (.v 10))
private noncomputable def fr483:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 13))
private noncomputable def fr484:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 14)) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def fr485:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 13))
private noncomputable def fr486:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 16))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr487:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 11)) (.v 19)) (.v 20))
private noncomputable def fr488:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 18)) (.mul 4 (.v 12))) (.v 20))
private noncomputable def fr489:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 16))
private noncomputable def fr490:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 18)))
private noncomputable def fr491:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 14)) (.v 11)) (.v 19))
private noncomputable def fr492:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr493:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 7)) (.mul 4 (.v 0))) (.mul 2 (.v 8))) (.v 1)) (.mul 11 (.v 9))) (.mul 4 (.v 2))) (.v 10)) (.mul 28 (.v 11))) (.mul 6 (.v 12))) (.mul 3 (.v 13)))
private noncomputable def fr494:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 14)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr495:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 15))
private noncomputable def fr496:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 16))
private noncomputable def fr497:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 19)))
private noncomputable def fr498:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr499:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 17))
private noncomputable def fr500:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 4)) (.v 22)) (.v 23))
private noncomputable def fr501:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 15))) (.v 24))
private noncomputable def fr502:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 7)) (.v 1)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr503:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 19))) (.v 23))
private noncomputable def fr504:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 14))
private noncomputable def fr505:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 15)))
private noncomputable def fr506:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 14)))
private noncomputable def fr507:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 20)) (.v 3)) (.v 4)) (.v 22))
private noncomputable def fr508:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 16)) (.v 24))
private noncomputable def fr509:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 20))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 14)) (.mul 24 (.v 21)))
private noncomputable def fr510:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 13))
private noncomputable def fr511:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 18)))
private noncomputable def fr512:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr513:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 18))
private noncomputable def fr514:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 4)) (.v 21)) (.v 22))
private noncomputable def fr515:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 15))) (.v 23))
private noncomputable def fr516:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 18))) (.v 22))
private noncomputable def fr517:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 19)) (.v 3)) (.v 4)) (.v 21))
private noncomputable def fr518:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 16)) (.v 23))
private noncomputable def fr519:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 14)) (.mul 24 (.v 20)))
private noncomputable def fr520:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def fr521:FQ.R:=.le (.k 0) (.add (.v 9) (.v 13))
private noncomputable def fr522:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 15))
private noncomputable def fr523:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 15))) (.v 24))
private noncomputable def fr524:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 12))
private noncomputable def fr525:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 19))
private noncomputable def fr526:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 19)))
private noncomputable def fr527:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr528:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr529:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr530:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 16))
private noncomputable def fr531:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 4)) (.v 20)) (.v 21))
private noncomputable def fr532:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr533:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 18)) (.v 3)) (.v 4)) (.v 20))
private noncomputable def fr534:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 16)))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 8))) (.v 11))
private noncomputable def fr536:FQ.R:=.le (.k 0) (.add (.v 12) (.v 13))
private noncomputable def fr537:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 8)) (.v 16))
private noncomputable def fr538:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 12)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 17)))
private noncomputable def fr539:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 8))) (.mul 4 (.v 3))) (.v 11))
private noncomputable def fr540:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 9))) (.mul 87 (.v 8))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr541:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 3)) (.v 14))
private noncomputable def fr542:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 4))
private noncomputable def fr543:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 17))) (.v 23))
private noncomputable def fr544:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 8))) (.v 7))
private noncomputable def fr545:FQ.R:=.le (.k 0) (.sub (.v 18) (.k 1))
private noncomputable def fr546:FQ.R:=.le (.k 0) (.add (.v 9) (.v 10))
private noncomputable def fr547:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 12)) (.v 13))
private noncomputable def fr548:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr549:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 8))) (.mul 87 (.v 12))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr550:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 7)) (.v 14))
private noncomputable def fr551:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 15)) (.v 1)) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr552:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr553:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 12))) (.v 7))
private noncomputable def fr554:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 17))
private noncomputable def fr555:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 9)) (.v 2))
private noncomputable def fr556:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 10))
private noncomputable def fr557:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr558:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 15))
private noncomputable def fr559:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 18))
private noncomputable def fr560:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr561:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 10))
private noncomputable def fr562:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 17))) (.v 22))
private noncomputable def fr563:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.k 0))
private noncomputable def fr564:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 12))) (.v 10))
private noncomputable def fr565:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 13))) (.v 10))
private noncomputable def fr566:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 14))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 11))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr567:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 15)) (.v 12)) (.v 16)) (.v 17))
private noncomputable def fr568:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 6))
private noncomputable def fr569:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 18)) (.mul 4 (.v 19))) (.v 17))
private noncomputable def fr570:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 12)) (.v 19))
private noncomputable def fr571:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 14)) (.v 13)) (.v 12)) (.v 16))
private noncomputable def fr572:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 11))
private noncomputable def fr573:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 20)) (.mul 4 (.v 21))) (.v 19))
private noncomputable def fr574:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 20))
private noncomputable def fr575:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 13)) (.v 21))
private noncomputable def fr576:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 15)) (.v 13)) (.v 18))
private noncomputable def fr577:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 16)) (.v 17))
private noncomputable def fr578:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 15)) (.v 12)) (.v 18)) (.v 19))
private noncomputable def fr579:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 16)) (.mul 4 (.v 17))) (.v 19))
private noncomputable def fr580:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 16))
private noncomputable def fr581:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 16)))
private noncomputable def fr582:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 12)) (.v 17))
private noncomputable def fr583:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 14)) (.v 13)) (.v 12)) (.v 18))
private noncomputable def fr584:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 11))) (.mul 3 (.v 15)))
private noncomputable def fr585:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 17))
private noncomputable def fr586:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 2))
private noncomputable def fr587:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 7)) (.v 1)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr588:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 3 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr589:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr590:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 16))
private noncomputable def fr591:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 3 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr592:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 16))
private noncomputable def fr593:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 17)))
private noncomputable def fr594:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 16))
private noncomputable def fr595:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 17))
private noncomputable def fr596:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 3 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr597:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 4 (.v 0))) (.v 2))
private noncomputable def fr598:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 1))
private noncomputable def fr599:FQ.R:=.le (.k 0) (.add (.v 8) (.v 9))
private noncomputable def fr600:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 10))) (.mul 3 (.v 11)))
private noncomputable def fr601:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 8))) (.mul 6 (.v 15))) (.mul 87 (.v 10))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr602:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 7)) (.v 19))
private noncomputable def fr603:FQ.R:=.le (.k 0) (.neg (.v 16))
private noncomputable def fr604:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 4)) (.v 20)) (.v 21))
private noncomputable def fr605:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 13)) (.v 1)) (.v 15)) (.mul 2 (.v 10)))
private noncomputable def fr606:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 19))) (.v 21))
private noncomputable def fr607:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr608:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 11)))
private noncomputable def fr609:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 7)) (.k 4))
private noncomputable def fr610:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 17)) (.v 3)) (.v 4)) (.v 20))
private noncomputable def fr611:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 8)) (.mul 2 (.v 19))) (.v 9))
private noncomputable def fr612:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 1)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.v 4)) (.mul 11 (.v 5))) (.mul 4 (.v 6))) (.v 7)) (.mul 28 (.v 8))) (.mul 6 (.v 9))) (.mul 3 (.v 10)))
private noncomputable def fr613:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr614:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 13))
private noncomputable def fr615:FQ.R:=.le (.k 0) (.add (.v 5) (.v 10))
private noncomputable def fr616:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 15))) (.mul 2 (.v 0))) (.mul 2 (.v 16)))
private noncomputable def fr617:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.mul 4 (.v 15))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr618:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 18))) (.mul 4 (.v 10))) (.mul 2 (.v 15))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr619:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 20))
private noncomputable def fr620:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 0)) (.v 21)) (.v 22))
private noncomputable def fr621:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 13)) (.mul 4 (.v 23))) (.v 12))
private noncomputable def fr622:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fr623:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 1)) (.v 4)) (.v 7)) (.mul 2 (.v 8)))
private noncomputable def fr624:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 11)) (.mul 4 (.v 20))) (.v 22))
private noncomputable def fr625:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 16))
private noncomputable def fr626:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 8))) (.v 11))
private noncomputable def fr627:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 23)))
private noncomputable def fr628:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 11)) (.k 4))
private noncomputable def fr629:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 18)) (.v 15)) (.v 0)) (.v 21))
private noncomputable def fr630:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 20))) (.v 10))
private noncomputable def fr631:FQ.R:=.le (.k 0) (.add (.neg (.v 5)) (.v 10))
private noncomputable def fr632:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 2)) (.mul 4 (.v 8))) (.mul 3 (.v 14)))
private noncomputable def fr633:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 16))) (.mul 4 (.v 10))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr634:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 19))
private noncomputable def fr635:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 1)) (.mul 2 (.v 8))) (.v 14))
private noncomputable def fr636:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 18)) (.v 0)) (.v 20)) (.v 21))
private noncomputable def fr637:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 13)) (.mul 4 (.v 14))) (.v 12))
private noncomputable def fr638:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 11)) (.mul 4 (.v 19))) (.v 21))
private noncomputable def fr639:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 14)))
private noncomputable def fr640:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 11)) (.k 4))
private noncomputable def fr641:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 16)) (.v 17)) (.v 0)) (.v 20))
private noncomputable def fr642:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 19))) (.v 10))
private noncomputable def fr643:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 1)) (.mul 2 (.v 2))) (.v 3)) (.mul 4 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 5)))
private noncomputable def fr644:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 7)) (.mul 4 (.v 1))) (.mul 2 (.v 8))) (.v 2)) (.mul 11 (.v 9))) (.mul 4 (.v 3))) (.v 10)) (.mul 28 (.v 11))) (.mul 6 (.v 12))) (.mul 3 (.v 13)))
private noncomputable def fr645:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 14)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr646:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr647:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 8))) (.mul 6 (.v 2))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 4))) (.mul 21 (.v 17))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr648:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 20))
private noncomputable def fr649:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 23))) (.v 15))
private noncomputable def fr650:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 3))
private noncomputable def fr651:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 10))
private noncomputable def fr652:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 7)) (.v 2)) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def fr653:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 14)) (.mul 4 (.v 20))) (.v 22))
private noncomputable def fr654:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 23)))
private noncomputable def fr655:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 14)) (.k 4))
private noncomputable def fr656:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 18)) (.v 4)) (.v 0)) (.v 21))
private noncomputable def fr657:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 20))) (.v 13))
private noncomputable def fr658:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 8))) (.v 2)) (.v 9)) (.mul 2 (.v 3))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 4)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr659:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 7))) (.v 8))
private noncomputable def fr660:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 9))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr661:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 7)) (.v 12))
private noncomputable def fr662:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 20)) (.v 4)) (.v 21)) (.v 22))
private noncomputable def fr663:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 10)) (.mul 4 (.v 23))) (.v 8))
private noncomputable def fr664:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 13)) (.v 1)) (.v 16)) (.mul 2 (.v 9)))
private noncomputable def fr665:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 7)) (.mul 4 (.v 12))) (.v 22))
private noncomputable def fr666:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr667:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 23)))
private noncomputable def fr668:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 18)) (.v 3)) (.v 4)) (.v 21))
private noncomputable def fr669:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.mul 2 (.v 12))) (.v 19))
private noncomputable def fr670:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 13)) (.mul 15 (.v 0))) (.mul 93 (.v 14))) (.mul 22 (.v 1))) (.mul 27 (.v 15))) (.mul 13 (.v 2))) (.mul 22 (.v 16))) (.mul 299 (.v 9))) (.mul 48 (.v 17))) (.mul 48 (.v 18))) (.mul 5 (.v 19))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 20)))
private noncomputable def fr671:FQ.R:=.le (.k 0) (.neg (.v 7))
private noncomputable def fr672:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 8)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr673:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 8))) (.v 9))
private noncomputable def fr674:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 1))) (.mul 28 (.v 15))) (.mul 6 (.v 2))) (.mul 12 (.v 16))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr675:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 8)) (.v 13))
private noncomputable def fr676:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 19)) (.v 0)) (.v 20)) (.v 21))
private noncomputable def fr677:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 22)) (.mul 4 (.v 23))) (.v 9))
private noncomputable def fr678:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 16))) (.v 3))
private noncomputable def fr679:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 11))
private noncomputable def fr680:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 14)) (.v 2)) (.v 11)) (.mul 2 (.v 10)))
private noncomputable def fr681:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 8)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr682:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 2) (.v 22)) (.v 10)) (.v 23))
private noncomputable def fr683:FQ.R:=.le (.k 0) (.neg (.v 22))
private noncomputable def fr684:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 8)) (.k 4))
private noncomputable def fr685:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 17)) (.v 4)) (.v 0)) (.v 20))
private noncomputable def fr686:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 16)) (.mul 2 (.v 13))) (.v 18))
private noncomputable def fr687:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 1))) (.v 2))
private noncomputable def fr688:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 4))
private noncomputable def fr689:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 3))) (.mul 3 (.v 7)))
private noncomputable def fr690:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 6))) (.mul 28 (.v 11))) (.mul 6 (.v 5))) (.mul 12 (.v 12))) (.mul 6 (.v 13))) (.mul 87 (.v 3))) (.mul 9 (.v 0))) (.mul 8 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 21 (.v 8))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr691:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 11)) (.v 1)) (.v 9))
private noncomputable def fr692:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 17)) (.v 18)) (.v 19)) (.v 20))
private noncomputable def fr693:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr694:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 13))
private noncomputable def fr695:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 10)) (.v 5)) (.v 13)) (.mul 2 (.v 3)))
private noncomputable def fr696:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 21)) (.v 1)) (.mul 4 (.v 9))) (.v 20))
private noncomputable def fr697:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 1)) (.k 4))
private noncomputable def fr698:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 5)) (.v 21)) (.v 14)) (.v 16)) (.v 18)) (.v 19))
private noncomputable def fr699:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 12)) (.mul 2 (.v 9))) (.v 15))
private noncomputable def fr700:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 14) (.mul 2 (.v 10))) (.v 23)) (.v 11)) (.v 22)) (.v 10)) (.k 2))
private noncomputable def fr701:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.v 18))
private noncomputable def fr702:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 1))) (.mul 28 (.v 14))) (.mul 6 (.v 2))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 9))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 4))) (.mul 21 (.v 11))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr703:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 8)) (.v 12))
private noncomputable def fr704:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 19)) (.v 0)) (.v 22))
private noncomputable def fr705:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 3))
private noncomputable def fr706:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 0)) (.v 22))
private noncomputable def fr707:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 8)) (.mul 4 (.v 12))) (.v 21))
private noncomputable def fr708:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 9))) (.v 8))
private noncomputable def fr709:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 13) (.mul 2 (.v 9))) (.v 23)) (.v 16)) (.v 10)) (.v 9)))
private noncomputable def fr710:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.mul 2 (.v 12))) (.v 18))
private noncomputable def fr711:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 18))
private noncomputable def fr712:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.v 11))
private noncomputable def fr713:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.v 13)) (.v 3)) (.v 4)) (.v 0)) (.mul 2 (.v 14)))
private noncomputable def fr714:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 1))) (.mul 28 (.v 16))) (.mul 6 (.v 2))) (.mul 12 (.v 13))) (.mul 6 (.v 17))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr715:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 8)) (.v 14))
private noncomputable def fr716:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 20)) (.v 0)) (.v 21)) (.v 22))
private noncomputable def fr717:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 20)) (.v 0)) (.v 23))
private noncomputable def fr718:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 24))) (.v 9))
private noncomputable def fr719:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 3))
private noncomputable def fr720:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 0)) (.v 23))
private noncomputable def fr721:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 17))
private noncomputable def fr722:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 8)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr723:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr724:FQ.R:=.le (.k 0) (.sub (.v 14) (.k 1))
private noncomputable def fr725:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 24)))
private noncomputable def fr726:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 13)) (.mul 2 (.v 14))) (.v 19))
private noncomputable def fr727:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 19))
private noncomputable def fr728:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 1))) (.mul 28 (.v 15))) (.mul 6 (.v 2))) (.mul 12 (.v 16))) (.mul 6 (.v 17))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr729:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 14)) (.v 2)) (.v 17)) (.mul 2 (.v 10)))
private noncomputable def fr730:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 8)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr731:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr732:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.mul 2 (.v 16)))
private noncomputable def fr733:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.v 19))
private noncomputable def fr734:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr735:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 11)) (.v 15))
private noncomputable def fr736:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 13)) (.mul 4 (.v 10))) (.v 12))
private noncomputable def fr737:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 0)) (.v 3)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr738:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr739:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 7)) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr740:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 10)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr741:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 12))
private noncomputable def fr742:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 1))) (.mul 28 (.v 15))) (.mul 6 (.v 2))) (.mul 12 (.v 16))) (.mul 6 (.v 17))) (.mul 87 (.v 8))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 4))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr743:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 10)) (.v 14))
private noncomputable def fr744:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 12)) (.mul 4 (.v 9))) (.v 11))
private noncomputable def fr745:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 9)))
private noncomputable def fr746:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 16)) (.mul 2 (.v 14))) (.v 20))
private noncomputable def fr747:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 1)) (.mul 5 (.v 15))) (.v 2)) (.v 16)) (.mul 2 (.v 3))) (.v 17)) (.mul 16 (.v 8))) (.mul 4 (.v 18))) (.v 20)) (.v 4)) (.mul 2 (.add (.v 21) (.mul 2 (.v 19)))))
private noncomputable def fr748:FQ.R:=.le (.k 0) (.add (.neg (.v 16)) (.v 20))
private noncomputable def fr749:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))) (.v 7)) (.mul 2 (.v 0))) (.v 6))
private noncomputable def fr750:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.v 12)) (.v 3)) (.v 4)) (.v 0)) (.mul 2 (.v 13)))
private noncomputable def fr751:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 14) (.mul 2 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr752:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 1))) (.mul 28 (.v 16))) (.mul 6 (.v 2))) (.mul 12 (.v 12))) (.mul 6 (.v 17))) (.mul 87 (.v 9))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 4))) (.mul 21 (.v 11))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr753:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 21)) (.v 0)) (.v 22)) (.v 23))
private noncomputable def fr754:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 10)) (.mul 4 (.v 24))) (.v 8))
private noncomputable def fr755:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 2)) (.v 3)) (.v 7)) (.mul 4 (.v 13))) (.v 23))
private noncomputable def fr756:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr757:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 7)) (.k 4))
private noncomputable def fr758:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 2)) (.v 3)) (.v 19)) (.v 4)) (.v 0)) (.v 22))
private noncomputable def fr759:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 14)) (.mul 15 (.v 1))) (.mul 93 (.v 16))) (.mul 22 (.v 2))) (.mul 27 (.v 12))) (.mul 13 (.v 3))) (.mul 22 (.v 17))) (.mul 299 (.v 9))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 4))) (.v 7)) (.mul 24 (.v 21)))
private noncomputable def fr760:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.v 3)) (.v 4)) (.mul 4 (.v 5)))
private noncomputable def fr761:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.sub (.neg (.v 6)) (.mul 2 (.v 0))) (.v 7)) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 10)))
private noncomputable def fr762:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 11))
private noncomputable def fr763:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 12)) (.mul 4 (.v 6))) (.mul 2 (.v 13))) (.v 0)) (.mul 11 (.v 1))) (.mul 4 (.v 7))) (.v 14)) (.mul 28 (.v 2))) (.mul 6 (.v 15))) (.mul 3 (.v 16)))
private noncomputable def fr764:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 8))) (.v 17)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr765:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 17))) (.v 18))
private noncomputable def fr766:FQ.R:=.le (.k 0) (.add (.v 1) (.v 16))
private noncomputable def fr767:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr768:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 7))) (.v 2)) (.v 20))
private noncomputable def fr769:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 20))
private noncomputable def fr770:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 6))) (.mul 28 (.v 13))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 14))) (.mul 87 (.v 2))) (.mul 9 (.v 15))) (.mul 8 (.v 21))) (.mul 4 (.v 16))) (.mul 2 (.v 8))) (.mul 21 (.v 19))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr771:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 17)) (.v 5))
private noncomputable def fr772:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 21) (.v 22)) (.v 9)) (.v 23)) (.v 24))
private noncomputable def fr773:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 21) (.v 22)) (.v 9)) (.v 25))
private noncomputable def fr774:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 18))
private noncomputable def fr775:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 1))
private noncomputable def fr776:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 1))) (.v 7))
private noncomputable def fr777:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 14))
private noncomputable def fr778:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 17)) (.mul 4 (.v 5))) (.v 24))
private noncomputable def fr779:FQ.R:=.le (.k 0) (.v 21)
private noncomputable def fr780:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 2))) (.v 17))
private noncomputable def fr781:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 7))) (.mul 2 (.v 21))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 25)))
private noncomputable def fr782:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 21)) (.v 8)) (.v 9)) (.v 23))
private noncomputable def fr783:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 6)) (.mul 5 (.v 13))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 14)) (.mul 16 (.v 2))) (.mul 4 (.v 15))) (.v 16)) (.v 8)) (.mul 2 (.add (.v 22) (.mul 2 (.v 21)))))
private noncomputable def fr784:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 8))) (.v 13)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr785:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 14))
private noncomputable def fr786:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 6))) (.mul 28 (.v 18))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 15))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 8))) (.mul 21 (.v 16))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr787:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 13)) (.v 5))
private noncomputable def fr788:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 21)) (.v 9)) (.v 22)) (.v 23))
private noncomputable def fr789:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 14))
private noncomputable def fr790:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 15))
private noncomputable def fr791:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 13)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr792:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr793:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 0) (.v 3)) (.v 2)) (.v 4))
private noncomputable def fr794:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 13)) (.k 4))
private noncomputable def fr795:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 19)) (.v 8)) (.v 9)) (.v 22))
private noncomputable def fr796:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 20))
private noncomputable def fr797:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 20))
private noncomputable def fr798:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 6 (.v 6)) (.mul 4 (.v 7))) (.mul 2 (.v 8))) (.v 0)) (.mul 11 (.v 1))) (.mul 4 (.v 9))) (.v 10)) (.mul 28 (.v 2))) (.mul 6 (.v 11))) (.mul 3 (.v 12)))
private noncomputable def fr799:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 2))) (.mul 3 (.v 4)))
private noncomputable def fr800:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 6)) (.mul 5 (.v 7))) (.mul 28 (.v 8))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 10))) (.mul 87 (.v 2))) (.mul 9 (.v 11))) (.mul 8 (.v 16))) (.mul 4 (.v 12))) (.mul 2 (.v 17))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr801:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 13)) (.v 5))
private noncomputable def fr802:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 18)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr803:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 10))
private noncomputable def fr804:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 9)) (.v 13)) (.mul 4 (.v 5))) (.v 21))
private noncomputable def fr805:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr806:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 13)) (.k 4))
private noncomputable def fr807:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 9)) (.v 16)) (.v 17)) (.v 19)) (.v 20))
private noncomputable def fr808:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 12))
private noncomputable def fr809:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 9))
private noncomputable def fr810:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 12))
private noncomputable def fr811:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 17) (.mul 2 (.v 2))) (.v 4)) (.v 15)) (.v 3)) (.v 2)) (.k 2))
private noncomputable def fr812:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.mul 2 (.v 1)))
private noncomputable def fr813:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 17)) (.v 6)) (.mul 5 (.v 18))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 15)) (.mul 16 (.v 2))) (.mul 4 (.v 12))) (.v 20)) (.v 8)) (.mul 2 (.add (.v 21) (.mul 2 (.v 19)))))
private noncomputable def fr814:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.v 3))
private noncomputable def fr815:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 6))) (.mul 28 (.v 16))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 17))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 8))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr816:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 13)) (.v 5))
private noncomputable def fr817:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 20)) (.v 9)) (.v 21)) (.v 22))
private noncomputable def fr818:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 13)) (.mul 4 (.v 5))) (.v 22))
private noncomputable def fr819:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr820:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 2))) (.v 4)) (.v 17)) (.v 3)) (.v 2)))
private noncomputable def fr821:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 18)) (.v 8)) (.v 9)) (.v 21))
private noncomputable def fr822:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 15)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr823:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 19))
private noncomputable def fr824:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 15)) (.v 6)) (.mul 5 (.v 16))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 17)) (.mul 16 (.v 2))) (.mul 4 (.v 12))) (.v 19)) (.v 8)) (.mul 2 (.add (.v 20) (.mul 2 (.v 18)))))
private noncomputable def fr825:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 1)) (.v 7))
private noncomputable def fr826:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 19))
private noncomputable def fr827:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 7)) (.v 8)) (.v 9)) (.v 10))
private noncomputable def fr828:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 13)) (.mul 4 (.v 2))) (.mul 3 (.v 4)))
private noncomputable def fr829:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 13))) (.mul 28 (.v 16))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 17))) (.mul 87 (.v 2))) (.mul 9 (.v 6))) (.mul 8 (.v 7))) (.mul 4 (.v 18))) (.mul 2 (.v 19))) (.mul 21 (.v 14))) (.mul 4 (.v 8))) (.k 0)
private noncomputable def fr830:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 11)) (.v 5))
private noncomputable def fr831:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 12))
private noncomputable def fr832:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 17))
private noncomputable def fr833:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 2))) (.v 11))
private noncomputable def fr834:FQ.R:=.le (.k 0) (.add (.neg (.v 20)) (.mul 2 (.v 1)))
private noncomputable def fr835:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 20)) (.mul 4 (.v 9))) (.mul 3 (.v 4)))
private noncomputable def fr836:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 11)) (.k 4))
private noncomputable def fr837:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 20)) (.v 7)) (.v 19)) (.v 9)) (.v 10))
private noncomputable def fr838:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 18))
private noncomputable def fr839:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 18))
private noncomputable def fr840:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 9))
private noncomputable def fr841:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr842:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 6))) (.mul 28 (.v 19))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 15))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 8))) (.mul 21 (.v 17))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr843:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 13)) (.v 5))
private noncomputable def fr844:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 22)) (.v 9)) (.v 18)) (.v 10)) (.v 23))
private noncomputable def fr845:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 10))
private noncomputable def fr846:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 20)) (.v 8)) (.v 9)) (.v 23))
private noncomputable def fr847:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 21))
private noncomputable def fr848:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 21))
private noncomputable def fr849:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 15) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr850:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 6))) (.mul 28 (.v 18))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 19))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 8))) (.mul 21 (.v 16))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr851:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 19))
private noncomputable def fr852:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 10))
private noncomputable def fr853:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 15)) (.v 6)) (.mul 5 (.v 18))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 19)) (.mul 16 (.v 2))) (.mul 4 (.v 12))) (.v 21)) (.v 8)) (.mul 2 (.add (.v 22) (.mul 2 (.v 20)))))
private noncomputable def fr854:FQ.R:=.le (.k 0) (.add (.v 1) (.v 15))
private noncomputable def fr855:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 7))) (.v 2)) (.v 16))
private noncomputable def fr856:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 17) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr857:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 6))) (.mul 28 (.v 20))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 21))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 22))) (.mul 4 (.v 15))) (.mul 2 (.v 8))) (.mul 21 (.v 18))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr858:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 20)) (.v 13)) (.v 5))
private noncomputable def fr859:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 22) (.v 23)) (.v 9)) (.v 24)) (.v 25))
private noncomputable def fr860:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 21))
private noncomputable def fr861:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 13)) (.mul 4 (.v 5))) (.v 25))
private noncomputable def fr862:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 10))
private noncomputable def fr863:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def fr864:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 22)) (.v 8)) (.v 9)) (.v 24))
private noncomputable def fr865:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 7))) (.v 2)) (.v 15))
private noncomputable def fr866:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 6))) (.mul 28 (.v 19))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 20))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 21))) (.mul 4 (.v 22))) (.mul 2 (.v 8))) (.mul 21 (.v 17))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr867:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 21)) (.v 23)) (.v 9)) (.v 18)) (.v 10)) (.v 24))
private noncomputable def fr868:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 20))
private noncomputable def fr869:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 21)) (.v 8)) (.v 9)) (.v 24))
private noncomputable def fr870:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 22))
private noncomputable def fr871:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 16)) (.v 6)) (.mul 5 (.v 19))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 20)) (.mul 16 (.v 2))) (.mul 4 (.v 12))) (.v 22)) (.v 8)) (.mul 2 (.add (.v 23) (.mul 2 (.v 21)))))
private noncomputable def fr872:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 22))
private noncomputable def fr873:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))) (.v 8)) (.mul 2 (.v 4))) (.v 6))
private noncomputable def fr874:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr875:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 16))) (.mul 6 (.v 17))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr876:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 8)) (.v 21))
private noncomputable def fr877:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 22))) (.v 9))
private noncomputable def fr878:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 17))
private noncomputable def fr879:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 5))
private noncomputable def fr880:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 16)))
private noncomputable def fr881:FQ.R:=.le (.k 0) (.neg (.v 21))
private noncomputable def fr882:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 22))
private noncomputable def fr883:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 12)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 21)))
private noncomputable def fr884:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 16)) (.mul 2 (.v 21))) (.v 19))
private noncomputable def fr885:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 0)) (.mul 5 (.v 15))) (.v 1)) (.v 16)) (.mul 2 (.v 2))) (.v 17)) (.mul 16 (.v 10))) (.mul 4 (.v 7))) (.v 19)) (.v 3)) (.mul 2 (.add (.v 20) (.mul 2 (.v 18)))))
private noncomputable def fr886:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 14)) (.v 15)) (.v 9)) (.v 16))
private noncomputable def fr887:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 13))) (.v 17))
private noncomputable def fr888:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 21)) (.mul 5 (.v 6))) (.mul 28 (.v 22))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 18))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 14))) (.mul 4 (.v 23))) (.mul 2 (.v 8))) (.mul 21 (.v 19))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr889:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 22)) (.v 13)) (.v 5))
private noncomputable def fr890:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 14) (.v 15)) (.v 9)) (.v 24))
private noncomputable def fr891:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 17))
private noncomputable def fr892:FQ.R:=.le (.k 0) (.add (.add (.v 21) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr893:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 3))
private noncomputable def fr894:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 14)) (.v 15)) (.v 9))
private noncomputable def fr895:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 21) (.mul 2 (.v 7))) (.mul 2 (.v 14))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 24)))
private noncomputable def fr896:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 14)) (.v 8)) (.v 9)) (.v 16))
private noncomputable def fr897:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 23))
private noncomputable def fr898:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 23))
private noncomputable def fr899:FQ.R:=.le (.k 0) (.add (.v 1) (.v 18))
private noncomputable def fr900:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 2))) (.mul 3 (.v 4)))
private noncomputable def fr901:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 20)) (.mul 5 (.v 6))) (.mul 28 (.v 21))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 22))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 14))) (.mul 4 (.v 18))) (.mul 2 (.v 8))) (.mul 21 (.v 19))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr902:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 21)) (.v 13)) (.v 5))
private noncomputable def fr903:FQ.R:=.le (.k 0) (.v 22)
private noncomputable def fr904:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 20)) (.v 0)) (.v 22)) (.mul 2 (.v 2)))
private noncomputable def fr905:FQ.R:=.le (.k 0) (.add (.add (.v 20) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr906:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 6))) (.mul 28 (.v 17))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 18))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 8))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr907:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 13)) (.v 5))
private noncomputable def fr908:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 18))
private noncomputable def fr909:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 16)) (.v 0)) (.v 18)) (.mul 2 (.v 2)))
private noncomputable def fr910:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 16)) (.v 6)) (.mul 5 (.v 17))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 18)) (.mul 16 (.v 2))) (.mul 4 (.v 12))) (.v 20)) (.v 8)) (.mul 2 (.add (.v 21) (.mul 2 (.v 19)))))
private noncomputable def fr911:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 7) (.v 8)) (.v 9)) (.v 10)) (.v 20))
private noncomputable def fr912:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.v 0)) (.v 17)) (.mul 2 (.v 2)))
private noncomputable def fr913:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 21)) (.v 11)) (.mul 4 (.v 5))) (.v 20))
private noncomputable def fr914:FQ.R:=.le (.k 0) (.add (.neg (.v 21)) (.mul 2 (.v 1)))
private noncomputable def fr915:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 21)) (.v 7)) (.v 19)) (.v 9)) (.v 10))
private noncomputable def fr916:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 15)) (.mul 2 (.v 21))) (.mul 2 (.v 11))) (.mul 4 (.v 5)))
private noncomputable def fr917:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 16) (.mul 2 (.v 2))) (.v 4)) (.v 18)) (.v 3)) (.v 2)) (.k 2))
private noncomputable def fr918:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr919:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 16) (.mul 2 (.v 2))) (.v 4)) (.v 18)) (.v 3)) (.v 2)))
private noncomputable def fr920:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 9))
private noncomputable def fr921:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 0) (.v 1)) (.v 7)) (.v 8)) (.v 9)) (.mul 2 (.v 5)))
private noncomputable def fr922:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.k 1))
private noncomputable def fr923:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 17)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr924:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 18)) (.mul 5 (.v 6))) (.mul 28 (.v 19))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 15))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 16))) (.mul 2 (.v 8))) (.mul 21 (.v 17))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr925:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 9)) (.v 22)) (.v 23))
private noncomputable def fr926:FQ.R:=.le (.k 0) (.v 20)
private noncomputable def fr927:FQ.R:=.le (.k 0) (.add (.add (.v 18) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr928:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 9))
private noncomputable def fr929:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 7)) (.v 20)) (.v 8)) (.v 9)) (.v 22))
private noncomputable def fr930:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 18)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr931:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 16))
private noncomputable def fr932:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 6))) (.v 7))
private noncomputable def fr933:FQ.R:=.le (.k 0) (.add (.v 1) (.v 8))
private noncomputable def fr934:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 9)) (.mul 4 (.v 2))) (.mul 3 (.v 4)))
private noncomputable def fr935:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.mul 2 (.v 0))) (.v 11)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr936:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 15) (.mul 2 (.v 0))) (.mul 4 (.v 12))) (.mul 4 (.v 10))) (.mul 2 (.v 16)))
private noncomputable def fr937:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 9))) (.mul 28 (.v 17))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 18))) (.mul 87 (.v 2))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 8))) (.mul 2 (.v 12))) (.mul 21 (.v 10))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr938:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 6)) (.v 5))
private noncomputable def fr939:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 13)) (.v 16)) (.v 14)) (.v 22))
private noncomputable def fr940:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 13)) (.v 22)) (.v 23))
private noncomputable def fr941:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 7))
private noncomputable def fr942:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 11)) (.v 6)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr943:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 14))
private noncomputable def fr944:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr945:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 6)) (.k 4))
private noncomputable def fr946:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 11)) (.v 20)) (.v 12)) (.v 13)) (.v 22))
private noncomputable def fr947:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 8))
private noncomputable def fr948:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr949:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr950:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr951:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 11)) (.v 21))
private noncomputable def fr952:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 3))
private noncomputable def fr953:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 16)) (.v 22)) (.v 23))
private noncomputable def fr954:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 11)) (.mul 4 (.v 21))) (.v 23))
private noncomputable def fr955:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 11))
private noncomputable def fr956:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 16))) (.mul 3 (.v 10)))
private noncomputable def fr957:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 15)) (.v 16)) (.v 22))
private noncomputable def fr958:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 21))) (.v 9))
private noncomputable def fr959:FQ.R:=.le (.k 0) (.add (.v 1) (.v 12))
private noncomputable def fr960:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 6)) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr961:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 6)) (.v 7)) (.mul 5 (.v 8))) (.v 0)) (.v 1)) (.mul 2 (.v 9))) (.v 10)) (.mul 16 (.v 2))) (.mul 4 (.v 11))) (.v 12)) (.v 17)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr962:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 12)) (.mul 2 (.v 2))) (.v 4))
private noncomputable def fr963:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 6))) (.mul 28 (.v 13))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 14))) (.mul 87 (.v 2))) (.mul 9 (.v 15))) (.mul 8 (.v 20))) (.mul 4 (.v 16))) (.mul 2 (.v 8))) (.mul 21 (.v 19))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr964:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 17)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr965:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 17)) (.k 4))
private noncomputable def fr966:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 12)) (.mul 2 (.v 7))) (.mul 2 (.v 17))) (.mul 4 (.v 5)))
private noncomputable def fr967:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr968:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 6)) (.mul 5 (.v 13))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 14)) (.mul 16 (.v 2))) (.mul 4 (.v 15))) (.v 16)) (.v 8)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr969:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 14) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 15)))
private noncomputable def fr970:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 17))) (.mul 87 (.v 9))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr971:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 10)) (.mul 4 (.v 22))) (.v 8))
private noncomputable def fr972:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 12))) (.v 2))
private noncomputable def fr973:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 12)) (.mul 2 (.v 4)))
private noncomputable def fr974:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 22)))
private noncomputable def fr975:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 14)) (.mul 15 (.v 0))) (.mul 93 (.v 16))) (.mul 22 (.v 1))) (.mul 27 (.v 12))) (.mul 13 (.v 2))) (.mul 22 (.v 17))) (.mul 299 (.v 9))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 21)))
private noncomputable def fr976:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 7)) (.mul 2 (.v 8))) (.v 12)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr977:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 12))) (.v 13))
private noncomputable def fr978:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 17) (.mul 2 (.v 0))) (.mul 4 (.v 8))) (.mul 4 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr979:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 6))) (.mul 28 (.v 19))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 14))) (.mul 87 (.v 2))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 22))) (.mul 2 (.v 8))) (.mul 21 (.v 15))) (.mul 4 (.v 23))) (.k 0)
private noncomputable def fr980:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 12)) (.v 5))
private noncomputable def fr981:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 4))) (.v 13))
private noncomputable def fr982:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 2))) (.v 12))
private noncomputable def fr983:FQ.R:=.le (.k 0) (.sub (.sub (.v 22) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr984:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 12)) (.k 4))
private noncomputable def fr985:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 17)) (.v 6)) (.mul 5 (.v 19))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 14)) (.mul 16 (.v 2))) (.mul 4 (.v 20))) (.v 22)) (.v 8)) (.mul 2 (.add (.v 23) (.mul 2 (.v 21)))))
private noncomputable def fr986:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 17))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr987:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 21))) (.v 15))
private noncomputable def fr988:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 21)))
private noncomputable def fr989:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 20)))
private noncomputable def fr990:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr991:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 6))) (.mul 28 (.v 13))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 14))) (.mul 87 (.v 2))) (.mul 9 (.v 15))) (.mul 8 (.v 19))) (.mul 4 (.v 16))) (.mul 2 (.v 8))) (.mul 21 (.v 20))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr992:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 20))
private noncomputable def fr993:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 6)) (.mul 5 (.v 13))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 14)) (.mul 16 (.v 2))) (.mul 4 (.v 15))) (.v 16)) (.v 8)) (.mul 2 (.add (.v 21) (.mul 2 (.v 19)))))
private noncomputable def fr994:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 12)) (.mul 15 (.v 6))) (.mul 93 (.v 13))) (.mul 22 (.v 0))) (.mul 27 (.v 1))) (.mul 13 (.v 7))) (.mul 22 (.v 14))) (.mul 299 (.v 2))) (.mul 48 (.v 15))) (.mul 48 (.v 19))) (.mul 5 (.v 16))) (.mul 8 (.v 8))) (.v 17)) (.mul 24 (.v 21)))
private noncomputable def fr995:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.mul 2 (.v 5))) (.v 20))
private noncomputable def fr996:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 7))
private noncomputable def fr997:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 0) (.v 9)) (.mul 2 (.v 10))) (.v 11)) (.mul 2 (.v 12))) (.v 7))
private noncomputable def fr998:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 11))) (.v 13))
private noncomputable def fr999:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 14)) (.mul 4 (.v 2))) (.mul 3 (.v 4)))
private noncomputable def fr1000:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 0))) (.mul 4 (.v 10))) (.mul 4 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr1001:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 14))) (.mul 28 (.v 18))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 19))) (.mul 87 (.v 2))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 10))) (.mul 21 (.v 15))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1002:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 11)) (.v 5))
private noncomputable def fr1003:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 22)) (.v 12)) (.v 17)) (.v 6)) (.v 23))
private noncomputable def fr1004:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 22)) (.v 12)) (.v 23)) (.v 24))
private noncomputable def fr1005:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 9)) (.v 11)) (.mul 4 (.v 5))) (.v 24))
private noncomputable def fr1006:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 2))) (.v 11))
private noncomputable def fr1007:FQ.R:=.le (.k 0) (.sub (.sub (.v 10) (.v 11)) (.k 4))
private noncomputable def fr1008:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 9)) (.v 20)) (.v 10)) (.v 12)) (.v 23))
private noncomputable def fr1009:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.mul 2 (.v 5))) (.v 21))
private noncomputable def fr1010:FQ.R:=.le (.k 0) (.sub (.k 4) (.sub (.v 8) (.v 13)))
private noncomputable def fr1011:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 21)) (.v 9)) (.v 24))
private noncomputable def fr1012:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 9)) (.v 24))
private noncomputable def fr1013:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1014:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 19)) (.v 4)) (.v 20)) (.v 21))
private noncomputable def fr1015:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 22))
private noncomputable def fr1016:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 15))) (.v 2))
private noncomputable def fr1017:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 16))
private noncomputable def fr1018:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 12))) (.v 21))
private noncomputable def fr1019:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr1020:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 13) (.mul 2 (.v 10))) (.v 23)) (.v 16)) (.v 22)) (.v 10)) (.k 2))
private noncomputable def fr1021:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 8)) (.k 4))
private noncomputable def fr1022:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 13)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr1023:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1024:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 20)) (.mul 4 (.v 21))) (.v 9))
private noncomputable def fr1025:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 13))) (.v 2))
private noncomputable def fr1026:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 11))
private noncomputable def fr1027:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 21)) (.v 11)) (.v 20)) (.v 10)) (.k 2))
private noncomputable def fr1028:FQ.R:=.le (.k 0) (.sub (.k 4) (.sub (.v 3) (.v 8)))
private noncomputable def fr1029:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 13)) (.mul 2 (.v 14))) (.v 18))
private noncomputable def fr1030:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 15)) (.mul 15 (.v 0))) (.mul 93 (.v 16))) (.mul 22 (.v 1))) (.mul 27 (.v 13))) (.mul 13 (.v 2))) (.mul 22 (.v 11))) (.mul 299 (.v 10))) (.mul 48 (.v 7))) (.mul 48 (.v 17))) (.mul 5 (.v 18))) (.mul 8 (.v 3))) (.v 8)) (.mul 24 (.v 19)))
private noncomputable def fr1031:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 14)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr1032:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 14))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1033:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 8)) (.v 13))
private noncomputable def fr1034:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 14))) (.v 2))
private noncomputable def fr1035:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr1036:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 23)) (.v 11)) (.v 22)) (.v 10)) (.k 2))
private noncomputable def fr1037:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 23))
private noncomputable def fr1038:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 14)) (.mul 2 (.v 13))) (.v 18))
private noncomputable def fr1039:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 0)) (.mul 2 (.v 7))) (.v 2)) (.v 17))
private noncomputable def fr1040:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 18)) (.mul 5 (.v 6))) (.mul 28 (.v 19))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 15))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 8))) (.mul 21 (.v 16))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1041:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 22)) (.v 9)) (.v 23)) (.v 24))
private noncomputable def fr1042:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 13)) (.mul 4 (.v 5))) (.v 24))
private noncomputable def fr1043:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 18) (.mul 2 (.v 2))) (.v 4)) (.v 15)) (.v 3)) (.v 2)) (.k 2))
private noncomputable def fr1044:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 20)) (.v 9)) (.v 23))
private noncomputable def fr1045:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 9)) (.v 23))
private noncomputable def fr1046:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.mul 2 (.v 5))) (.v 19))
private noncomputable def fr1047:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 13)) (.k 8))
private noncomputable def fr1048:FQ.R:=.le (.k 0) (.sub (.sub (.v 10) (.v 11)) (.k 8))
private noncomputable def fr1049:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 19)) (.mul 5 (.v 6))) (.mul 28 (.v 20))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 21))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 14))) (.mul 4 (.v 22))) (.mul 2 (.v 8))) (.mul 21 (.v 18))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1050:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 19) (.mul 2 (.v 2))) (.v 4)) (.v 21)) (.v 3)) (.v 2)) (.k 2))
private noncomputable def fr1051:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 19)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr1052:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.mul 2 (.v 5))) (.v 22))
private noncomputable def fr1053:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 10))) (.mul 87 (.v 16))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1054:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 16)) (.v 22)) (.mul 4 (.v 23))) (.v 9))
private noncomputable def fr1055:FQ.R:=.le (.k 0) (.add (.add (.v 13) (.mul 3 (.v 16))) (.v 8))
private noncomputable def fr1056:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 13) (.mul 2 (.v 16))) (.v 23)) (.v 10)) (.v 22)) (.v 16)) (.k 2))
private noncomputable def fr1057:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 8)) (.k 8))
private noncomputable def fr1058:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 13)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 12)))
private noncomputable def fr1059:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 4))
private noncomputable def fr1060:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 20)) (.mul 5 (.v 6))) (.mul 28 (.v 21))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 18))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 14))) (.mul 4 (.v 22))) (.mul 2 (.v 8))) (.mul 21 (.v 19))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1061:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 16)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr1062:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 15)) (.v 9)) (.v 16)) (.v 23))
private noncomputable def fr1063:FQ.R:=.le (.k 0) (.sub (.add (.v 14) (.v 9)) (.v 24))
private noncomputable def fr1064:FQ.R:=.le (.k 0) (.add (.add (.v 19) (.mul 3 (.v 2))) (.v 13))
private noncomputable def fr1065:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 19) (.mul 2 (.v 2))) (.v 4)) (.v 21)) (.v 3)) (.v 2)))
private noncomputable def fr1066:FQ.R:=.le (.k 0) (.sub (.k 8) (.sub (.v 8) (.v 13)))
private noncomputable def fr1067:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 13)) (.k 12))
private noncomputable def fr1068:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 22)) (.v 10)) (.v 23))
private noncomputable def fr1069:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 13)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 12)))
private noncomputable def fr1070:FQ.R:=.le (.k 0) (.neg (.v 23))
private noncomputable def fr1071:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 14)) (.k 8))
private noncomputable def fr1072:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 18)))
private noncomputable def fr1073:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 9)) (.mul 2 (.v 18))) (.v 13))
private noncomputable def fr1074:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 16))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1075:FQ.R:=.le (.k 0) (.sub (.k 12) (.sub (.v 3) (.v 8)))
private noncomputable def fr1076:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 17)) (.v 19)) (.v 4))
private noncomputable def fr1077:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 14)) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 4 (.v 13)))
private noncomputable def fr1078:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 13)) (.k 16))
private noncomputable def fr1079:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 20) (.mul 2 (.v 2))) (.v 4)) (.v 18)) (.v 3)) (.v 2)) (.k 2))
private noncomputable def fr1080:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 20)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr1081:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1082:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 22)) (.mul 4 (.v 23))) (.v 15))
private noncomputable def fr1083:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr1084:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 23)) (.v 10)) (.v 22)) (.v 11)) (.k 2))
private noncomputable def fr1085:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 23))
private noncomputable def fr1086:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 14)) (.k 16))
private noncomputable def fr1087:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 14))) (.mul 4 (.v 17)))
private noncomputable def fr1088:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.mul 2 (.v 15)))
private noncomputable def fr1089:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 8)) (.k 16))
private noncomputable def fr1090:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 16)) (.mul 2 (.v 7))) (.mul 2 (.v 13))) (.mul 4 (.v 5)))
private noncomputable def fr1091:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 6))) (.mul 28 (.v 16))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 17))) (.mul 87 (.v 2))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 8))) (.mul 21 (.v 14))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1092:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 12)) (.v 5))
private noncomputable def fr1093:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 7)) (.v 12)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr1094:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 2))) (.v 12))
private noncomputable def fr1095:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 15)) (.mul 15 (.v 6))) (.mul 93 (.v 16))) (.mul 22 (.v 0))) (.mul 27 (.v 1))) (.mul 13 (.v 7))) (.mul 22 (.v 17))) (.mul 299 (.v 2))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 8))) (.v 12)) (.mul 24 (.v 21)))
private noncomputable def fr1096:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 6))) (.mul 28 (.v 17))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 15))) (.mul 87 (.v 2))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 8))) (.mul 21 (.v 16))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1097:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 12)) (.v 6)) (.mul 5 (.v 17))) (.v 0)) (.v 1)) (.mul 2 (.v 7))) (.v 15)) (.mul 16 (.v 2))) (.mul 4 (.v 18))) (.v 20)) (.v 8)) (.mul 2 (.add (.v 21) (.mul 2 (.v 19)))))
private noncomputable def fr1098:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 12)) (.mul 15 (.v 6))) (.mul 93 (.v 17))) (.mul 22 (.v 0))) (.mul 27 (.v 1))) (.mul 13 (.v 7))) (.mul 22 (.v 15))) (.mul 299 (.v 2))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 8))) (.v 13)) (.mul 24 (.v 21)))
private noncomputable def fr1099:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 13)) (.mul 5 (.v 1))) (.mul 28 (.v 14))) (.mul 6 (.v 2))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 9))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 4))) (.mul 21 (.v 11))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1100:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 10)) (.mul 4 (.v 21))) (.v 8))
private noncomputable def fr1101:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 13)) (.v 2)) (.v 16)) (.mul 2 (.v 9)))
private noncomputable def fr1102:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.mul 2 (.v 9))) (.k 2))
private noncomputable def fr1103:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 3)) (.mul 4 (.v 0))) (.mul 3 (.v 21)))
private noncomputable def fr1104:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 0))
private noncomputable def fr1105:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 13)) (.mul 2 (.v 3))) (.mul 2 (.v 18))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 22)))
private noncomputable def fr1106:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 19))
private noncomputable def fr1107:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.v 14))
private noncomputable def fr1108:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 17))) (.mul 4 (.v 10))) (.mul 2 (.v 18))) (.mul 21 (.v 15))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1109:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 16))
private noncomputable def fr1110:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 11)) (.k 4))
private noncomputable def fr1111:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 17)) (.v 19)) (.v 0))
private noncomputable def fr1112:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 6))) (.mul 2 (.v 17))) (.mul 2 (.v 18))) (.mul 2 (.v 0))) (.mul 2 (.v 20)))
private noncomputable def fr1113:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 3))) (.mul 3 (.v 9)))
private noncomputable def fr1114:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 11)) (.mul 5 (.v 8))) (.mul 28 (.v 12))) (.mul 6 (.v 7))) (.mul 12 (.v 5))) (.mul 6 (.v 13))) (.mul 87 (.v 3))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 6))) (.mul 2 (.v 16))) (.mul 21 (.v 10))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1115:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 1)) (.v 18))
private noncomputable def fr1116:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr1117:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 9))) (.v 2))
private noncomputable def fr1118:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 5))) (.v 21))
private noncomputable def fr1119:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 11)) (.v 7)) (.v 13)) (.mul 2 (.v 3)))
private noncomputable def fr1120:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 7)) (.v 21)) (.v 1)) (.mul 4 (.v 18))) (.v 20))
private noncomputable def fr1121:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr1122:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 21)) (.mul 4 (.v 0))) (.mul 3 (.v 9)))
private noncomputable def fr1123:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 21)) (.v 15)) (.v 16)) (.v 0)) (.v 19))
private noncomputable def fr1124:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 0))) (.v 1))
private noncomputable def fr1125:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 2))) (.mul 3 (.v 8)))
private noncomputable def fr1126:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 6))) (.v 11)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr1127:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 15) (.mul 2 (.v 6))) (.mul 4 (.v 12))) (.mul 4 (.v 9))) (.mul 2 (.v 16)))
private noncomputable def fr1128:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 7))) (.mul 28 (.v 17))) (.mul 6 (.v 6))) (.mul 12 (.v 4))) (.mul 6 (.v 18))) (.mul 87 (.v 2))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 5))) (.mul 2 (.v 12))) (.mul 21 (.v 9))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1129:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 0)) (.v 10))
private noncomputable def fr1130:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 8))) (.v 1))
private noncomputable def fr1131:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 15)) (.v 6)) (.v 18)) (.mul 2 (.v 2)))
private noncomputable def fr1132:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr1133:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.mul 2 (.v 4)))
private noncomputable def fr1134:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 13))) (.mul 3 (.v 8)))
private noncomputable def fr1135:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 0)) (.k 4))
private noncomputable def fr1136:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 6)) (.v 11)) (.v 20)) (.v 12)) (.v 13)) (.v 22))
private noncomputable def fr1137:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 2))) (.mul 28 (.v 3))) (.mul 6 (.v 4))) (.mul 12 (.v 5))) (.mul 6 (.v 7))) (.mul 87 (.v 8))) (.mul 9 (.v 9))) (.mul 8 (.v 16))) (.mul 4 (.v 10))) (.mul 2 (.v 17))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1138:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 3)) (.v 11)) (.v 15))
private noncomputable def fr1139:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 18)) (.v 0)) (.v 19)) (.v 20))
private noncomputable def fr1140:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 13)) (.mul 4 (.v 21))) (.v 12))
private noncomputable def fr1141:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 4)) (.v 6)) (.v 11)) (.mul 4 (.v 15))) (.v 20))
private noncomputable def fr1142:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 6)) (.mul 4 (.v 0))) (.mul 3 (.v 21)))
private noncomputable def fr1143:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 4)) (.v 6)) (.v 16)) (.v 17)) (.v 0)) (.v 19))
private noncomputable def fr1144:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 5)) (.v 6))
private noncomputable def fr1145:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.k 1) (.v 10)) (.v 11)) (.v 12)) (.v 13))
private noncomputable def fr1146:FQ.R:=.le (.k 0) (.add (.neg (.v 7)) (.v 16))
private noncomputable def fr1147:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 17)))
private noncomputable def fr1148:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 10))) (.mul 4 (.v 9))) (.mul 2 (.v 20))) (.mul 21 (.v 18))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fr1149:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 19))
private noncomputable def fr1150:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 17))
private noncomputable def fr1151:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 16)) (.mul 4 (.v 17))) (.v 15))
private noncomputable def fr1152:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 14)) (.k 4))
private noncomputable def fr1153:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 10)) (.v 20)) (.v 12)) (.v 13))
private noncomputable def fr1154:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.v 14)) (.v 3)) (.v 4)) (.v 0)) (.mul 2 (.v 13)))
private noncomputable def fr1155:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 1))) (.mul 28 (.v 16))) (.mul 6 (.v 2))) (.mul 12 (.v 14))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 4))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1156:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 21))) (.v 8))
private noncomputable def fr1157:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 14))) (.v 3))
private noncomputable def fr1158:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 9))
private noncomputable def fr1159:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.v 2)) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def fr1160:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr1161:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 15)) (.mul 2 (.v 3))) (.mul 2 (.v 18))) (.mul 2 (.v 4))) (.mul 2 (.v 0))) (.mul 2 (.v 22)))
private noncomputable def fr1162:FQ.R:=.le (.k 0) (.add (.neg (.v 14)) (.v 19))
private noncomputable def fr1163:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 2))) (.mul 3 (.v 4)))
private noncomputable def fr1164:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 0))) (.v 10)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr1165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 14) (.mul 2 (.v 0))) (.mul 4 (.v 11))) (.mul 4 (.v 9))) (.mul 2 (.v 15)))
private noncomputable def fr1166:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 8))) (.mul 28 (.v 16))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 17))) (.mul 87 (.v 2))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 11))) (.mul 21 (.v 9))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1167:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 6)) (.v 5))
private noncomputable def fr1168:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 12)) (.v 15)) (.v 13)) (.v 22))
private noncomputable def fr1169:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 2))) (.v 6))
private noncomputable def fr1170:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 2 (.v 1)))
private noncomputable def fr1171:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 1)) (.mul 2 (.v 12)))
private noncomputable def fr1172:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 10)) (.mul 4 (.v 12))) (.mul 3 (.v 4)))
private noncomputable def fr1173:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.v 6)) (.k 4))
private noncomputable def fr1174:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 12))
private noncomputable def fr1175:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 14)) (.mul 2 (.v 10))) (.mul 2 (.v 19))) (.mul 2 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 23)))
private noncomputable def fr1176:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 10)) (.v 19)) (.v 11)) (.v 12)) (.v 22))
private noncomputable def fr1177:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr1178:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1179:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 14))
private noncomputable def fr1180:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 16)) (.v 21)) (.v 22))
private noncomputable def fr1181:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 12)) (.mul 4 (.v 23))) (.v 11))
private noncomputable def fr1182:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr1183:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr1184:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 16))) (.mul 3 (.v 23)))
private noncomputable def fr1185:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 10)) (.k 4))
private noncomputable def fr1186:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 15)) (.v 16)) (.v 21))
private noncomputable def fr1187:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 14))) (.v 9))
private noncomputable def fr1188:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 1)))
private noncomputable def fr1189:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 1)) (.mul 2 (.v 19)))
private noncomputable def fr1190:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 19))) (.mul 3 (.v 4)))
private noncomputable def fr1191:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 18)) (.v 19))
private noncomputable def fr1192:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 6)) (.mul 2 (.v 9))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 19))) (.mul 2 (.v 22)))
private noncomputable def fr1193:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr1194:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 0))) (.v 9)) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1195:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 6) (.mul 2 (.v 0))) (.mul 4 (.v 16))) (.mul 4 (.v 15))) (.mul 2 (.v 19)))
private noncomputable def fr1196:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 6)) (.mul 5 (.v 7))) (.mul 28 (.v 8))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 10))) (.mul 87 (.v 2))) (.mul 9 (.v 11))) (.mul 8 (.v 20))) (.mul 4 (.v 12))) (.mul 2 (.v 16))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1197:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 17)) (.v 22)) (.v 23))
private noncomputable def fr1198:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 24))
private noncomputable def fr1199:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 9)) (.v 13)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr1200:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 18))
private noncomputable def fr1201:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 17))) (.mul 3 (.v 4)))
private noncomputable def fr1202:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 13)) (.k 4))
private noncomputable def fr1203:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 17))
private noncomputable def fr1204:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 6)) (.mul 2 (.v 9))) (.mul 2 (.v 20))) (.mul 2 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 24)))
private noncomputable def fr1205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 0)) (.v 9)) (.v 20)) (.v 16)) (.v 17)) (.v 22))
private noncomputable def fr1206:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 9))
private noncomputable def fr1207:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 7))) (.mul 2 (.v 21))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 23)))
private noncomputable def fr1208:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 19)) (.v 0)) (.v 21)) (.mul 2 (.v 2)))
private noncomputable def fr1209:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 17)) (.v 0)) (.v 15)) (.mul 2 (.v 2)))
private noncomputable def fr1210:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 17)) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 22)))
private noncomputable def fr1211:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 6))) (.mul 28 (.v 18))) (.mul 6 (.v 0))) (.mul 12 (.v 1))) (.mul 6 (.v 19))) (.mul 87 (.v 2))) (.mul 9 (.v 12))) (.mul 8 (.v 20))) (.mul 4 (.v 15))) (.mul 2 (.v 8))) (.mul 21 (.v 16))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1212:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 17)) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 22)))
private noncomputable def fr1213:FQ.R:=.le (.k 0) (.sub (.sub (.v 23) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr1214:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 20)) (.mul 2 (.v 7))) (.mul 2 (.v 14))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 23)))
private noncomputable def fr1215:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.neg (.k 2)) (.v 18)) (.v 0)) (.v 15)) (.mul 2 (.v 2)))
private noncomputable def fr1216:FQ.R:=.le (.k 0) (.sub (.sub (.v 21) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr1217:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 20)) (.v 22)) (.v 9))
private noncomputable def fr1218:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 18)) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 23)))
private noncomputable def fr1219:FQ.R:=.le (.k 0) (.sub (.v 21) (.v 4))
private noncomputable def fr1220:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 7)) (.v 8)) (.v 9))
private noncomputable def fr1221:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 15)) (.mul 2 (.v 21))) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 9))) (.mul 2 (.v 20)))
private noncomputable def fr1222:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.mul 2 (.v 1)))
private noncomputable def fr1223:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 11)) (.mul 4 (.v 13))) (.mul 3 (.v 4)))
private noncomputable def fr1224:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 13))
private noncomputable def fr1225:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 15)) (.mul 2 (.v 11))) (.mul 2 (.v 20))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 23)))
private noncomputable def fr1226:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 8))
private noncomputable def fr1227:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 16))) (.mul 2 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 16))) (.mul 4 (.v 14))) (.mul 2 (.v 19)))
private noncomputable def fr1229:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1230:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 11)) (.mul 4 (.v 15))) (.v 23))
private noncomputable def fr1231:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 17))) (.mul 3 (.v 10)))
private noncomputable def fr1232:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 11)) (.k 4))
private noncomputable def fr1233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 20)) (.v 16)) (.v 17)) (.v 22))
private noncomputable def fr1234:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 15))) (.v 9))
private noncomputable def fr1235:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 22)))
private noncomputable def fr1236:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 18)) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 22)))
private noncomputable def fr1237:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.sub (.v 5) (.v 7)) (.mul 2 (.v 13))) (.v 14)) (.mul 2 (.v 15))) (.v 1))
private noncomputable def fr1238:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 14))) (.v 16))
private noncomputable def fr1239:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 17))
private noncomputable def fr1240:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 0)))
private noncomputable def fr1241:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 13))) (.mul 4 (.v 19))) (.mul 2 (.v 20)))
private noncomputable def fr1242:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 21))) (.mul 4 (.v 11))) (.mul 2 (.v 13))) (.mul 21 (.v 19))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1243:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 14)) (.v 18))
private noncomputable def fr1244:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 17)) (.mul 4 (.v 12))) (.v 16))
private noncomputable def fr1245:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 8))
private noncomputable def fr1246:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 14))
private noncomputable def fr1247:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.mul 2 (.v 6))) (.k 1))
private noncomputable def fr1248:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 14)) (.k 4))
private noncomputable def fr1249:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 15))
private noncomputable def fr1250:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 21))) (.mul 2 (.v 13))) (.mul 2 (.v 15))) (.mul 2 (.v 23)))
private noncomputable def fr1251:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 25))
private noncomputable def fr1252:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 12)) (.mul 2 (.v 7))) (.mul 2 (.v 21))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 25)))
private noncomputable def fr1253:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 21)) (.v 12)) (.v 22)) (.v 23))
private noncomputable def fr1254:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 0)) (.v 10)) (.v 6)) (.mul 4 (.v 5))) (.v 23))
private noncomputable def fr1255:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 14)) (.mul 15 (.v 8))) (.mul 93 (.v 16))) (.mul 22 (.v 0))) (.mul 27 (.v 1))) (.mul 13 (.v 10))) (.mul 22 (.v 17))) (.mul 299 (.v 2))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 11))) (.v 6)) (.mul 24 (.v 21)))
private noncomputable def fr1256:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 1)) (.mul 2 (.v 5))) (.v 16))
private noncomputable def fr1257:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 15) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 12))) (.mul 2 (.v 16)))
private noncomputable def fr1258:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 10))) (.mul 87 (.v 9))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1259:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 7)) (.v 14))
private noncomputable def fr1260:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 9)) (.v 11)) (.mul 4 (.v 22))) (.v 8))
private noncomputable def fr1261:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr1262:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 13)) (.mul 2 (.v 4)))
private noncomputable def fr1263:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 15)) (.mul 15 (.v 0))) (.mul 93 (.v 17))) (.mul 22 (.v 1))) (.mul 27 (.v 13))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 9))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 3))) (.v 7)) (.mul 24 (.v 21)))
private noncomputable def fr1264:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 11))) (.mul 3 (.v 12)))
private noncomputable def fr1265:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 14))
private noncomputable def fr1266:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 15)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 16)))
private noncomputable def fr1267:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 7))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1268:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 8)) (.v 16))
private noncomputable def fr1269:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 21)) (.v 4)) (.v 22)) (.v 23))
private noncomputable def fr1270:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 24)) (.mul 4 (.v 12))) (.v 9))
private noncomputable def fr1271:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 16))) (.v 23))
private noncomputable def fr1272:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 11))) (.v 8))
private noncomputable def fr1273:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 24)) (.v 11)) (.v 12))
private noncomputable def fr1274:FQ.R:=.le (.k 0) (.neg (.v 24))
private noncomputable def fr1275:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 12)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1276:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 4))
private noncomputable def fr1277:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 17)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 25)))
private noncomputable def fr1278:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 19)) (.v 3)) (.v 4)) (.v 22))
private noncomputable def fr1279:FQ.R:=.le (.k 0) (.add (.neg (.v 15)) (.v 20))
private noncomputable def fr1280:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 12)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr1281:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 16) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr1282:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 19))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 20))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1283:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 8)) (.v 15))
private noncomputable def fr1284:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 4)) (.v 17)) (.v 5)) (.v 22))
private noncomputable def fr1285:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 23))) (.v 9))
private noncomputable def fr1286:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 19))
private noncomputable def fr1287:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr1288:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 23)) (.v 10)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1289:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 17))
private noncomputable def fr1290:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 20)) (.mul 4 (.v 12))) (.v 11))
private noncomputable def fr1291:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 21))
private noncomputable def fr1292:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 16)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr1293:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12)) (.v 6)) (.v 20)) (.v 7)) (.k 2))
private noncomputable def fr1294:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 14))
private noncomputable def fr1295:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 2 (.v 14))) (.mul 2 (.v 21)))
private noncomputable def fr1296:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 18)) (.v 15))
private noncomputable def fr1297:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 14)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr1298:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 11)) (.v 6)) (.v 10)) (.v 7)))
private noncomputable def fr1299:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr1300:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 13))) (.v 11)) (.v 7)) (.v 3)) (.mul 2 (.v 14)))
private noncomputable def fr1301:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 12))
private noncomputable def fr1302:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 13)) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr1303:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 11))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1304:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 13)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr1305:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 19)) (.v 6)) (.v 10)) (.v 7)))
private noncomputable def fr1306:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr1307:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 14))) (.v 19)) (.v 7)) (.v 3)) (.mul 2 (.v 13)))
private noncomputable def fr1308:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def fr1309:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 8))) (.v 3))
private noncomputable def fr1310:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 7))) (.v 2)) (.v 10))
private noncomputable def fr1311:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 11)) (.v 7)) (.v 12)) (.v 8)) (.mul 2 (.v 13)))
private noncomputable def fr1312:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 1)) (.mul 5 (.v 5))) (.mul 28 (.v 14))) (.mul 6 (.v 9))) (.mul 12 (.v 11))) (.mul 6 (.v 15))) (.mul 87 (.v 2))) (.mul 9 (.v 0))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 12))) (.mul 21 (.v 6))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1313:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 19)) (.v 13))
private noncomputable def fr1314:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.mul 3 (.v 2))) (.v 19))
private noncomputable def fr1315:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 1) (.mul 2 (.v 2))) (.v 3)) (.v 15)) (.v 4)) (.v 2)))
private noncomputable def fr1316:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 8))) (.v 3)) (.v 2)) (.v 9)) (.mul 2 (.v 12)))
private noncomputable def fr1317:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 18)) (.v 8))
private noncomputable def fr1318:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 1)) (.mul 2 (.v 7))) (.mul 2 (.v 16))) (.mul 2 (.v 12))) (.mul 2 (.v 8))) (.mul 2 (.v 20)))
private noncomputable def fr1319:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 11)) (.mul 2 (.v 13))) (.v 17))
private noncomputable def fr1320:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 7))
private noncomputable def fr1321:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 19))) (.mul 87 (.v 10))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1322:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 4)) (.v 17)) (.v 5)) (.v 23))
private noncomputable def fr1323:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 7))) (.v 9))
private noncomputable def fr1324:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 7)) (.v 10)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1325:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 21)) (.v 3)) (.v 4)) (.v 23))
private noncomputable def fr1326:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 10))
private noncomputable def fr1327:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 15))) (.v 10))
private noncomputable def fr1328:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 11)) (.v 18))
private noncomputable def fr1329:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr1330:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 15))) (.v 10)) (.v 7)) (.v 3)) (.mul 2 (.v 17)))
private noncomputable def fr1331:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 19)) (.v 20)) (.v 15))
private noncomputable def fr1332:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 2 (.v 15))) (.mul 2 (.v 21)))
private noncomputable def fr1333:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 14)) (.v 19))
private noncomputable def fr1334:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 16)) (.mul 4 (.v 24))) (.v 15))
private noncomputable def fr1335:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 24)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1336:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 14)) (.k 4))
private noncomputable def fr1337:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 4))
private noncomputable def fr1338:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 20))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 25)))
private noncomputable def fr1339:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 1)) (.mul 4 (.v 7))) (.mul 3 (.v 13)))
private noncomputable def fr1340:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 17)) (.mul 2 (.v 18)))
private noncomputable def fr1341:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1342:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 12)) (.mul 4 (.v 13))) (.v 11))
private noncomputable def fr1343:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 4))
private noncomputable def fr1344:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 16)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr1345:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 17))) (.v 13)) (.v 7)) (.v 3)) (.mul 2 (.v 16)))
private noncomputable def fr1346:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 13))
private noncomputable def fr1347:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 14)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr1348:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 14))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1349:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 8)) (.v 15))
private noncomputable def fr1350:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 23)) (.mul 4 (.v 24))) (.v 9))
private noncomputable def fr1351:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 8)) (.mul 4 (.v 15))) (.v 22))
private noncomputable def fr1352:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 23)) (.v 10)) (.v 24))
private noncomputable def fr1353:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 24)) (.v 10)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1354:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 14)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr1355:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.mul 2 (.v 12))) (.k 1))
private noncomputable def fr1356:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 13)) (.mul 2 (.v 17)))
private noncomputable def fr1357:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 12))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1358:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 20)) (.mul 4 (.v 14))) (.v 11))
private noncomputable def fr1359:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 14)) (.v 6)) (.v 20)) (.v 7)) (.k 2))
private noncomputable def fr1360:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 13))) (.v 14)) (.v 7)) (.v 3)) (.mul 2 (.v 16)))
private noncomputable def fr1361:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 13))
private noncomputable def fr1362:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 21)))
private noncomputable def fr1363:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 15))) (.v 13))
private noncomputable def fr1364:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 13)) (.v 6)) (.v 12)) (.v 7)))
private noncomputable def fr1365:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 15))) (.v 13)) (.v 7)) (.v 3)) (.mul 2 (.v 17)))
private noncomputable def fr1366:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 18)))
private noncomputable def fr1367:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.v 5))
private noncomputable def fr1368:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 6)) (.mul 4 (.v 4))) (.mul 3 (.v 7)))
private noncomputable def fr1369:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 10))) (.v 7))
private noncomputable def fr1370:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 11)) (.mul 2 (.v 9))) (.v 4)) (.v 12))
private noncomputable def fr1371:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 11) (.v 13)) (.v 9)) (.v 14)) (.v 10)) (.mul 2 (.v 15)))
private noncomputable def fr1372:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 16)) (.mul 5 (.v 6))) (.mul 28 (.v 17))) (.mul 6 (.v 11))) (.mul 12 (.v 13))) (.mul 6 (.v 3))) (.mul 87 (.v 4))) (.mul 9 (.v 0))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 14))) (.mul 21 (.v 8))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1373:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 1)) (.v 15))
private noncomputable def fr1374:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 4)) (.v 5)) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr1375:FQ.R:=.le (.k 0) (.add (.add (.v 16) (.mul 3 (.v 4))) (.v 1))
private noncomputable def fr1376:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.mul 2 (.v 13))) (.k 1))
private noncomputable def fr1377:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 10))) (.v 7)) (.v 4)) (.v 11)) (.mul 2 (.v 14)))
private noncomputable def fr1378:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 10))
private noncomputable def fr1379:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 18))) (.mul 2 (.v 14))) (.mul 2 (.v 10))) (.mul 2 (.v 21)))
private noncomputable def fr1380:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 13)) (.mul 2 (.v 15))) (.v 19))
private noncomputable def fr1381:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.v 15))
private noncomputable def fr1382:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 17)) (.v 14)) (.mul 2 (.v 18)))
private noncomputable def fr1383:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1384:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 19) (.v 20)) (.v 14)) (.v 21))
private noncomputable def fr1385:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 12)) (.mul 4 (.v 15))) (.v 11))
private noncomputable def fr1386:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 14)))
private noncomputable def fr1387:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 14))) (.v 15)) (.v 7)) (.v 3)) (.mul 2 (.v 17)))
private noncomputable def fr1388:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 19))) (.mul 2 (.v 17))) (.mul 2 (.v 14))) (.mul 2 (.v 21)))
private noncomputable def fr1389:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 17)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr1390:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 14) (.v 16)) (.v 18)) (.v 19)) (.v 20))
private noncomputable def fr1391:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 21)) (.mul 4 (.v 22))) (.v 11))
private noncomputable def fr1392:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 17))) (.v 20))
private noncomputable def fr1393:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 3) (.v 21)) (.v 7)) (.v 22))
private noncomputable def fr1394:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 18))) (.v 22)) (.v 7)) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr1395:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 14)) (.v 15)) (.v 18)) (.v 19))
private noncomputable def fr1396:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 12) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 11))) (.mul 2 (.v 13)))
private noncomputable def fr1397:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 12)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 9))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 3))) (.mul 21 (.v 11))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1398:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 7)) (.v 21))
private noncomputable def fr1399:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 4)) (.v 13)) (.v 5)) (.v 22))
private noncomputable def fr1400:FQ.R:=.le (.k 0) (.add (.add (.v 12) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr1401:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 15)) (.mul 2 (.v 4)))
private noncomputable def fr1402:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 23)) (.v 9)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1403:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 18)) (.v 3)) (.v 4)) (.v 22))
private noncomputable def fr1404:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 15)) (.mul 2 (.v 21))) (.v 19))
private noncomputable def fr1405:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 19)) (.mul 4 (.v 12))) (.v 11))
private noncomputable def fr1406:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 3 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr1407:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 12)) (.v 6)) (.v 19)) (.v 7)) (.k 2))
private noncomputable def fr1408:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 14))) (.v 12)) (.v 7)) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr1409:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 4) (.v 5)) (.v 6)) (.v 7)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr1410:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 10))) (.v 1))
private noncomputable def fr1411:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.v 5)) (.mul 2 (.v 8)))
private noncomputable def fr1412:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 6) (.mul 2 (.v 8))) (.v 10)) (.v 2)) (.v 4)) (.mul 2 (.v 7)))
private noncomputable def fr1413:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.v 0)) (.k 4))
private noncomputable def fr1414:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 9))) (.v 11))
private noncomputable def fr1415:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 17) (.v 18)) (.v 13)) (.v 19))
private noncomputable def fr1416:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 13))) (.v 14)) (.v 7)) (.v 3)) (.mul 2 (.v 15)))
private noncomputable def fr1417:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 17)) (.v 18)) (.v 13))
private noncomputable def fr1418:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 17))) (.mul 2 (.v 15))) (.mul 2 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr1419:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr1420:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 13)) (.v 19))
private noncomputable def fr1421:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 10)) (.v 6)) (.v 11)) (.v 7)))
private noncomputable def fr1422:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 13))) (.v 10)) (.v 7)) (.v 3)) (.mul 2 (.v 14)))
private noncomputable def fr1423:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 17)) (.v 13))
private noncomputable def fr1424:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 16))) (.mul 2 (.v 14))) (.mul 2 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr1425:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 23)) (.mul 4 (.v 24))) (.v 15))
private noncomputable def fr1426:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 23)) (.v 11)) (.v 24))
private noncomputable def fr1427:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 4)))
private noncomputable def fr1428:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 4)) (.v 15)) (.v 5)) (.v 22))
private noncomputable def fr1429:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 3))) (.mul 3 (.v 6)))
private noncomputable def fr1430:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 8)) (.mul 4 (.v 9))) (.v 6))
private noncomputable def fr1431:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 11)) (.v 8)) (.v 12)) (.v 9)) (.mul 2 (.v 13)))
private noncomputable def fr1432:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 5))) (.mul 28 (.v 15))) (.mul 6 (.v 10))) (.mul 12 (.v 11))) (.mul 6 (.v 4))) (.mul 87 (.v 3))) (.mul 9 (.v 0))) (.mul 8 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 12))) (.mul 21 (.v 7))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1433:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 1)) (.v 13))
private noncomputable def fr1434:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 18)) (.v 9)) (.v 19))
private noncomputable def fr1435:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 20)) (.mul 4 (.v 6))) (.v 2))
private noncomputable def fr1436:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 14) (.mul 2 (.v 3))) (.v 6)) (.v 4)) (.v 20)) (.v 3)) (.k 2))
private noncomputable def fr1437:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 11)) (.mul 2 (.v 9)))
private noncomputable def fr1438:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 9))) (.v 6)) (.v 3)) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def fr1439:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 16)) (.v 18)) (.v 9))
private noncomputable def fr1440:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 14) (.mul 2 (.v 8))) (.mul 2 (.v 16))) (.mul 2 (.v 12))) (.mul 2 (.v 9))) (.mul 2 (.v 19)))
private noncomputable def fr1441:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 14)) (.v 5)) (.mul 5 (.v 15))) (.v 10)) (.v 11)) (.mul 2 (.v 8))) (.v 4)) (.mul 16 (.v 3))) (.mul 4 (.v 0))) (.v 17)) (.v 12)) (.mul 2 (.add (.v 18) (.mul 2 (.v 16)))))
private noncomputable def fr1442:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 10)) (.mul 2 (.v 8))) (.v 3)) (.v 11))
private noncomputable def fr1443:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 12)) (.v 8)) (.v 13)) (.v 9)) (.mul 2 (.v 14)))
private noncomputable def fr1444:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 5))) (.mul 28 (.v 16))) (.mul 6 (.v 10))) (.mul 12 (.v 12))) (.mul 6 (.v 4))) (.mul 87 (.v 3))) (.mul 9 (.v 0))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 13))) (.mul 21 (.v 7))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1445:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 1)) (.v 14))
private noncomputable def fr1446:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 19)) (.v 9)) (.v 20)) (.v 21))
private noncomputable def fr1447:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 22)) (.mul 4 (.v 6))) (.v 2))
private noncomputable def fr1448:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 10)) (.v 8)) (.v 1)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr1449:FQ.R:=.le (.k 0) (.add (.add (.v 15) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr1450:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 3))) (.v 6)) (.v 4)) (.v 22)) (.v 3)) (.k 2))
private noncomputable def fr1451:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 12)) (.mul 2 (.v 9)))
private noncomputable def fr1452:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 9))) (.v 6)) (.v 3)) (.v 10)) (.mul 2 (.v 13)))
private noncomputable def fr1453:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 1)) (.k 4))
private noncomputable def fr1454:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 8)) (.v 17)) (.v 13)) (.v 9)) (.v 20))
private noncomputable def fr1455:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 12)) (.v 8))
private noncomputable def fr1456:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 18) (.v 19)) (.v 13)) (.v 20))
private noncomputable def fr1457:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 21)) (.mul 4 (.v 14))) (.v 11))
private noncomputable def fr1458:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 7))) (.v 14)) (.v 6)) (.v 21)) (.v 7)) (.k 2))
private noncomputable def fr1459:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 0) (.mul 2 (.v 5))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 20)))
private noncomputable def fr1460:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 17))) (.v 9))
private noncomputable def fr1461:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1462:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 17)) (.v 8)) (.v 14))
private noncomputable def fr1463:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 19)) (.v 21)) (.v 4)) (.v 16)) (.v 5)) (.v 22))
private noncomputable def fr1464:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 23)) (.mul 4 (.v 7))) (.v 9))
private noncomputable def fr1465:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 7)) (.v 11)) (.v 23)) (.v 10)) (.k 2))
private noncomputable def fr1466:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 1))) (.v 3))
private noncomputable def fr1467:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 4))
private noncomputable def fr1468:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 1))) (.mul 3 (.v 3)))
private noncomputable def fr1469:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 9) (.v 10)) (.v 7)) (.v 11)) (.v 8)) (.mul 2 (.v 12)))
private noncomputable def fr1470:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 5))) (.mul 28 (.v 13))) (.mul 6 (.v 9))) (.mul 12 (.v 10))) (.mul 6 (.v 14))) (.mul 87 (.v 1))) (.mul 9 (.v 0))) (.mul 8 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 11))) (.mul 21 (.v 6))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1471:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 18)) (.v 12))
private noncomputable def fr1472:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 17)) (.v 8)) (.v 19))
private noncomputable def fr1473:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 1))) (.v 18))
private noncomputable def fr1474:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 2) (.mul 2 (.v 1))) (.v 3)) (.v 14)) (.v 4)) (.v 1)))
private noncomputable def fr1475:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 10)) (.mul 2 (.v 8)))
private noncomputable def fr1476:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 8))) (.v 3)) (.v 1)) (.v 9)) (.mul 2 (.v 11)))
private noncomputable def fr1477:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 15)) (.v 17)) (.v 8))
private noncomputable def fr1478:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 2) (.mul 2 (.v 7))) (.mul 2 (.v 15))) (.mul 2 (.v 11))) (.mul 2 (.v 8))) (.mul 2 (.v 19)))
private noncomputable def fr1479:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 10)) (.mul 2 (.v 12))) (.v 16))
private noncomputable def fr1480:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 10)) (.v 7))
private noncomputable def fr1481:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 15)) (.mul 5 (.v 0))) (.mul 28 (.v 17))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 18))) (.mul 87 (.v 10))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 21))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1482:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 22)) (.v 4)) (.v 16)) (.v 5)) (.v 23))
private noncomputable def fr1483:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 18))
private noncomputable def fr1484:FQ.R:=.le (.k 0) (.sub (.sub (.v 21) (.v 13)) (.mul 2 (.v 4)))
private noncomputable def fr1485:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 20)) (.v 3)) (.v 4)) (.v 23))
private noncomputable def fr1486:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 1))) (.v 2))
private noncomputable def fr1487:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 3))
private noncomputable def fr1488:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.add (.add (.sub (.add (.v 0) (.mul 2 (.v 1))) (.v 2)) (.v 4)) (.v 3)) (.v 1)))
private noncomputable def fr1489:FQ.R:=.le (.k 0) (.add (.neg (.v 3)) (.v 5))
private noncomputable def fr1490:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 0))) (.v 7))
private noncomputable def fr1491:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 11)) (.v 9)) (.v 12)) (.v 0)) (.mul 2 (.v 13)))
private noncomputable def fr1492:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 6))) (.mul 28 (.v 15))) (.mul 6 (.v 10))) (.mul 12 (.v 11))) (.mul 6 (.v 4))) (.mul 87 (.v 3))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 12))) (.mul 21 (.v 8))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1493:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 5)) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr1494:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 10)) (.v 9)) (.v 1)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr1495:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 3))) (.v 1))
private noncomputable def fr1496:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr1497:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 0))) (.v 7)) (.v 3)) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def fr1498:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 1)) (.k 4))
private noncomputable def fr1499:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 9)) (.v 17)) (.v 12)) (.v 0)) (.v 20))
private noncomputable def fr1500:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 14)) (.mul 15 (.v 6))) (.mul 93 (.v 15))) (.mul 22 (.v 10))) (.mul 27 (.v 11))) (.mul 13 (.v 9))) (.mul 22 (.v 4))) (.mul 299 (.v 3))) (.mul 48 (.v 16))) (.mul 48 (.v 17))) (.mul 5 (.v 18))) (.mul 8 (.v 12))) (.v 1)) (.mul 24 (.v 19)))
private noncomputable def fr1501:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 9))
private noncomputable def fr1502:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 10))) (.mul 3 (.v 12)))
private noncomputable def fr1503:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 14))
private noncomputable def fr1504:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 15))) (.mul 6 (.v 11))) (.mul 87 (.v 10))) (.mul 9 (.v 7))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 3))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1505:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 24)) (.mul 4 (.v 12))) (.v 9))
private noncomputable def fr1506:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 10))) (.v 8))
private noncomputable def fr1507:FQ.R:=.le (.k 0) (.sub (.sub (.add (.v 1) (.v 24)) (.v 10)) (.v 12))
private noncomputable def fr1508:FQ.R:=.le (.k 0) (.sub (.sub (.v 20) (.v 15)) (.mul 2 (.v 16)))
private noncomputable def fr1509:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 12)) (.v 10)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1510:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 15)) (.v 2))
private noncomputable def fr1511:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 2)) (.v 3)) (.mul 4 (.v 5))) (.v 1))
private noncomputable def fr1512:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.v 6) (.v 4)))
private noncomputable def fr1513:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 0)) (.k 4))
private noncomputable def fr1514:FQ.R:=.le (.k 0) (.sub (.sub (.v 17) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr1515:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 8))
private noncomputable def fr1516:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.sub (.add (.v 17) (.mul 2 (.v 10))) (.v 12)) (.v 11)) (.v 24)) (.v 10)) (.k 2))
private noncomputable def fr1517:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def fr1518:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 3)) (.v 4)) (.mul 4 (.v 0))) (.v 2))
private noncomputable def fr1519:FQ.R:=.le (.k 0) (.sub (.k 0) (.add (.v 6) (.v 5)))
private noncomputable def fr1520:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 1)) (.k 4))
private noncomputable def fr1521:FQ.R:=.le (.k 0) (.add (.add (.k 1) (.mul 4 (.v 3))) (.v 4))
private noncomputable def fr1522:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr1523:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.v 6))
private noncomputable def fr1524:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 1))) (.mul 3 (.v 2)))
private noncomputable def fr1525:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 10))) (.v 2))
private noncomputable def fr1526:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 11)) (.mul 2 (.v 9))) (.v 1)) (.v 12))
private noncomputable def fr1527:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 7))) (.mul 28 (.v 16))) (.mul 6 (.v 11))) (.mul 12 (.v 13))) (.mul 6 (.v 5))) (.mul 87 (.v 1))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 14))) (.mul 21 (.v 8))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1528:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 3)) (.v 15))
private noncomputable def fr1529:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 1)) (.v 6)) (.mul 4 (.v 2))) (.v 4))
private noncomputable def fr1530:FQ.R:=.le (.k 0) (.sub (.sub (.v 19) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr1531:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 10))) (.v 2)) (.v 1)) (.v 11)) (.mul 2 (.v 14)))
private noncomputable def fr1532:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 7)) (.mul 5 (.v 16))) (.v 11)) (.v 13)) (.mul 2 (.v 9))) (.v 5)) (.mul 16 (.v 1))) (.mul 4 (.v 17))) (.v 19)) (.v 14)) (.mul 2 (.add (.v 20) (.mul 2 (.v 18)))))
private noncomputable def fr1533:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 20) (.v 21)) (.v 9)) (.v 22))
private noncomputable def fr1534:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr1535:FQ.R:=.le (.k 0) (.sub (.add (.v 8) (.v 5)) (.k 1))
private noncomputable def fr1536:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 9))) (.v 4)) (.v 2)) (.v 0)) (.mul 2 (.v 8)))
private noncomputable def fr1537:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.v 12) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 8))) (.mul 2 (.v 9))) (.mul 2 (.v 22)))
private noncomputable def fr1538:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 15))) (.mul 2 (.v 12))) (.mul 2 (.v 16)))
private noncomputable def fr1539:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 11))) (.mul 2 (.v 17)))
private noncomputable def fr1540:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 11))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1541:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 20)) (.v 13))
private noncomputable def fr1542:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 12)) (.v 17)) (.v 16)) (.v 21))
private noncomputable def fr1543:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 12)) (.v 21)) (.v 22))
private noncomputable def fr1544:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 20)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr1545:FQ.R:=.le (.k 0) (.add (.neg (.v 2)) (.k 0))
private noncomputable def fr1546:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 20)) (.k 4))
private noncomputable def fr1547:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 15)) (.v 12)) (.v 21))
private noncomputable def fr1548:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 19) (.mul 2 (.v 18)))))
private noncomputable def fr1549:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 16))
private noncomputable def fr1550:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 19))
private noncomputable def fr1551:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 16))) (.v 15))
private noncomputable def fr1552:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 14)) (.mul 4 (.v 18))) (.v 23))
private noncomputable def fr1553:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.k 2))
private noncomputable def fr1554:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 16)))
private noncomputable def fr1555:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr1556:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 22))) (.v 11))
private noncomputable def fr1557:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 18))) (.v 21))
private noncomputable def fr1558:FQ.R:=.le (.k 0) (.sub (.sub (.v 16) (.v 10)) (.k 4))
private noncomputable def fr1559:FQ.R:=.le (.k 0) (.sub (.v 17) (.k 1))
private noncomputable def fr1560:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def fr1561:FQ.R:=.le (.k 0) (.add (.neg (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr1562:FQ.R:=.le (.k 0) (.add (.k 1) (.v 1))
private noncomputable def fr1563:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fr1564:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 8)) (.mul 4 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr1565:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.mul 2 (.v 7))) (.v 10)) (.mul 4 (.v 11))) (.mul 2 (.v 12))) (.mul 2 (.v 13)))
private noncomputable def fr1566:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.mul 4 (.v 9))) (.mul 2 (.v 14)))
private noncomputable def fr1567:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 8))) (.mul 28 (.v 15))) (.mul 6 (.v 7))) (.mul 12 (.v 5))) (.mul 6 (.v 16))) (.mul 87 (.v 3))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 6))) (.mul 2 (.v 11))) (.mul 21 (.v 9))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1568:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 0)) (.v 20))
private noncomputable def fr1569:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 12)) (.v 14)) (.v 13)) (.v 21))
private noncomputable def fr1570:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 7) (.mul 3 (.v 3))) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr1571:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 2)) (.v 7)) (.v 16)) (.mul 2 (.v 3)))
private noncomputable def fr1572:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 3))) (.v 0))
private noncomputable def fr1573:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 2 (.v 5)))
private noncomputable def fr1574:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.v 0)) (.k 4))
private noncomputable def fr1575:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 7)) (.v 10)) (.v 18)) (.v 11)) (.v 12)) (.v 21))
private noncomputable def fr1576:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 5)) (.mul 2 (.v 20))) (.v 6))
private noncomputable def fr1577:FQ.R:=.le (.k 0) (.add (.v 2) (.v 3))
private noncomputable def fr1578:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 4)) (.mul 4 (.v 5))) (.mul 3 (.v 6)))
private noncomputable def fr1579:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 8)) (.mul 5 (.v 4))) (.mul 28 (.v 9))) (.mul 6 (.v 10))) (.mul 12 (.v 2))) (.mul 6 (.v 11))) (.mul 87 (.v 5))) (.mul 9 (.v 12))) (.mul 8 (.v 13))) (.mul 4 (.v 3))) (.mul 2 (.v 14))) (.mul 21 (.v 7))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1580:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 0)) (.v 16))
private noncomputable def fr1581:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 10))
private noncomputable def fr1582:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 13) (.v 15)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr1583:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 10) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.v 1))
private noncomputable def fr1584:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 8)) (.v 10)) (.v 11)) (.mul 2 (.v 5)))
private noncomputable def fr1585:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 10)) (.v 20)) (.v 0)) (.mul 4 (.v 16))) (.v 19))
private noncomputable def fr1586:FQ.R:=.le (.k 0) (.add (.add (.v 8) (.mul 3 (.v 5))) (.v 0))
private noncomputable def fr1587:FQ.R:=.le (.k 0) (.sub (.sub (.v 14) (.v 0)) (.k 4))
private noncomputable def fr1588:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 10)) (.v 20)) (.v 13)) (.v 14)) (.v 17)) (.v 18))
private noncomputable def fr1589:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 2)) (.mul 2 (.v 16))) (.v 3))
private noncomputable def fr1590:FQ.R:=.le (.k 0) (.sub (.add (.add (.neg (.k 1)) (.v 0)) (.mul 2 (.v 7))) (.v 12))
private noncomputable def fr1591:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 18))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1592:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 10)) (.v 15))
private noncomputable def fr1593:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 19)) (.v 20)) (.v 21)) (.v 22))
private noncomputable def fr1594:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 13))) (.v 11))
private noncomputable def fr1595:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 15))) (.v 22))
private noncomputable def fr1596:FQ.R:=.le (.k 0) (.sub (.sub (.v 18) (.v 10)) (.k 4))
private noncomputable def fr1597:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 18)) (.v 20)) (.v 21))
private noncomputable def fr1598:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr1599:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 5))) (.mul 28 (.v 7))) (.mul 6 (.v 8))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 3))) (.mul 9 (.v 11))) (.mul 8 (.v 12))) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 21 (.v 6))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1600:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 7)) (.v 0)) (.v 16))
private noncomputable def fr1601:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 12) (.v 15)) (.v 17)) (.v 18)) (.v 19))
private noncomputable def fr1602:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 8) (.mul 3 (.v 3))) (.mul 2 (.v 4))) (.v 1))
private noncomputable def fr1603:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 9))) (.v 20))
private noncomputable def fr1604:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 10))
private noncomputable def fr1605:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 2)) (.v 8)) (.v 10)) (.mul 2 (.v 3)))
private noncomputable def fr1606:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 8)) (.v 20)) (.v 0)) (.mul 4 (.v 16))) (.v 19))
private noncomputable def fr1607:FQ.R:=.le (.k 0) (.add (.k 1) (.v 20))
private noncomputable def fr1608:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def fr1609:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 8)) (.v 20)) (.v 12)) (.v 14)) (.v 17)) (.v 18))
private noncomputable def fr1610:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 9)) (.mul 2 (.v 16))) (.v 13))
private noncomputable def fr1611:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.mul 2 (.v 8))) (.v 9)) (.mul 4 (.v 10))) (.mul 2 (.v 11))) (.mul 2 (.v 12)))
private noncomputable def fr1612:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 8))) (.mul 4 (.v 10))) (.mul 4 (.v 6))) (.mul 2 (.v 13)))
private noncomputable def fr1613:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 5))) (.mul 28 (.v 14))) (.mul 6 (.v 8))) (.mul 12 (.v 15))) (.mul 6 (.v 16))) (.mul 87 (.v 3))) (.mul 9 (.v 17))) (.mul 8 (.v 18))) (.mul 4 (.v 19))) (.mul 2 (.v 10))) (.mul 21 (.v 6))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1614:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 14)) (.v 0)) (.v 7))
private noncomputable def fr1615:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 20)) (.v 11)) (.v 13)) (.v 12)) (.v 21))
private noncomputable def fr1616:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 2)) (.v 8)) (.v 16)) (.mul 2 (.v 3)))
private noncomputable def fr1617:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.mul 2 (.v 15)))
private noncomputable def fr1618:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 9)) (.mul 4 (.v 11))) (.mul 3 (.v 4)))
private noncomputable def fr1619:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 8)) (.v 9)) (.v 18)) (.v 10)) (.v 11)) (.v 21))
private noncomputable def fr1620:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 15)) (.mul 2 (.v 7))) (.v 19))
private noncomputable def fr1621:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 5))) (.mul 93 (.v 14))) (.mul 22 (.v 8))) (.mul 27 (.v 15))) (.mul 13 (.v 9))) (.mul 22 (.v 16))) (.mul 299 (.v 3))) (.mul 48 (.v 17))) (.mul 48 (.v 18))) (.mul 5 (.v 19))) (.mul 8 (.v 10))) (.v 0)) (.mul 24 (.v 20)))
private noncomputable def fr1622:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 17))) (.mul 2 (.v 19)))
private noncomputable def fr1623:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 4)) (.v 19)) (.v 5)) (.v 22))
private noncomputable def fr1624:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 21) (.mul 2 (.v 20)))))
private noncomputable def fr1625:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr1626:FQ.R:=.le (.k 0) (.add (.v 13) (.v 14))
private noncomputable def fr1627:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.v 16))
private noncomputable def fr1628:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 13)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 17)))
private noncomputable def fr1629:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 11) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 15))) (.mul 2 (.v 18)))
private noncomputable def fr1630:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 11)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 10))) (.mul 87 (.v 9))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 14))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr1631:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 7)) (.v 17))
private noncomputable def fr1632:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 4)) (.v 18)) (.v 5)) (.v 23))
private noncomputable def fr1633:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 9))) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr1634:FQ.R:=.le (.k 0) (.add (.add (.v 11) (.mul 3 (.v 9))) (.v 7))
private noncomputable def fr1635:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 12)) (.v 9)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1636:FQ.R:=.le (.k 0) (.add (.neg (.v 13)) (.v 14))
private noncomputable def fr1637:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 12)) (.v 17)) (.v 16)) (.v 20))
private noncomputable def fr1638:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 12)) (.v 20)) (.v 21))
private noncomputable def fr1639:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 13))) (.v 21))
private noncomputable def fr1640:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 22)) (.k 4))
private noncomputable def fr1641:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 15)) (.v 12)) (.v 20))
private noncomputable def fr1642:FQ.R:=.le (.k 0) (.sub (.sub (.v 15) (.v 18)) (.k 4))
private noncomputable def fr1643:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 5 (.v 2))) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 6)) (.mul 16 (.v 7))) (.mul 4 (.v 8))) (.v 9)) (.v 15)) (.mul 2 (.add (.v 17) (.mul 2 (.v 16)))))
private noncomputable def fr1644:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 12))
private noncomputable def fr1645:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 12)))
private noncomputable def fr1646:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 13))) (.v 12))
private noncomputable def fr1647:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 14))
private noncomputable def fr1648:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 15))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr1649:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 6)) (.v 7)) (.v 15)) (.v 13)) (.mul 2 (.v 16)))
private noncomputable def fr1650:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 15))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1651:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 9))) (.mul 4 (.v 15))) (.v 12))
private noncomputable def fr1652:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 15))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1653:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 19)) (.v 15)) (.v 13)) (.v 1))
private noncomputable def fr1654:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 13)) (.v 1)) (.v 21))
private noncomputable def fr1655:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 13)) (.v 22))
private noncomputable def fr1656:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 23)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr1657:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 0))
private noncomputable def fr1658:FQ.R:=.le (.k 0) (.add (.neg (.v 4)) (.k 0))
private noncomputable def fr1659:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 15))) (.mul 2 (.v 13))) (.mul 2 (.v 22)))
private noncomputable def fr1660:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 19))) (.mul 5 (.v 11))) (.mul 8 (.v 15))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr1661:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr1662:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 14)) (.v 15)) (.mul 2 (.v 17)))
private noncomputable def fr1663:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 12))) (.mul 2 (.v 18)))
private noncomputable def fr1664:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 14))) (.v 10))
private noncomputable def fr1665:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1666:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 14)) (.v 11))
private noncomputable def fr1667:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 17))) (.v 22))
private noncomputable def fr1668:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 16))
private noncomputable def fr1669:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 15))) (.mul 3 (.v 10)))
private noncomputable def fr1670:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 23)))
private noncomputable def fr1671:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 14)) (.v 15)) (.v 21))
private noncomputable def fr1672:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 19))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr1673:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 0))) (.v 4)) (.v 5))
private noncomputable def fr1674:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 6)) (.v 0)) (.v 7)) (.v 1)) (.mul 2 (.v 8)))
private noncomputable def fr1675:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 4))) (.mul 4 (.v 7))) (.v 2))
private noncomputable def fr1676:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 9)) (.v 10)) (.v 8))
private noncomputable def fr1677:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 6))
private noncomputable def fr1678:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 0))
private noncomputable def fr1679:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 7) (.v 10)))
private noncomputable def fr1680:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.v 16))
private noncomputable def fr1681:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 14))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1682:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 15)) (.v 13))
private noncomputable def fr1683:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr1684:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 16))) (.v 11))
private noncomputable def fr1685:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 22))) (.v 21))
private noncomputable def fr1686:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 19)))
private noncomputable def fr1687:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 19))) (.mul 3 (.v 16)))
private noncomputable def fr1688:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 15)) (.v 19)) (.v 20))
private noncomputable def fr1689:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 10))) (.mul 4 (.v 22)))
private noncomputable def fr1690:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 22))) (.v 9))
private noncomputable def fr1691:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 12)) (.v 11))
private noncomputable def fr1692:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 16)) (.mul 2 (.v 14)))
private noncomputable def fr1693:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 16)) (.v 19)) (.v 20))
private noncomputable def fr1694:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 14))) (.v 20))
private noncomputable def fr1695:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 16))) (.mul 3 (.v 21)))
private noncomputable def fr1696:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 15)) (.v 16)) (.v 19))
private noncomputable def fr1697:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1698:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1699:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 16)) (.v 22)) (.v 23))
private noncomputable def fr1700:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 24))
private noncomputable def fr1701:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 25)) (.mul 4 (.v 13))) (.v 23))
private noncomputable def fr1702:FQ.R:=.le (.k 0) (.sub (.v 19) (.v 17))
private noncomputable def fr1703:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 25))
private noncomputable def fr1704:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 3))
private noncomputable def fr1705:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 20)) (.v 15)) (.v 16)) (.v 22))
private noncomputable def fr1706:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 24))
private noncomputable def fr1707:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 13))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1708:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 12))
private noncomputable def fr1709:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr1710:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 17)) (.v 19)) (.v 20))
private noncomputable def fr1711:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 11)) (.v 22))
private noncomputable def fr1712:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 12))) (.mul 2 (.v 18)))
private noncomputable def fr1713:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 12))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1714:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 23))) (.v 24))
private noncomputable def fr1715:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 25)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr1716:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 10)) (.v 24))
private noncomputable def fr1717:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 3))) (.mul 3 (.v 4)))
private noncomputable def fr1718:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 4 (.v 8))) (.mul 2 (.v 12)))
private noncomputable def fr1719:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 7))) (.mul 28 (.v 13))) (.mul 6 (.v 10))) (.mul 12 (.v 5))) (.mul 6 (.v 14))) (.mul 87 (.v 3))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 6))) (.mul 2 (.v 11))) (.mul 21 (.v 8))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr1720:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 13)) (.v 18)) (.v 9))
private noncomputable def fr1721:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 10) (.v 19)) (.v 16)) (.v 11)) (.v 20)) (.v 1))
private noncomputable def fr1722:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 20)) (.v 21))
private noncomputable def fr1723:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 20)) (.v 21))
private noncomputable def fr1724:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 2)) (.v 10)) (.v 14)) (.mul 2 (.v 3)))
private noncomputable def fr1725:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 0))
private noncomputable def fr1726:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 3))) (.v 18))
private noncomputable def fr1727:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 5)) (.mul 2 (.v 20)))
private noncomputable def fr1728:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 19)) (.mul 4 (.v 20))) (.mul 3 (.v 4)))
private noncomputable def fr1729:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 19))) (.mul 2 (.v 16))) (.mul 2 (.v 11))) (.mul 2 (.v 20))) (.mul 2 (.v 21)))
private noncomputable def fr1730:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 5)) (.mul 4 (.v 1))) (.mul 3 (.v 6)))
private noncomputable def fr1731:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 9)) (.mul 5 (.v 5))) (.mul 28 (.v 10))) (.mul 6 (.v 11))) (.mul 12 (.v 3))) (.mul 6 (.v 0))) (.mul 87 (.v 1))) (.mul 9 (.v 12))) (.mul 8 (.v 13))) (.mul 4 (.v 4))) (.mul 2 (.v 14))) (.mul 21 (.v 7))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1732:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 10)) (.v 16)) (.v 8))
private noncomputable def fr1733:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 11) (.mul 3 (.v 1))) (.mul 2 (.v 6))) (.v 20))
private noncomputable def fr1734:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 11)) (.v 21)) (.v 16)) (.mul 4 (.v 8))) (.v 19))
private noncomputable def fr1735:FQ.R:=.le (.k 0) (.add (.add (.v 9) (.mul 3 (.v 1))) (.v 16))
private noncomputable def fr1736:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 2))
private noncomputable def fr1737:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 16)))
private noncomputable def fr1738:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 11)) (.v 21)) (.v 13)) (.v 14)) (.v 17)) (.v 18))
private noncomputable def fr1739:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 2)) (.v 20))
private noncomputable def fr1740:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 13))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 11))) (.mul 4 (.v 15))) (.k 0)
private noncomputable def fr1741:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 16)) (.mul 4 (.v 12))) (.v 19))
private noncomputable def fr1742:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 17)))
private noncomputable def fr1743:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 13)) (.v 14)) (.v 17)) (.v 18))
private noncomputable def fr1744:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 4)) (.mul 2 (.v 12))) (.v 9))
private noncomputable def fr1745:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 21))
private noncomputable def fr1746:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 16))) (.mul 2 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr1747:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 16))) (.mul 4 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr1748:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 13))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1749:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 14)) (.v 21)) (.v 22))
private noncomputable def fr1750:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 10))) (.v 23))
private noncomputable def fr1751:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 24)) (.mul 4 (.v 15))) (.v 22))
private noncomputable def fr1752:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 14))) (.mul 3 (.v 10)))
private noncomputable def fr1753:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 16)) (.v 14)) (.v 21))
private noncomputable def fr1754:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 24))) (.mul 4 (.v 15)))
private noncomputable def fr1755:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 11)) (.v 23))
private noncomputable def fr1756:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 0)))
private noncomputable def fr1757:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 15))) (.mul 4 (.v 14))) (.mul 2 (.v 17)))
private noncomputable def fr1758:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 9))) (.mul 4 (.v 15))) (.v 18))
private noncomputable def fr1759:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 15))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1760:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 21))
private noncomputable def fr1761:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 19)) (.v 15)) (.v 16)) (.v 1))
private noncomputable def fr1762:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 16)) (.v 1)) (.v 22))
private noncomputable def fr1763:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 18))) (.v 13))
private noncomputable def fr1764:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 12)) (.mul 4 (.v 21))) (.v 22))
private noncomputable def fr1765:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 0))
private noncomputable def fr1766:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 12))
private noncomputable def fr1767:FQ.R:=.le (.k 0) (.sub (.sub (.v 11) (.v 6)) (.mul 2 (.v 16)))
private noncomputable def fr1768:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 7)) (.mul 4 (.v 16))) (.mul 3 (.v 18)))
private noncomputable def fr1769:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 21))
private noncomputable def fr1770:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 23)))
private noncomputable def fr1771:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 12))) (.mul 4 (.v 21)))
private noncomputable def fr1772:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 21))) (.v 11))
private noncomputable def fr1773:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 11))) (.v 14))
private noncomputable def fr1774:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 15))
private noncomputable def fr1775:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1776:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 14))
private noncomputable def fr1777:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 19)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr1778:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 4)) (.v 6)) (.v 21))
private noncomputable def fr1779:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 15)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr1780:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 4)) (.v 23))
private noncomputable def fr1781:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 24)) (.mul 4 (.v 25))) (.v 21))
private noncomputable def fr1782:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 5))
private noncomputable def fr1783:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.mul 3 (.v 14)))
private noncomputable def fr1784:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 24)))
private noncomputable def fr1785:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 23)))
private noncomputable def fr1786:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 25))) (.v 13))
private noncomputable def fr1787:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 15)) (.v 22))
private noncomputable def fr1788:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 24)) (.mul 24 (.v 20)))
private noncomputable def fr1789:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 16))) (.mul 2 (.v 18)))
private noncomputable def fr1790:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 21)) (.v 17))
private noncomputable def fr1791:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 4)) (.v 6)) (.v 22))
private noncomputable def fr1792:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 11)) (.v 15)) (.mul 4 (.v 14))) (.v 23))
private noncomputable def fr1793:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 4)) (.v 24))
private noncomputable def fr1794:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 21)) (.mul 4 (.v 17))) (.v 22))
private noncomputable def fr1795:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 21)))
private noncomputable def fr1796:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 24)))
private noncomputable def fr1797:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 17))) (.v 13))
private noncomputable def fr1798:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 15)) (.v 23))
private noncomputable def fr1799:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 19))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 21)) (.mul 24 (.v 20)))
private noncomputable def fr1800:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 15))) (.mul 2 (.v 13))) (.mul 2 (.v 16)))
private noncomputable def fr1801:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 13)) (.mul 2 (.v 17)))
private noncomputable def fr1802:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 23)))
private noncomputable def fr1803:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 15)) (.v 13)) (.v 21))
private noncomputable def fr1804:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 19))) (.mul 5 (.v 9))) (.mul 8 (.v 15))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr1805:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 16))) (.v 12))
private noncomputable def fr1806:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 17))
private noncomputable def fr1807:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 18)) (.v 16)) (.mul 2 (.v 19)))
private noncomputable def fr1808:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 18))) (.v 12))
private noncomputable def fr1809:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 18))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1810:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 10)) (.mul 4 (.v 19))) (.v 23))
private noncomputable def fr1811:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 20)) (.v 18)) (.v 16)) (.v 22))
private noncomputable def fr1812:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 18))) (.v 13)) (.v 11))
private noncomputable def fr1813:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 15))) (.v 11))
private noncomputable def fr1814:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 17)) (.v 14)) (.v 21))
private noncomputable def fr1815:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 12)) (.v 11))
private noncomputable def fr1816:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1817:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1818:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 23))
private noncomputable def fr1819:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 24)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr1820:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 15))) (.v 12)) (.v 7)) (.v 3)) (.mul 2 (.v 14)))
private noncomputable def fr1821:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 23))
private noncomputable def fr1822:FQ.R:=.le (.k 0) (.add (.neg (.v 9)) (.v 12))
private noncomputable def fr1823:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 15)) (.v 13))
private noncomputable def fr1824:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 20)) (.v 16)) (.v 1)) (.v 21))
private noncomputable def fr1825:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 22))) (.v 23))
private noncomputable def fr1826:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 16)) (.v 24))
private noncomputable def fr1827:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 25)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr1828:FQ.R:=.le (.k 0) (.add (.v 2) (.k 1))
private noncomputable def fr1829:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 16))) (.v 22)) (.v 9)) (.v 5)) (.mul 2 (.v 15)))
private noncomputable def fr1830:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 25)))
private noncomputable def fr1831:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 24)))
private noncomputable def fr1832:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 14))) (.v 11))
private noncomputable def fr1833:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 12)) (.v 23))
private noncomputable def fr1834:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 8) (.v 3)) (.v 9)) (.v 10)) (.v 11)) (.mul 2 (.v 7)))
private noncomputable def fr1835:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 5))) (.mul 28 (.v 12))) (.mul 6 (.v 8))) (.mul 12 (.v 3))) (.mul 6 (.v 13))) (.mul 87 (.v 1))) (.mul 9 (.v 14))) (.mul 8 (.v 15))) (.mul 4 (.v 4))) (.mul 2 (.v 10))) (.mul 21 (.v 6))) (.mul 4 (.v 16))) (.k 0)
private noncomputable def fr1836:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 12)) (.v 17)) (.v 7))
private noncomputable def fr1837:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 15) (.v 16)) (.v 11)) (.v 18))
private noncomputable def fr1838:FQ.R:=.le (.k 0) (.sub (.add (.v 15) (.v 11)) (.v 18))
private noncomputable def fr1839:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 0)) (.v 8)) (.v 13)) (.mul 2 (.v 1)))
private noncomputable def fr1840:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 11))) (.v 2)) (.v 1)) (.v 8)) (.mul 2 (.v 10)))
private noncomputable def fr1841:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 13)))
private noncomputable def fr1842:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 21)) (.v 14))
private noncomputable def fr1843:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 13))) (.v 23))
private noncomputable def fr1844:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 21)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr1845:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 21))
private noncomputable def fr1846:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 7) (.mul 2 (.v 16))) (.v 13)) (.v 9)) (.v 5)) (.mul 2 (.v 15)))
private noncomputable def fr1847:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 15) (.v 21)))
private noncomputable def fr1848:FQ.R:=.le (.k 0) (.add (.neg (.v 11)) (.v 14))
private noncomputable def fr1849:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1850:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 20)) (.v 15))
private noncomputable def fr1851:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 18)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr1852:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 21))) (.v 22))
private noncomputable def fr1853:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 4)) (.v 23))
private noncomputable def fr1854:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 5))
private noncomputable def fr1855:FQ.R:=.le (.k 0) (.add (.v 7) (.k 1))
private noncomputable def fr1856:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 21)) (.v 11)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr1857:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 20)))
private noncomputable def fr1858:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 23)))
private noncomputable def fr1859:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 14)) (.v 22))
private noncomputable def fr1860:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 18))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr1861:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 4))) (.v 1)) (.v 5))
private noncomputable def fr1862:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 7))
private noncomputable def fr1863:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr1864:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 4)) (.mul 2 (.v 7))) (.v 2)) (.v 1)) (.v 3)) (.mul 2 (.v 9)))
private noncomputable def fr1865:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 9) (.v 10)))
private noncomputable def fr1866:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 4))) (.mul 2 (.v 10))) (.mul 4 (.v 11)))
private noncomputable def fr1867:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 11))) (.v 8))
private noncomputable def fr1868:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 6)) (.v 4))
private noncomputable def fr1869:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 17)) (.mul 2 (.v 14)))
private noncomputable def fr1870:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 19))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1871:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 20)) (.v 17)) (.v 21)) (.v 22))
private noncomputable def fr1872:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 19))
private noncomputable def fr1873:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 16)) (.v 17)) (.v 21))
private noncomputable def fr1874:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 12)) (.v 11))
private noncomputable def fr1875:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 10)) (.mul 24 (.v 20)))
private noncomputable def fr1876:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 17))) (.mul 2 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr1877:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 19)))
private noncomputable def fr1878:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 17))) (.v 10))
private noncomputable def fr1879:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 13))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1880:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 25)) (.mul 4 (.v 15))) (.v 23))
private noncomputable def fr1881:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 20)) (.v 17)) (.v 14)) (.v 22))
private noncomputable def fr1882:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 25))) (.mul 4 (.v 15)))
private noncomputable def fr1883:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 11)) (.v 24))
private noncomputable def fr1884:FQ.R:=.le (.k 0) (.sub (.add (.v 2) (.mul 2 (.v 9))) (.v 14))
private noncomputable def fr1885:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 16))) (.mul 4 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr1886:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 18))) (.mul 4 (.v 11))) (.mul 2 (.v 16))) (.mul 21 (.v 15))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1887:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 12)) (.v 20))
private noncomputable def fr1888:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 18)) (.v 16)) (.v 21)) (.v 1))
private noncomputable def fr1889:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 21)) (.v 1)) (.v 22))
private noncomputable def fr1890:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 5) (.mul 3 (.v 9))) (.mul 2 (.v 14))) (.v 13))
private noncomputable def fr1891:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 6))) (.v 7))
private noncomputable def fr1892:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 12)) (.mul 4 (.v 20))) (.v 22))
private noncomputable def fr1893:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.neg (.v 7)) (.mul 2 (.v 21))) (.v 14)) (.v 9)) (.v 5)) (.mul 2 (.v 16)))
private noncomputable def fr1894:FQ.R:=.le (.k 0) (.sub (.v 21) (.v 20))
private noncomputable def fr1895:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 18))) (.mul 2 (.v 16))) (.mul 2 (.v 21))) (.mul 2 (.v 23)))
private noncomputable def fr1896:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 12))) (.mul 4 (.v 20)))
private noncomputable def fr1897:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 6)) (.mul 2 (.v 20))) (.v 11))
private noncomputable def fr1898:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 12)) (.mul 2 (.v 14)))
private noncomputable def fr1899:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 16))) (.v 13))
private noncomputable def fr1900:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 11))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr1901:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 19)) (.v 14))
private noncomputable def fr1902:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 12)) (.v 20)) (.v 21))
private noncomputable def fr1903:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 7)) (.v 10)) (.mul 4 (.v 13))) (.v 22))
private noncomputable def fr1904:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 19)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr1905:FQ.R:=.le (.k 0) (.sub (.sub (.v 9) (.v 4)) (.mul 2 (.v 12)))
private noncomputable def fr1906:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 16) (.v 19)))
private noncomputable def fr1907:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 16)) (.v 12)) (.v 20))
private noncomputable def fr1908:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 2) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def fr1909:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 9)) (.v 7))
private noncomputable def fr1910:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 0)) (.v 1)) (.mul 4 (.v 10))) (.v 11))
private noncomputable def fr1911:FQ.R:=.le (.k 0) (.sub (.sub (.v 12) (.v 3)) (.mul 2 (.v 6)))
private noncomputable def fr1912:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 4) (.mul 2 (.v 6))) (.v 10)) (.v 0)) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def fr1913:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 3)) (.mul 2 (.v 7))) (.v 12))
private noncomputable def fr1914:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 5))) (.v 1)) (.v 11))
private noncomputable def fr1915:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 14))
private noncomputable def fr1916:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 15))
private noncomputable def fr1917:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 4)) (.v 22))
private noncomputable def fr1918:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 23)) (.mul 4 (.v 18))) (.v 21))
private noncomputable def fr1919:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 23)))
private noncomputable def fr1920:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 22)))
private noncomputable def fr1921:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 18))) (.v 13))
private noncomputable def fr1922:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 20) (.mul 2 (.v 19)))))
private noncomputable def fr1923:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 16))
private noncomputable def fr1924:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 18))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1925:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 20)) (.v 17))
private noncomputable def fr1926:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 4)) (.v 6)) (.v 21))
private noncomputable def fr1927:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 4)) (.v 22))
private noncomputable def fr1928:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 17))) (.v 21))
private noncomputable def fr1929:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 22)))
private noncomputable def fr1930:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 15))
private noncomputable def fr1931:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.mul 2 (.v 5))) (.v 7)) (.mul 4 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr1932:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 5) (.v 6)) (.v 7)) (.v 16)) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def fr1933:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 16))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr1934:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 9))) (.mul 4 (.v 16))) (.v 12))
private noncomputable def fr1935:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 19))) (.mul 4 (.v 11))) (.mul 2 (.v 16))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr1936:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 19)) (.v 16)) (.v 13)) (.v 1))
private noncomputable def fr1937:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 23)) (.mul 4 (.v 14))) (.v 21))
private noncomputable def fr1938:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 23))
private noncomputable def fr1939:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 19))) (.mul 2 (.v 16))) (.mul 2 (.v 13))) (.mul 2 (.v 22)))
private noncomputable def fr1940:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 6)) (.mul 2 (.v 14))) (.v 11))
private noncomputable def fr1941:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 19))) (.mul 5 (.v 11))) (.mul 8 (.v 16))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr1942:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 21)) (.mul 4 (.v 13))) (.v 20))
private noncomputable def fr1943:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 7))) (.v 21))
private noncomputable def fr1944:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 15)) (.v 18)) (.v 19))
private noncomputable def fr1945:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 13))) (.v 9))
private noncomputable def fr1946:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 3)) (.mul 4 (.v 9))) (.mul 3 (.v 14)))
private noncomputable def fr1947:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 5)) (.mul 2 (.v 7))) (.v 9)) (.v 16))
private noncomputable def fr1948:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.mul 4 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 19)))
private noncomputable def fr1949:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 5)) (.mul 2 (.v 9))) (.mul 4 (.v 17))) (.v 14))
private noncomputable def fr1950:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 2)) (.mul 5 (.v 3))) (.mul 28 (.v 4))) (.mul 6 (.v 5))) (.mul 12 (.v 6))) (.mul 6 (.v 8))) (.mul 87 (.v 9))) (.mul 9 (.v 10))) (.mul 8 (.v 20))) (.mul 4 (.v 11))) (.mul 2 (.v 17))) (.mul 21 (.v 18))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1951:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 4)) (.v 17)) (.v 13))
private noncomputable def fr1952:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 5) (.v 7)) (.v 20)) (.v 17)) (.v 22)) (.v 1))
private noncomputable def fr1953:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 22)) (.v 1)) (.v 23))
private noncomputable def fr1954:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 22)) (.v 24))
private noncomputable def fr1955:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 5)) (.v 7)) (.v 25)) (.mul 4 (.v 15))) (.v 23))
private noncomputable def fr1956:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.mul 3 (.v 9))) (.v 25))
private noncomputable def fr1957:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 2)) (.mul 2 (.v 7))) (.mul 2 (.v 20))) (.mul 2 (.v 17))) (.mul 2 (.v 22))) (.mul 2 (.v 24)))
private noncomputable def fr1958:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 6)) (.mul 2 (.v 15))) (.v 11))
private noncomputable def fr1959:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 2)) (.mul 15 (.v 3))) (.mul 93 (.v 4))) (.mul 22 (.v 5))) (.mul 27 (.v 6))) (.mul 13 (.v 7))) (.mul 22 (.v 8))) (.mul 299 (.v 9))) (.mul 48 (.v 10))) (.mul 48 (.v 20))) (.mul 5 (.v 11))) (.mul 8 (.v 17))) (.v 25)) (.mul 24 (.v 21)))
private noncomputable def fr1960:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 13))) (.mul 2 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1961:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr1962:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr1963:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 23))) (.v 21))
private noncomputable def fr1964:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 15))
private noncomputable def fr1965:FQ.R:=.le (.k 0) (.sub (.v 23) (.k 1))
private noncomputable def fr1966:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 23))
private noncomputable def fr1967:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 13)) (.v 14)) (.v 20))
private noncomputable def fr1968:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 23))) (.v 9))
private noncomputable def fr1969:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 13))) (.v 22)) (.mul 24 (.v 19)))
private noncomputable def fr1970:FQ.R:=.le (.k 0) (.sub (.add (.v 3) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fr1971:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 7)) (.mul 4 (.v 4))) (.mul 3 (.v 5)))
private noncomputable def fr1972:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 9)) (.mul 2 (.v 10))) (.v 4)) (.v 11))
private noncomputable def fr1973:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 7) (.mul 2 (.v 9))) (.v 10)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 0)))
private noncomputable def fr1974:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 3) (.mul 2 (.v 9))) (.mul 4 (.v 12))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr1975:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 4))) (.mul 4 (.v 12))) (.v 5))
private noncomputable def fr1976:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 3)) (.mul 5 (.v 7))) (.mul 28 (.v 16))) (.mul 6 (.v 9))) (.mul 12 (.v 17))) (.mul 6 (.v 2))) (.mul 87 (.v 4))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 20))) (.mul 2 (.v 12))) (.mul 21 (.v 14))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr1977:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 9) (.v 10)) (.v 19)) (.v 12)) (.v 13)) (.v 1))
private noncomputable def fr1978:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 19) (.v 21)) (.v 13)) (.v 1)) (.v 22))
private noncomputable def fr1979:FQ.R:=.le (.k 0) (.sub (.add (.v 19) (.v 13)) (.v 23))
private noncomputable def fr1980:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 9)) (.v 10)) (.v 24)) (.mul 4 (.v 8))) (.v 22))
private noncomputable def fr1981:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 0))
private noncomputable def fr1982:FQ.R:=.le (.k 0) (.add (.neg (.v 10)) (.mul 2 (.v 17)))
private noncomputable def fr1983:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 3)) (.mul 2 (.v 10))) (.mul 2 (.v 19))) (.mul 2 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 23)))
private noncomputable def fr1984:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 17)) (.mul 2 (.v 8))) (.v 20))
private noncomputable def fr1985:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 3)) (.mul 15 (.v 7))) (.mul 93 (.v 16))) (.mul 22 (.v 9))) (.mul 27 (.v 17))) (.mul 13 (.v 10))) (.mul 22 (.v 2))) (.mul 299 (.v 4))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 20))) (.mul 8 (.v 12))) (.v 24)) (.mul 24 (.v 21)))
private noncomputable def fr1986:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 21)) (.mul 4 (.v 12))) (.v 20))
private noncomputable def fr1987:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 14)) (.v 18)) (.v 19))
private noncomputable def fr1988:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 4)) (.mul 2 (.v 12))) (.v 9))
private noncomputable def fr1989:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 21)) (.mul 24 (.v 17)))
private noncomputable def fr1990:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 11))) (.mul 3 (.v 14)))
private noncomputable def fr1991:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 20)) (.v 16))
private noncomputable def fr1992:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 16))) (.v 21))
private noncomputable def fr1993:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 20))
private noncomputable def fr1994:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 13)) (.v 19)) (.v 20))
private noncomputable def fr1995:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 21)) (.mul 4 (.v 16))) (.v 20))
private noncomputable def fr1996:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 15)) (.v 13)) (.v 19))
private noncomputable def fr1997:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 5)) (.mul 4 (.v 11))) (.v 12))
private noncomputable def fr1998:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 15)) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def fr1999:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 15))) (.v 12))
private noncomputable def fr2000:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 10))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2001:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 11)) (.v 19)) (.v 20))
private noncomputable def fr2002:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 15)) (.v 11)) (.v 19))
private noncomputable def fr2003:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 3)) (.v 14))
private noncomputable def fr2004:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 4)) (.v 6)) (.v 20))
private noncomputable def fr2005:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 4)) (.v 21))
private noncomputable def fr2006:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 22)) (.mul 4 (.v 17))) (.v 20))
private noncomputable def fr2007:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 22)))
private noncomputable def fr2008:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr2009:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 16)) (.v 14)) (.mul 2 (.v 15)))
private noncomputable def fr2010:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 17))) (.mul 2 (.v 13))) (.mul 2 (.v 18)))
private noncomputable def fr2011:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 17))) (.mul 4 (.v 12))) (.mul 2 (.v 19)))
private noncomputable def fr2012:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 20))) (.mul 4 (.v 9))) (.mul 2 (.v 17))) (.mul 21 (.v 12))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr2013:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 17)) (.v 11))
private noncomputable def fr2014:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 14))) (.v 24))
private noncomputable def fr2015:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 20)) (.v 17)) (.v 13)) (.v 22))
private noncomputable def fr2016:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 17))) (.v 10)) (.v 24))
private noncomputable def fr2017:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.mul 2 (.v 8))) (.v 9))
private noncomputable def fr2018:FQ.R:=.le (.k 0) (.add (.v 10) (.v 11))
private noncomputable def fr2019:FQ.R:=.le (.k 0) (.add (.add (.mul (-2) (.v 0)) (.mul 4 (.v 8))) (.mul 3 (.v 9)))
private noncomputable def fr2020:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 2)) (.mul 4 (.v 4))) (.v 9))
private noncomputable def fr2021:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 10)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr2022:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 14))) (.mul 6 (.v 1))) (.mul 12 (.v 10))) (.mul 6 (.v 15))) (.mul 87 (.v 8))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 11))) (.mul 2 (.v 3))) (.mul 21 (.v 12))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2023:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 4)) (.v 6)) (.v 20))
private noncomputable def fr2024:FQ.R:=.le (.k 0) (.sub (.add (.v 17) (.v 4)) (.v 21))
private noncomputable def fr2025:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 15))
private noncomputable def fr2026:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 7)) (.v 1)) (.v 15)) (.mul 2 (.v 8)))
private noncomputable def fr2027:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 13))) (.v 20))
private noncomputable def fr2028:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 8))) (.v 19))
private noncomputable def fr2029:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 19)))
private noncomputable def fr2030:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr2031:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 17)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr2032:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 13)) (.v 19)) (.v 20))
private noncomputable def fr2033:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 16) (.v 18)))
private noncomputable def fr2034:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 16)) (.v 13)) (.v 19))
private noncomputable def fr2035:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 16))) (.v 10)) (.v 21))
private noncomputable def fr2036:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 15))) (.mul 4 (.v 9))) (.mul 2 (.v 16))) (.mul 21 (.v 11))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2037:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 15) (.v 17)) (.v 12)) (.v 19)) (.v 20))
private noncomputable def fr2038:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 15)) (.v 16)) (.v 12)) (.v 19))
private noncomputable def fr2039:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 7) (.v 4)))
private noncomputable def fr2040:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 7))) (.v 1)) (.v 6))
private noncomputable def fr2041:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 13)) (.v 14)) (.mul 2 (.v 16)))
private noncomputable def fr2042:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 17))) (.mul 2 (.v 18)))
private noncomputable def fr2043:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 19))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 17))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2044:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 14))
private noncomputable def fr2045:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 23)) (.mul 4 (.v 16))) (.v 22))
private noncomputable def fr2046:FQ.R:=.le (.k 0) (.sub (.v 18) (.v 15))
private noncomputable def fr2047:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 19)) (.v 13)) (.v 14)) (.v 21))
private noncomputable def fr2048:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 19))) (.mul 5 (.v 9))) (.mul 8 (.v 13))) (.v 23)) (.mul 24 (.v 20)))
private noncomputable def fr2049:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 3)) (.mul 2 (.v 5))) (.v 7)) (.v 11))
private noncomputable def fr2050:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 12))) (.mul 2 (.v 13))) (.mul 2 (.v 14)))
private noncomputable def fr2051:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 12)) (.v 13)) (.mul 2 (.v 15)))
private noncomputable def fr2052:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 12))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr2053:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 3)) (.mul 2 (.v 7))) (.mul 4 (.v 12))) (.v 10))
private noncomputable def fr2054:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 12))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2055:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 20)) (.v 15))
private noncomputable def fr2056:FQ.R:=.le (.k 0) (.add (.neg (.k 1)) (.v 13))
private noncomputable def fr2057:FQ.R:=.le (.k 0) (.sub (.v 17) (.v 14))
private noncomputable def fr2058:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 12) (.v 20)))
private noncomputable def fr2059:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 12))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2060:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 18)))
private noncomputable def fr2061:FQ.R:=.le (.k 0) (.sub (.sub (.v 13) (.v 9)) (.mul 2 (.v 17)))
private noncomputable def fr2062:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 13)) (.v 11)) (.mul 2 (.v 14)))
private noncomputable def fr2063:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr2064:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2065:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 11)) (.v 19)) (.v 20))
private noncomputable def fr2066:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 21)) (.mul 4 (.v 14))) (.v 20))
private noncomputable def fr2067:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 21)))
private noncomputable def fr2068:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 13)) (.v 11)) (.v 19))
private noncomputable def fr2069:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 17))) (.mul 5 (.v 9))) (.mul 8 (.v 13))) (.v 21)) (.mul 24 (.v 18)))
private noncomputable def fr2070:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 3) (.v 4)) (.v 5)) (.v 14)) (.v 12)) (.mul 2 (.v 15)))
private noncomputable def fr2071:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr2072:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2073:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 22)) (.mul 4 (.v 15))) (.v 21))
private noncomputable def fr2074:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 22)))
private noncomputable def fr2075:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 14)) (.v 12)) (.v 20))
private noncomputable def fr2076:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 22)) (.mul 24 (.v 19)))
private noncomputable def fr2077:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 11)) (.v 20)) (.v 21))
private noncomputable def fr2078:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 19)))
private noncomputable def fr2079:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 13)) (.v 11)) (.v 20))
private noncomputable def fr2080:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 17))) (.mul 5 (.v 9))) (.mul 8 (.v 13))) (.v 19)) (.mul 24 (.v 18)))
private noncomputable def fr2081:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 9)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 15)))
private noncomputable def fr2082:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 22)) (.mul 4 (.v 15))) (.v 20))
private noncomputable def fr2083:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 22))
private noncomputable def fr2084:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 18))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 22)) (.mul 24 (.v 19)))
private noncomputable def fr2085:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 15))) (.mul 4 (.v 16))) (.mul 2 (.v 17)))
private noncomputable def fr2086:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 18))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 16))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2087:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 18) (.v 19)) (.v 20)) (.v 21)) (.v 22))
private noncomputable def fr2088:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 15)) (.v 20)) (.v 21))
private noncomputable def fr2089:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 15))) (.v 11)) (.v 23))
private noncomputable def fr2090:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 15))) (.v 24)) (.mul 24 (.v 19)))
private noncomputable def fr2091:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 14))) (.mul 4 (.v 15))) (.mul 2 (.v 16)))
private noncomputable def fr2092:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 14))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2093:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 12))) (.v 22))
private noncomputable def fr2094:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 14)) (.v 19)) (.v 20))
private noncomputable def fr2095:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 14))) (.v 10)) (.v 22))
private noncomputable def fr2096:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 17))) (.mul 5 (.v 9))) (.mul 8 (.v 14))) (.v 23)) (.mul 24 (.v 18)))
private noncomputable def fr2097:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 15))) (.v 21))
private noncomputable def fr2098:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 10) (.v 3)) (.v 7)) (.v 11)) (.v 8)) (.mul 2 (.v 9)))
private noncomputable def fr2099:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.mul 4 (.v 6))) (.mul 2 (.v 12)))
private noncomputable def fr2100:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 5))) (.mul 28 (.v 13))) (.mul 6 (.v 10))) (.mul 12 (.v 3))) (.mul 6 (.v 14))) (.mul 87 (.v 1))) (.mul 9 (.v 15))) (.mul 8 (.v 16))) (.mul 4 (.v 4))) (.mul 2 (.v 11))) (.mul 21 (.v 6))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2101:FQ.R:=.le (.k 0) (.add (.sub (.add (.v 16) (.v 17)) (.v 8)) (.v 19))
private noncomputable def fr2102:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 8)) (.v 19))
private noncomputable def fr2103:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 0)) (.v 10)) (.v 14)) (.mul 2 (.v 1)))
private noncomputable def fr2104:FQ.R:=.le (.k 0) (.add (.add (.v 0) (.mul 3 (.v 1))) (.v 18))
private noncomputable def fr2105:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 19)) (.v 12))
private noncomputable def fr2106:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 20)) (.v 21)) (.v 22))
private noncomputable def fr2107:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.mul 3 (.v 7))) (.mul 2 (.v 11))) (.v 23))
private noncomputable def fr2108:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 19)) (.mul 4 (.v 12))) (.v 22))
private noncomputable def fr2109:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 14) (.v 19)))
private noncomputable def fr2110:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 14)) (.v 20)) (.v 21))
private noncomputable def fr2111:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 19)) (.v 20)) (.v 21))
private noncomputable def fr2112:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 18)) (.mul 4 (.v 12))) (.v 21))
private noncomputable def fr2113:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 13) (.v 18)))
private noncomputable def fr2114:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 16)) (.v 13)) (.v 19)) (.v 20))
private noncomputable def fr2115:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 13))) (.v 10)) (.v 22))
private noncomputable def fr2116:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 16))) (.mul 5 (.v 9))) (.mul 8 (.v 13))) (.v 18)) (.mul 24 (.v 17)))
private noncomputable def fr2117:FQ.R:=.le (.k 0) (.add (.neg (.v 8)) (.v 10))
private noncomputable def fr2118:FQ.R:=.le (.k 0) (.add (.v 11) (.v 12))
private noncomputable def fr2119:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 11)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 13)))
private noncomputable def fr2120:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 7) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 15)))
private noncomputable def fr2121:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 16))) (.mul 6 (.v 1))) (.mul 12 (.v 11))) (.mul 6 (.v 17))) (.mul 87 (.v 8))) (.mul 9 (.v 18))) (.mul 8 (.v 19))) (.mul 4 (.v 12))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 20))) (.k 0)
private noncomputable def fr2122:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 16)) (.v 21)) (.v 13))
private noncomputable def fr2123:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 8)) (.v 10)) (.mul 4 (.v 9))) (.v 22))
private noncomputable def fr2124:FQ.R:=.le (.k 0) (.sub (.sub (.add (.neg (.v 7)) (.v 1)) (.v 17)) (.mul 2 (.v 8)))
private noncomputable def fr2125:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 11)) (.mul 2 (.v 13))) (.v 12))
private noncomputable def fr2126:FQ.R:=.le (.k 0) (.add (.sub (.add (.k 1) (.mul 4 (.v 3))) (.v 10)) (.v 22))
private noncomputable def fr2127:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 16))) (.mul 22 (.v 1))) (.mul 27 (.v 11))) (.mul 13 (.v 2))) (.mul 22 (.v 17))) (.mul 299 (.v 8))) (.mul 48 (.v 18))) (.mul 48 (.v 19))) (.mul 5 (.v 12))) (.mul 8 (.v 3))) (.v 21)) (.mul 24 (.v 20)))
private noncomputable def fr2128:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 11)) (.v 2))
private noncomputable def fr2129:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 13))) (.mul 4 (.v 11))) (.mul 2 (.v 16)))
private noncomputable def fr2130:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 17))) (.mul 4 (.v 9))) (.mul 2 (.v 13))) (.mul 21 (.v 11))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2131:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 2)) (.v 19)) (.v 15))
private noncomputable def fr2132:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 17) (.v 18)) (.v 14)) (.v 20)) (.v 21))
private noncomputable def fr2133:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 19)) (.mul 4 (.v 15))) (.v 21))
private noncomputable def fr2134:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 17)) (.v 13)) (.v 14)) (.v 20))
private noncomputable def fr2135:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 17))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 18))) (.k 0)
private noncomputable def fr2136:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 19)) (.v 16))
private noncomputable def fr2137:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 17)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr2138:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr2139:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 9)) (.mul 2 (.v 16))) (.v 13))
private noncomputable def fr2140:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 7)) (.v 0)) (.mul 5 (.v 8))) (.v 1)) (.v 9)) (.mul 2 (.v 2))) (.v 10)) (.mul 16 (.v 11))) (.mul 4 (.v 12))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 18) (.mul 2 (.v 17)))))
private noncomputable def fr2141:FQ.R:=.le (.k 0) (.sub (.add (.v 18) (.v 4)) (.v 20))
private noncomputable def fr2142:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 21))
private noncomputable def fr2143:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 20)))
private noncomputable def fr2144:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 21))) (.mul 4 (.v 16)))
private noncomputable def fr2145:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 18))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 21)) (.mul 24 (.v 19)))
private noncomputable def fr2146:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 0) (.mul 2 (.v 3))) (.mul 4 (.v 16))) (.mul 4 (.v 13))) (.mul 2 (.v 17)))
private noncomputable def fr2147:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 24)) (.mul 4 (.v 14))) (.v 22))
private noncomputable def fr2148:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 3)) (.v 5)) (.v 18)) (.v 16)) (.v 20)) (.v 21))
private noncomputable def fr2149:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 24))) (.mul 4 (.v 14)))
private noncomputable def fr2150:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 18))) (.mul 5 (.v 9))) (.mul 8 (.v 16))) (.v 24)) (.mul 24 (.v 19)))
private noncomputable def fr2151:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 20)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr2152:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 20) (.v 21)) (.v 4)) (.v 6)) (.v 22))
private noncomputable def fr2153:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 4)) (.v 24))
private noncomputable def fr2154:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 25)) (.mul 4 (.v 19))) (.v 22))
private noncomputable def fr2155:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 25))
private noncomputable def fr2156:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 20))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 24)))
private noncomputable def fr2157:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.neg (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 25))) (.mul 4 (.v 19)))
private noncomputable def fr2158:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 9)) (.mul 2 (.v 19))) (.v 13))
private noncomputable def fr2159:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 7)) (.mul 15 (.v 0))) (.mul 93 (.v 8))) (.mul 22 (.v 1))) (.mul 27 (.v 9))) (.mul 13 (.v 2))) (.mul 22 (.v 10))) (.mul 299 (.v 11))) (.mul 48 (.v 12))) (.mul 48 (.v 20))) (.mul 5 (.v 13))) (.mul 8 (.v 3))) (.v 25)) (.mul 24 (.v 21)))
private noncomputable def fr2160:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 3)) (.v 5)) (.v 20)) (.mul 4 (.v 11))) (.v 19))
private noncomputable def fr2161:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 20))) (.mul 4 (.v 11)))
private noncomputable def fr2162:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 0)) (.mul 15 (.v 1))) (.mul 93 (.v 2))) (.mul 22 (.v 3))) (.mul 27 (.v 4))) (.mul 13 (.v 5))) (.mul 22 (.v 6))) (.mul 299 (.v 7))) (.mul 48 (.v 8))) (.mul 48 (.v 15))) (.mul 5 (.v 9))) (.mul 8 (.v 12))) (.v 20)) (.mul 24 (.v 16)))
private noncomputable def fr2163:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 24))) (.mul 4 (.v 14)))
private noncomputable def fr2164:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 0)) (.mul 5 (.v 1))) (.mul 28 (.v 2))) (.mul 6 (.v 3))) (.mul 12 (.v 4))) (.mul 6 (.v 6))) (.mul 87 (.v 7))) (.mul 9 (.v 8))) (.mul 8 (.v 16))) (.mul 4 (.v 9))) (.mul 2 (.v 15))) (.mul 21 (.v 13))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2165:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 0)) (.mul 2 (.v 5))) (.mul 2 (.v 22))) (.mul 4 (.v 14)))
private noncomputable def fr2166:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 19)) (.mul 4 (.v 16))) (.v 20))
private noncomputable def fr2167:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 19))
private noncomputable def fr2168:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 16))
private noncomputable def fr2169:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 19))) (.mul 4 (.v 16)))
private noncomputable def fr2170:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 7)) (.mul 5 (.v 0))) (.mul 28 (.v 8))) (.mul 6 (.v 1))) (.mul 12 (.v 9))) (.mul 6 (.v 10))) (.mul 87 (.v 11))) (.mul 9 (.v 12))) (.mul 8 (.v 16))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 17))) (.k 0)
private noncomputable def fr2171:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 4)) (.v 6)) (.v 18))
private noncomputable def fr2172:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 20)) (.mul 4 (.v 21))) (.v 18))
private noncomputable def fr2173:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 4)) (.v 21))
private noncomputable def fr2174:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 16))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 19)))
private noncomputable def fr2175:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.neg (.v 1)) (.v 2)) (.v 16)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr2176:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 8)) (.v 18)) (.v 19))
private noncomputable def fr2177:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.v 16) (.v 17)) (.v 4)) (.v 6)) (.v 20))
private noncomputable def fr2178:FQ.R:=.le (.k 0) (.sub (.add (.v 16) (.v 4)) (.v 21))
private noncomputable def fr2179:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.neg (.v 1)) (.v 2)) (.v 18)) (.mul 4 (.v 19))) (.v 20))
private noncomputable def fr2180:FQ.R:=.le (.k 0) (.add (.add (.v 7) (.mul 3 (.v 11))) (.v 18))
private noncomputable def fr2181:FQ.R:=.le (.k 0) (.sub (.k 0) (.sub (.v 3) (.v 18)))
private noncomputable def fr2182:FQ.R:=.le (.k 0) (.add (.sub (.neg (.k 1)) (.v 4)) (.v 19))
private noncomputable def fr2183:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 7)) (.mul 2 (.v 2))) (.mul 2 (.v 16))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr2184:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 4)) (.v 17)) (.v 5)) (.v 6))
private noncomputable def fr2185:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 21)) (.k 4))
private noncomputable def fr2186:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 20)) (.k 4))
private noncomputable def fr2187:FQ.R:=.le (.k 0) (.sub (.add (.add (.k 1) (.v 18)) (.v 19)) (.v 4))
private noncomputable def fr2188:FQ.R:=.le (.k 0) (.sub (.add (.v 10) (.mul 2 (.v 11))) (.v 12))
private noncomputable def fr2189:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 10) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 15))) (.mul 2 (.v 17)))
private noncomputable def fr2190:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 10)) (.mul 5 (.v 0))) (.mul 28 (.v 18))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 9))) (.mul 87 (.v 11))) (.mul 9 (.v 19))) (.mul 8 (.v 20))) (.mul 4 (.v 14))) (.mul 2 (.v 3))) (.mul 21 (.v 15))) (.mul 4 (.v 21))) (.k 0)
private noncomputable def fr2191:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 18)) (.v 7)) (.v 22))
private noncomputable def fr2192:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 20)) (.v 21)) (.v 4)) (.v 17)) (.v 5)) (.v 6))
private noncomputable def fr2193:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.mul 3 (.v 11))) (.mul 2 (.v 12))) (.v 8))
private noncomputable def fr2194:FQ.R:=.le (.k 0) (.sub (.add (.v 20) (.v 4)) (.v 23))
private noncomputable def fr2195:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 9))
private noncomputable def fr2196:FQ.R:=.le (.k 0) (.add (.add (.v 10) (.mul 3 (.v 11))) (.v 7))
private noncomputable def fr2197:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 10)) (.mul 2 (.v 2))) (.mul 2 (.v 20))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 23)))
private noncomputable def fr2198:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 13)) (.mul 2 (.v 22))) (.v 14))
private noncomputable def fr2199:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.v 16))
private noncomputable def fr2200:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.v 17) (.mul 2 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 14))) (.mul 2 (.v 18)))
private noncomputable def fr2201:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 17)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr2202:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 19)) (.v 7)) (.v 15))
private noncomputable def fr2203:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.add (.k 1) (.v 21)) (.v 22)) (.v 4)) (.v 18)) (.v 5)) (.v 6))
private noncomputable def fr2204:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.sub (.v 1) (.v 2)) (.v 21)) (.v 3)) (.v 4)) (.v 6))
private noncomputable def fr2205:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 23))) (.v 8))
private noncomputable def fr2206:FQ.R:=.le (.k 0) (.add (.add (.v 17) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr2207:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 17)) (.mul 2 (.v 2))) (.mul 2 (.v 21))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 24)))
private noncomputable def fr2208:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 18)) (.mul 5 (.v 0))) (.mul 28 (.v 19))) (.mul 6 (.v 1))) (.mul 12 (.v 12))) (.mul 6 (.v 9))) (.mul 87 (.v 10))) (.mul 9 (.v 20))) (.mul 8 (.v 21))) (.mul 4 (.v 13))) (.mul 2 (.v 3))) (.mul 21 (.v 14))) (.mul 4 (.v 22))) (.k 0)
private noncomputable def fr2209:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 4 (.v 10)) (.v 11)) (.mul 4 (.v 15))) (.v 8))
private noncomputable def fr2210:FQ.R:=.le (.k 0) (.add (.add (.v 18) (.mul 3 (.v 10))) (.v 7))
private noncomputable def fr2211:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.sub (.add (.v 2) (.mul 2 (.v 4))) (.v 15)) (.v 10)) (.v 1)) (.mul 2 (.v 3)))
private noncomputable def fr2212:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 18)) (.mul 2 (.v 2))) (.mul 2 (.v 21))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 23)))
private noncomputable def fr2213:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 18)) (.v 0)) (.mul 5 (.v 19))) (.v 1)) (.v 12)) (.mul 2 (.v 2))) (.v 9)) (.mul 16 (.v 10))) (.mul 4 (.v 20))) (.v 13)) (.v 3)) (.mul 2 (.add (.v 22) (.mul 2 (.v 21)))))
private noncomputable def fr2214:FQ.R:=.le (.k 0) (.add (.neg (.v 12)) (.v 13))
private noncomputable def fr2215:FQ.R:=.le (.k 0) (.add (.add (.add (.neg (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.v 12))
private noncomputable def fr2216:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.v 1) (.v 13)) (.v 2)) (.v 3)) (.v 4)) (.mul 2 (.v 10)))
private noncomputable def fr2217:FQ.R:=.le (.k 0) (.add (.add (.add (.mul 2 (.v 1)) (.mul 2 (.v 11))) (.mul 4 (.v 3))) (.v 9))
private noncomputable def fr2218:FQ.R:=.lt (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mul 25 (.v 14)) (.mul 5 (.v 0))) (.mul 28 (.v 15))) (.mul 6 (.v 1))) (.mul 12 (.v 13))) (.mul 6 (.v 7))) (.mul 87 (.v 11))) (.mul 9 (.v 16))) (.mul 8 (.v 17))) (.mul 4 (.v 18))) (.mul 2 (.v 3))) (.mul 21 (.v 8))) (.mul 4 (.v 19))) (.k 0)
private noncomputable def fr2219:FQ.R:=.le (.k 0) (.sub (.sub (.neg (.v 15)) (.v 20)) (.v 10))
private noncomputable def fr2220:FQ.R:=.le (.k 0) (.add (.add (.v 14) (.mul 3 (.v 11))) (.v 20))
private noncomputable def fr2221:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.sub (.sub (.neg (.k 4)) (.v 14)) (.mul 2 (.v 2))) (.mul 2 (.v 17))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 2 (.v 21)))
private noncomputable def fr2222:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.k 2)) (.v 13)) (.mul 2 (.v 10))) (.v 18))
private noncomputable def fr2223:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 4 (.v 14)) (.v 0)) (.mul 5 (.v 15))) (.v 1)) (.v 13)) (.mul 2 (.v 2))) (.v 7)) (.mul 16 (.v 11))) (.mul 4 (.v 16))) (.v 18)) (.v 3)) (.mul 2 (.add (.v 19) (.mul 2 (.v 17)))))
private noncomputable def fr2224:FQ.R:=.le (.k 0) (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.sub (.mul 83 (.v 14)) (.mul 15 (.v 0))) (.mul 93 (.v 15))) (.mul 22 (.v 1))) (.mul 27 (.v 13))) (.mul 13 (.v 2))) (.mul 22 (.v 7))) (.mul 299 (.v 11))) (.mul 48 (.v 16))) (.mul 48 (.v 17))) (.mul 5 (.v 18))) (.mul 8 (.v 3))) (.v 20)) (.mul 24 (.v 19)))
private noncomputable def fr2225:FQ.R:=.le (.k 0) (.add (.mul (-2) (.v 13)) (.v 2))
private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr27,fr26],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr27,fr26],[1,1]⟩,⟨[fr27,fr26],[1,1]⟩,⟨[fr1,fr0],[1,1]⟩,⟨[fr27,fr26],[1,1]⟩,⟨[fr1,fr0],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr1,fr0],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr27,fr26],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr27,fr26],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr0,fr1],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩,⟨[fr26,fr27],[1,1]⟩]
private theorem frk1:FQ.allOk 1 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr80,fr81],[1,1,1]⟩,⟨[fr0,fr80,fr81],[1,1,1]⟩,⟨[fr474,fr475],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr474,fr475],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr474,fr475],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr475,fr474],[1,1]⟩,⟨[fr1560,fr1561,fr1562],[2,1,1]⟩]
private theorem frk2:FQ.allOk 2 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩,⟨[fr49,fr79,fr80,fr76],[1,1,1,1]⟩,⟨[fr75,fr76,fr77,fr78],[1,1,2,1]⟩]
private theorem frk3:FQ.allOk 3 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr49,fr79,fr80,fr458,fr459],[1,1,1,1,1]⟩,⟨[fr186,fr76,fr460,fr461,fr55],[1,1,4,2,4]⟩,⟨[fr0,fr597,fr76,fr460,fr598],[4,1,1,4,2]⟩,⟨[fr49,fr79,fr80,fr458,fr459],[1,1,1,1,1]⟩,⟨[fr49,fr79,fr80,fr458,fr459],[1,1,1,1,1]⟩,⟨[fr49,fr79,fr80,fr458,fr459],[1,1,1,1,1]⟩,⟨[fr49,fr79,fr80,fr458,fr459],[1,1,1,1,1]⟩]
private theorem frk4:FQ.allOk 4 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr1486,fr1487,fr442,fr1488],[1,1,1,1]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩,⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩,⟨[fr200,fr201,fr69,fr202,fr203,fr204],[1,2,2,2,2,1]⟩,⟨[fr200,fr201,fr69,fr202,fr203,fr204],[1,2,2,2,2,1]⟩,⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩,⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩,⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩,⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩,⟨[fr49,fr50,fr51,fr52,fr53,fr54,fr55],[4,1,4,2,1,4,2]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr270,fr76,fr271,fr272,fr26,fr273,fr274,fr275],[2,4,4,1,2,4,4,1]⟩,⟨[fr270,fr76,fr271,fr272,fr26,fr273,fr274,fr275],[2,4,4,1,2,4,4,1]⟩,⟨[fr1124,fr814,fr442,fr1511,fr273,fr52,fr1512,fr1513],[1,1,4,1,4,3,4,4]⟩,⟨[fr0,fr687,fr688,fr202,fr1518,fr71,fr1519,fr1520],[4,1,1,4,1,3,4,4]⟩,⟨[fr270,fr76,fr271,fr272,fr26,fr273,fr274,fr275],[2,4,4,1,2,4,4,1]⟩,⟨[fr270,fr76,fr271,fr272,fr26,fr273,fr274,fr275],[2,4,4,1,2,4,4,1]⟩,⟨[fr270,fr76,fr271,fr272,fr26,fr273,fr274,fr275],[2,4,4,1,2,4,4,1]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr270,fr76,fr271,fr272,fr26,fr273,fr274,fr2039,fr2040],[2,4,4,1,2,4,4,4,1]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩,⟨[fr49,fr336,fr337,fr338,fr273,fr124,fr339,fr55,fr340,fr277,fr341],[16,4,3,16,8,6,16,10,1,8,2]⟩,⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩,⟨[fr49,fr427,fr428,fr429,fr430,fr431,fr19,fr339,fr53,fr432,fr433],[8,1,4,1,8,8,2,8,6,8,2]⟩,⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩,⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩,⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩,⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩,⟨[fr186,fr187,fr188,fr189,fr124,fr190,fr191,fr192,fr193],[1,4,1,8,2,8,6,8,2]⟩]
private theorem frk9:FQ.allOk 10 frc9=true:=by decide +kernel
private noncomputable def frc10:List FQ.C:=[⟨[fr270,fr420,fr273,fr421,fr422,fr423,fr424,fr425,fr426,fr129],[1,1,8,2,1,2,4,2,1,2]⟩,⟨[fr270,fr420,fr273,fr421,fr422,fr423,fr424,fr425,fr426,fr129],[1,1,8,2,1,2,4,2,1,2]⟩,⟨[fr186,fr1673,fr1674,fr1675,fr1522,fr1676,fr1677,fr1678,fr863,fr339,fr1679],[1,6,4,1,6,8,24,10,8,8,8]⟩,⟨[fr186,fr1673,fr1674,fr1675,fr1522,fr1676,fr1677,fr1678,fr863,fr339,fr1679],[1,6,4,1,6,8,24,10,8,8,8]⟩]
private theorem frk10:FQ.allOk 11 frc10=true:=by decide +kernel
private noncomputable def frc11:List FQ.C:=[⟨[fr1124,fr76,fr814,fr1409,fr1410,fr361,fr1411,fr1412,fr1413,fr1414],[1,1,1,4,1,12,2,4,4,2]⟩,⟨[fr75,fr1861,fr1522,fr30,fr1862,fr77,fr1863,fr1864,fr1865,fr1866,fr1867,fr1868],[1,1,1,6,6,4,2,1,2,1,2,1]⟩]
private theorem frk11:FQ.allOk 12 frc11=true:=by decide +kernel
private noncomputable def frc12:List FQ.C:=[⟨[fr270,fr1908,fr1909,fr1910,fr26,fr41,fr190,fr1911,fr1912,fr192,fr1913,fr1914],[4,2,6,2,2,6,6,1,2,6,1,2]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
private noncomputable def frc13:List FQ.C:=[⟨[fr75,fr441,fr442,fr443,fr296,fr444,fr445,fr446,fr447,fr448,fr115,fr449,fr172,fr450,fr451,fr65,fr452,fr84],[4,5,42,7,50,4,2,58,8,8,32,12,58,14,2,18,4,8]⟩,⟨[fr2,fr41,fr613,fr296,fr147,fr106,fr90,fr205,fr734,fr735,fr736,fr209,fr568,fr737,fr213,fr738],[2,254,53,5,53,14,252,248,12,212,53,40,238,192,18,24]⟩,⟨[fr2,fr129,fr58,fr6,fr59,fr60,fr62,fr1296,fr32,fr1297,fr222,fr1298,fr41,fr1299,fr1300,fr1234],[6,66,3,210,9,68,10,168,6,20,168,34,32,18,34,16]⟩,⟨[fr2,fr3,fr4,fr56,fr130,fr106,fr6,fr216,fr119,fr261,fr120,fr218,fr572,fr568,fr85,fr222,fr124,fr1642,fr1423,fr1643],[24,61,32,6,534,3,504,15,15,38,15,24,534,41,60,352,95,352,60,18]⟩,⟨[fr75,fr162,fr163,fr30,fr296,fr1834,fr1835,fr1836,fr1837,fr458,fr1838,fr68,fr1839,fr172,fr431,fr173,fr17,fr1840],[4,8,5,42,50,4,2,58,8,12,8,4,12,58,7,2,18,4]⟩]
private theorem frk13:FQ.allOk 19 frc13=true:=by decide +kernel
private noncomputable def frc14:List FQ.C:=[⟨[fr75,fr162,fr163,fr30,fr164,fr165,fr166,fr167,fr168,fr169,fr114,fr170,fr171,fr172,fr173,fr17,fr174,fr175,fr176],[7,37,5,42,8,16,2,58,8,1,16,11,8,54,2,18,12,8,29]⟩,⟨[fr200,fr353,fr202,fr354,fr355,fr356,fr357,fr358,fr359,fr360,fr361,fr362,fr6,fr363,fr364,fr320,fr365,fr366,fr367],[33,5,34,4,2,2,58,8,8,2,16,10,4,58,6,2,18,5,25]⟩,⟨[fr2,fr129,fr130,fr325,fr7,fr434,fr121,fr135,fr435,fr17,fr66,fr331,fr69,fr70,fr436,fr437,fr438,fr439,fr440,fr25],[1,320,640,7,126,341,6,640,320,3990,23,1022,534,119,320,1986,993,320,12,1002]⟩,⟨[fr2,fr129,fr58,fr6,fr59,fr177,fr178,fr453,fr65,fr66,fr331,fr69,fr70,fr454,fr183,fr455,fr160,fr456,fr457,fr25],[1,320,7,126,341,6,640,320,3350,23,1022,534,119,320,640,1346,993,320,12,1002]⟩,⟨[fr2,fr296,fr4,fr458,fr130,fr564,fr6,fr565,fr566,fr431,fr567,fr57,fr568,fr569,fr222,fr19,fr570,fr571,fr144,fr25],[10,96,108,56,168,17,60,4,8,204,32,121,38,32,32,12,128,32,6,2]⟩,⟨[fr2,fr4,fr106,fr130,fr564,fr6,fr565,fr566,fr577,fr578,fr57,fr568,fr579,fr580,fr124,fr19,fr581,fr582,fr583,fr25],[16,34,3,294,32,456,56,14,360,56,1,68,56,220,82,30,196,584,56,8]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr520,fr205,fr592,fr593,fr594,fr529,fr595,fr561,fr6,fr587,fr596,fr506,fr555],[4,8,8,8,70,154,252,27,100,27,12,200,42,12,156,24,208,34]⟩,⟨[fr2,fr129,fr130,fr1301,fr1302,fr524,fr1303,fr1296,fr30,fr32,fr1304,fr222,fr1305,fr41,fr1306,fr1307,fr1234,fr144],[3,33,84,3,32,3,4,66,3,6,8,66,16,17,6,16,7,6]⟩,⟨[fr2,fr145,fr296,fr3,fr325,fr7,fr434,fr107,fr108,fr468,fr1405,fr32,fr1406,fr1407,fr389,fr1386,fr1408,fr117],[6,42,102,168,3,210,9,68,10,168,42,6,20,134,92,18,34,16]⟩,⟨[fr2,fr4,fr5,fr106,fr6,fr216,fr60,fr62,fr1296,fr1420,fr85,fr222,fr1421,fr124,fr1299,fr1422,fr1423,fr1424,fr1234,fr74],[84,130,762,159,4032,217,1654,192,3678,52,208,3678,762,58,395,892,104,26,185,306]⟩,⟨[fr0,fr557,fr1466,fr1467,fr1468,fr30,fr1309,fr1469,fr1470,fr1471,fr1472,fr205,fr1473,fr1474,fr1475,fr1476,fr1477,fr1478,fr1479,fr1480],[54,58,14,36,15,126,11,92,6,168,8,32,168,36,16,56,16,4,8,6]⟩,⟨[fr0,fr557,fr1466,fr1467,fr1468,fr30,fr1309,fr1469,fr1470,fr1471,fr1472,fr205,fr1473,fr1474,fr1517,fr1476,fr1478,fr1480],[18,30,2,12,5,42,1,36,2,56,8,16,56,12,8,24,4,2]⟩,⟨[fr75,fr162,fr163,fr30,fr164,fr313,fr2098,fr2099,fr2100,fr1720,fr2101,fr458,fr2102,fr114,fr2103,fr6,fr2104,fr431,fr320,fr365],[2,8,5,34,2,50,4,2,2,58,8,12,8,4,12,4,58,11,2,18]⟩]
private theorem frk14:FQ.allOk 20 frc14=true:=by decide +kernel
private noncomputable def frc15:List FQ.C:=[⟨[fr2,fr56,fr57,fr58,fr6,fr59,fr60,fr61,fr62,fr63,fr64,fr65,fr66,fr67,fr68,fr69,fr70,fr71,fr72,fr73,fr74],[9,11,1530,8,294,20,40,380,14,1530,20,40,57,20,384,1246,281,760,20,20,18]⟩,⟨[fr2,fr3,fr4,fr56,fr106,fr482,fr6,fr483,fr484,fr485,fr486,fr207,fr487,fr488,fr489,fr222,fr124,fr490,fr491,fr492,fr25],[158,1214,638,712,379,499,3706,334,1996,334,500,6802,224,224,10500,4772,492,2180,224,74,444]⟩,⟨[fr760,fr115,fr827,fr613,fr49,fr828,fr90,fr202,fr829,fr830,fr71,fr831,fr832,fr361,fr833,fr834,fr835,fr836,fr837,fr838,fr839],[36,108,48,15,12,30,252,64,12,336,21,15,72,152,300,124,38,24,48,64,112]⟩,⟨[fr0,fr612,fr613,fr614,fr615,fr632,fr205,fr1107,fr85,fr1108,fr1109,fr361,fr90,fr637,fr769,fr623,fr626,fr65,fr1110,fr1111,fr1112],[32,2,1,26,2,1,42,8,52,2,52,6,1,1,8,10,52,25,4,8,4]⟩,⟨[fr2,fr1145,fr646,fr1146,fr56,fr1147,fr87,fr767,fr1148,fr1149,fr1150,fr30,fr1151,fr209,fr66,fr19,fr46,fr1152,fr1153],[18,104,186,186,50,29,546,692,26,692,784,104,186,32,242,126,47,52,104]⟩,⟨[fr0,fr28,fr310,fr1308,fr30,fr1309,fr1310,fr1311,fr520,fr1312,fr1313,fr769,fr1314,fr1315,fr53,fr1316,fr1317,fr1318,fr1319,fr1320],[18,10,14,5,42,1,8,36,8,2,56,8,56,12,2,16,8,4,8,10]⟩,⟨[fr2,fr145,fr467,fr1339,fr90,fr9,fr1340,fr12,fr1341,fr154,fr1342,fr1343,fr209,fr568,fr32,fr1344,fr471,fr124,fr1345],[8,11,11,2,252,50,100,50,12,200,11,200,66,40,12,24,156,73,50]⟩,⟨[fr2,fr114,fr145,fr467,fr1339,fr90,fr1363,fr149,fr150,fr152,fr153,fr154,fr1342,fr442,fr767,fr471,fr1364,fr402,fr1306,fr1365,fr1331],[50,114,28,254,15,966,40,25,594,25,46,1188,28,84,184,1076,226,321,34,343,184]⟩,⟨[fr2,fr114,fr145,fr467,fr1339,fr90,fr1363,fr149,fr150,fr152,fr153,fr154,fr1342,fr442,fr767,fr471,fr1364,fr402,fr1366,fr1365,fr1331],[50,114,28,254,15,966,23,42,628,42,46,1188,28,84,184,1076,226,338,34,360,184]⟩,⟨[fr2,fr145,fr296,fr3,fr6,fr131,fr260,fr262,fr468,fr1415,fr1358,fr229,fr471,fr1359,fr402,fr1299,fr1416,fr1417,fr1418,fr117,fr1419],[99,218,161,605,1890,57,984,90,2052,84,218,336,1180,218,477,51,597,168,42,42,54]⟩,⟨[fr0,fr687,fr458,fr863,fr1429,fr296,fr1430,fr1431,fr1432,fr1433,fr1434,fr1435,fr85,fr1436,fr376,fr1437,fr1438,fr1439,fr1440,fr1319,fr1441],[56,51,240,224,18,168,14,108,8,204,8,51,32,180,129,22,64,16,4,6,4]⟩,⟨[fr2,fr1326,fr613,fr296,fr3,fr147,fr106,fr90,fr1327,fr149,fr150,fr152,fr153,fr1328,fr736,fr767,fr19,fr1306,fr1330,fr1331,fr1389],[2,190,54,74,46,54,15,210,13,4,108,4,10,216,54,16,30,22,58,16,12]⟩,⟨[fr0,fr687,fr458,fr863,fr1429,fr296,fr1430,fr1431,fr1432,fr1433,fr1434,fr1435,fr85,fr1436,fr376,fr1514,fr1438,fr1440,fr1515],[18,14,76,58,5,42,1,36,2,56,8,14,16,46,32,8,24,4,2]⟩,⟨[fr2,fr114,fr145,fr296,fr3,fr6,fr131,fr260,fr262,fr468,fr1415,fr1358,fr229,fr471,fr1359,fr402,fr1183,fr1416,fr1417,fr1418],[15,18,35,50,92,252,6,156,12,306,18,35,66,166,35,87,3,99,30,9]⟩,⟨[fr1486,fr1521,fr557,fr1522,fr1523,fr1524,fr32,fr1525,fr1526,fr1371,fr524,fr1527,fr1528,fr1529,fr87,fr554,fr1530,fr1531,fr1378,fr1532],[118,32,50,28,32,11,126,1,10,80,10,6,128,32,8,22,16,42,8,8]⟩,⟨[fr1124,fr1577,fr1578,fr296,fr1579,fr1580,fr1581,fr1582,fr1583,fr76,fr1584,fr1585,fr1586,fr1522,fr524,fr115,fr1587,fr1588,fr1589],[3,104,10,84,4,112,29,16,3,32,24,16,124,25,36,36,8,16,88]⟩,⟨[fr1124,fr1563,fr1598,fr30,fr1599,fr1600,fr1601,fr1602,fr1603,fr1604,fr1605,fr1606,fr1572,fr47,fr45,fr1607,fr1608,fr1587,fr1609,fr1610],[16,47,5,42,2,58,8,16,8,9,3,8,6,18,106,8,2,4,8,8]⟩,⟨[fr2,fr3,fr57,fr1997,fr7,fr119,fr1998,fr1999,fr120,fr2000,fr399,fr2001,fr401,fr222,fr124,fr19,fr20,fr223,fr2002,fr308,fr25],[25,95,420,61,68,111,244,61,111,20,510,80,80,142,35,30,208,448,80,137,142]⟩,⟨[fr2,fr3,fr4,fr56,fr106,fr2049,fr2050,fr2051,fr2052,fr2053,fr47,fr2054,fr2055,fr2056,fr2057,fr574,fr124,fr41,fr2058,fr2059,fr144],[16,208,12,256,340,398,504,584,504,11,398,96,1168,1592,1008,460,64,1019,692,16,148]⟩,⟨[fr2,fr3,fr57,fr1997,fr7,fr119,fr1998,fr1999,fr120,fr2000,fr399,fr2001,fr401,fr222,fr124,fr19,fr20,fr223,fr2002,fr308,fr25],[25,95,420,61,68,111,244,61,111,20,510,80,80,142,35,30,208,448,80,137,142]⟩,⟨[fr276,fr277,fr493,fr130,fr520,fr521,fr1990,fr205,fr527,fr1776,fr2135,fr2136,fr2137,fr769,fr313,fr561,fr587,fr17,fr2029,fr2138,fr2139,fr2140],[8,16,2,50,130,108,10,252,16,57,12,212,16,16,64,116,200,87,212,8,90,24]⟩,⟨[fr2,fr296,fr4,fr56,fr458,fr130,fr342,fr2053,fr343,fr431,fr316,fr57,fr442,fr568,fr2160,fr90,fr350,fr2161,fr2162,fr144],[70,1000,505,42,316,360,357,375,68,1392,176,130,8,250,176,714,176,86,4,56]⟩,⟨[fr276,fr277,fr493,fr520,fr1773,fr521,fr205,fr85,fr1915,fr585,fr1776,fr554,fr1081,fr1916,fr1851,fr561,fr87,fr1993,fr47,fr2186,fr2187,fr990],[2,4,8,20,8,2,178,168,5,6,13,6,8,178,4,14,24,120,32,120,20,6]⟩]
private theorem frk15:FQ.allOk 21 frc15=true:=by decide +kernel
private noncomputable def frc16:List FQ.C:=[⟨[fr2,fr3,fr129,fr56,fr58,fr6,fr59,fr177,fr178,fr179,fr180,fr65,fr181,fr182,fr124,fr19,fr68,fr125,fr183,fr184,fr160,fr185],[4,20,13,88,2,84,8,4,104,16,13,32,16,76,26,12,24,39,44,16,84,13]⟩,⟨[fr2,fr3,fr129,fr56,fr130,fr194,fr195,fr178,fr196,fr197,fr198,fr181,fr182,fr19,fr65,fr69,fr70,fr183,fr199,fr160,fr185,fr144],[15,57,153,422,252,24,12,646,48,153,96,48,106,18,282,340,104,588,48,419,153,12]⟩,⟨[fr2,fr3,fr4,fr5,fr106,fr6,fr216,fr90,fr217,fr218,fr219,fr220,fr111,fr65,fr221,fr222,fr19,fr223,fr224,fr225,fr118,fr226],[307,2525,3496,925,826,21924,832,15860,2464,1044,14110,432,925,864,432,7814,66,6572,432,2475,925,156]⟩,⟨[fr2,fr3,fr4,fr5,fr106,fr6,fr216,fr90,fr217,fr261,fr218,fr219,fr220,fr298,fr65,fr221,fr222,fr223,fr224,fr225,fr118,fr226],[168,1164,2022,502,329,9744,365,7818,916,396,464,6518,272,251,544,272,3092,3632,272,1022,251,66]⟩,⟨[fr2,fr145,fr467,fr56,fr7,fr90,fr107,fr108,fr468,fr110,fr469,fr442,fr66,fr470,fr471,fr402,fr19,fr198,fr472,fr473,fr116,fr117],[5,5,26,47,84,17,37,4,102,16,5,49,19,16,89,47,6,26,10,9,16,46]⟩,⟨[fr2,fr3,fr4,fr5,fr106,fr6,fr216,fr90,fr217,fr218,fr219,fr220,fr111,fr65,fr221,fr222,fr19,fr223,fr224,fr225,fr118,fr226],[307,2525,3496,925,826,21924,832,15860,2464,1044,14110,432,925,864,432,7814,66,6572,432,2475,925,156]⟩,⟨[fr2,fr3,fr4,fr5,fr106,fr6,fr216,fr90,fr217,fr261,fr218,fr219,fr220,fr298,fr65,fr221,fr222,fr223,fr224,fr225,fr118,fr226],[168,1164,2022,502,329,9744,365,7818,916,396,464,6518,272,251,544,272,3092,3632,272,1022,251,66]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr205,fr442,fr527,fr528,fr529,fr530,fr531,fr502,fr532,fr229,fr504,fr524,fr190,fr506,fr533,fr534,fr510],[418,836,73,836,3306,2754,2086,1250,57,142,4148,568,779,568,114,2854,840,318,738,568,980,349]⟩,⟨[fr276,fr277,fr278,fr19,fr546,fr130,fr547,fr548,fr485,fr549,fr550,fr531,fr542,fr551,fr552,fr553,fr554,fr45,fr290,fr533,fr555,fr556],[15,30,30,17,7,63,35,76,35,3,104,12,106,1,12,76,27,20,70,12,21,5]⟩,⟨[fr2,fr3,fr4,fr130,fr6,fr216,fr119,fr7,fr261,fr120,fr218,fr572,fr64,fr57,fr573,fr574,fr124,fr19,fr575,fr576,fr144,fr25],[10,38,108,204,168,9,8,92,55,8,8,204,32,62,32,32,14,12,128,32,6,2]⟩,⟨[fr276,fr277,fr278,fr599,fr600,fr6,fr601,fr602,fr603,fr604,fr205,fr32,fr605,fr606,fr607,fr520,fr608,fr609,fr610,fr611],[10,20,20,104,5,84,4,112,36,16,32,32,56,16,156,28,5,8,16,88]⟩,⟨[fr0,fr612,fr613,fr614,fr615,fr632,fr205,fr633,fr634,fr635,fr636,fr296,fr637,fr202,fr623,fr638,fr19,fr100,fr639,fr640,fr641,fr642],[80,10,233,233,688,50,588,28,764,1022,112,224,233,144,382,112,23,192,20,56,112,606]⟩,⟨[fr0,fr687,fr458,fr688,fr202,fr689,fr32,fr313,fr690,fr691,fr692,fr693,fr6,fr694,fr695,fr696,fr671,fr697,fr698,fr699],[18,17,3,17,16,5,42,104,2,56,8,17,16,62,50,8,83,4,8,8]⟩,⟨[fr0,fr643,fr277,fr739,fr740,fr145,fr32,fr741,fr7,fr90,fr742,fr743,fr744,fr678,fr721,fr288,fr745,fr746,fr747,fr748],[10,9,18,51,18,18,9,18,63,56,3,54,18,17,12,3,7,1,6,5]⟩,⟨[fr760,fr798,fr68,fr785,fr799,fr205,fr202,fr800,fr801,fr802,fr789,fr803,fr804,fr805,fr53,fr191,fr806,fr807,fr808,fr809,fr810],[96,2,96,29,26,252,128,12,332,48,29,70,48,288,98,67,24,48,6,8,48]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr205,fr906,fr907,fr71,fr789,fr908,fr909,fr793,fr812,fr304,fr366,fr796,fr910,fr797],[22,18,36,6,36,36,99,126,6,108,81,36,9,102,95,24,117,9,10,12,22]⟩,⟨[fr760,fr115,fr827,fr613,fr828,fr90,fr829,fr830,fr911,fr831,fr832,fr912,fr913,fr53,fr914,fr46,fr836,fr915,fr916,fr838,fr839],[66,72,26,66,20,168,8,224,6,66,229,209,6,258,8,28,16,32,9,10,42]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr205,fr906,fr907,fr71,fr789,fr908,fr909,fr917,fr812,fr304,fr366,fr796,fr910,fr797],[22,18,36,6,36,36,99,126,6,108,81,36,9,7,95,24,117,9,10,12,22]⟩,⟨[fr760,fr798,fr53,fr785,fr814,fr959,fr799,fr205,fr800,fr801,fr960,fr802,fr789,fr803,fr804,fr47,fr806,fr807,fr808,fr961,fr810],[160,6,191,194,34,162,47,546,26,656,566,80,194,138,80,150,40,80,168,12,80]⟩,⟨[fr276,fr277,fr493,fr494,fr646,fr130,fr496,fr229,fr986,fr648,fr987,fr586,fr561,fr504,fr524,fr988,fr989,fr657,fr990,fr510],[32,64,1,64,12,98,12,252,12,214,12,108,47,166,6,16,32,43,24,64]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr6,fr1022,fr1023,fr715,fr1024,fr1025,fr1026,fr723,fr1027,fr724,fr988,fr1028,fr1029,fr1030],[15,30,6,30,9,4,15,126,6,6,75,9,10,8,58,9,101,9,10,19,1]⟩,⟨[fr0,fr687,fr688,fr311,fr296,fr1113,fr57,fr1114,fr1115,fr17,fr1116,fr1117,fr1118,fr1119,fr1120,fr1121,fr71,fr361,fr545,fr1122,fr697,fr1123],[32,3,3,16,32,10,84,4,112,36,16,3,16,24,16,124,25,18,176,8,8,16]⟩,⟨[fr0,fr612,fr613,fr614,fr615,fr90,fr205,fr1137,fr1138,fr542,fr1139,fr1140,fr623,fr1141,fr626,fr19,fr100,fr881,fr1142,fr640,fr1143,fr1144],[128,20,37,37,4,336,664,16,408,128,64,37,76,64,356,195,24,52,32,32,64,16]⟩,⟨[fr760,fr115,fr827,fr613,fr828,fr90,fr829,fr830,fr71,fr831,fr769,fr832,fr833,fr914,fr52,fr1219,fr836,fr1220,fr1221,fr915,fr838,fr839],[248,648,248,85,180,1512,72,2016,163,85,40,432,1820,840,8,632,144,40,20,248,512,800]⟩,⟨[fr2,fr145,fr296,fr3,fr325,fr7,fr434,fr9,fr10,fr12,fr13,fr1289,fr1290,fr1291,fr32,fr1292,fr1293,fr376,fr436,fr1294,fr1295,fr144],[24,130,236,498,1,546,5,40,260,40,26,520,130,40,6,32,398,268,120,40,20,122]⟩,⟨[fr2,fr1326,fr613,fr3,fr147,fr106,fr90,fr1327,fr149,fr150,fr152,fr153,fr1328,fr736,fr1291,fr32,fr1329,fr65,fr1330,fr1331,fr1332,fr144],[24,398,130,100,162,1,546,5,40,260,40,26,520,130,40,6,32,32,120,40,20,122]⟩,⟨[fr2,fr145,fr3,fr6,fr131,fr9,fr1356,fr12,fr1357,fr1289,fr769,fr1358,fr1291,fr442,fr1292,fr471,fr1359,fr402,fr1360,fr1361,fr1362],[4,12,44,84,1,7,42,7,4,84,16,12,8,4,4,36,28,23,19,8,4]⟩,⟨[fr0,fr687,fr71,fr1367,fr1368,fr32,fr1369,fr1370,fr1371,fr524,fr1372,fr1373,fr1374,fr1291,fr1375,fr1376,fr863,fr1377,fr1378,fr1379,fr1380],[36,1,24,1,10,84,2,16,72,16,4,112,1,16,108,20,3,32,16,8,16]⟩,⟨[fr2,fr1326,fr613,fr3,fr147,fr90,fr1327,fr149,fr150,fr152,fr153,fr1328,fr736,fr1291,fr442,fr767,fr1329,fr402,fr1330,fr1331,fr1332],[16,249,84,64,84,336,4,21,168,21,16,336,84,18,2,14,16,85,83,32,9]⟩,⟨[fr2,fr145,fr467,fr458,fr7,fr1381,fr149,fr1382,fr152,fr1383,fr154,fr1384,fr1385,fr1343,fr209,fr568,fr767,fr471,fr1386,fr1387,fr1388,fr1389],[22,41,41,17,420,8,89,228,89,20,456,56,41,468,114,86,112,292,2,156,28,12]⟩,⟨[fr2,fr114,fr145,fr296,fr3,fr6,fr131,fr9,fr1356,fr12,fr1357,fr1289,fr1456,fr1457,fr87,fr471,fr1458,fr402,fr1360,fr1361,fr1459,fr1460],[15,18,34,37,91,252,6,3,156,3,12,306,12,34,60,170,34,90,96,36,6,3]⟩,⟨[fr0,fr687,fr458,fr863,fr1489,fr689,fr32,fr1490,fr1491,fr1492,fr1433,fr676,fr1493,fr1494,fr1495,fr152,fr1496,fr1497,fr1498,fr1499,fr1500,fr1501],[7104,1015,3251,2648,1015,1210,14196,1466,11208,676,12976,1168,1015,1168,11588,3012,2384,6224,1568,1168,64,1220]⟩,⟨[fr2,fr145,fr56,fr6,fr483,fr485,fr177,fr1289,fr1390,fr469,fr66,fr1392,fr471,fr124,fr19,fr881,fr1559,fr69,fr1185,fr1395,fr144],[5,40,1,84,8,8,4,225,16,40,19,16,89,149,6,80,289,123,8,16,4]⟩,⟨[fr1124,fr1563,fr311,fr296,fr1564,fr313,fr1565,fr1566,fr1567,fr1568,fr1569,fr46,fr1570,fr1571,fr1572,fr53,fr1573,fr1172,fr1574,fr1575,fr1576],[6,22,36,2,7,26,4,4,2,56,8,18,6,12,36,5,8,2,4,8,28]⟩,⟨[fr2,fr145,fr56,fr325,fr7,fr119,fr120,fr121,fr154,fr1590,fr1555,fr6,fr156,fr442,fr66,fr1557,fr19,fr331,fr1558,fr480,fr160],[2,101,304,26,252,5,5,12,332,358,48,78,101,76,70,48,96,2,24,48,262]⟩,⟨[fr1124,fr1563,fr1598,fr30,fr296,fr1611,fr1612,fr1613,fr1614,fr1615,fr1602,fr1616,fr1572,fr71,fr554,fr53,fr1617,fr1618,fr1619,fr1620,fr1621],[16,82,29,304,370,8,8,16,262,16,16,52,196,18,48,25,42,4,16,54,2]⟩]
private theorem frk16:FQ.allOk 22 frc16=true:=by decide +kernel
private noncomputable def frc17:List FQ.C:=[⟨[fr2,fr145,fr3,fr467,fr7,fr90,fr1692,fr108,fr1179,fr1693,fr469,fr442,fr66,fr1694,fr19,fr20,fr1183,fr1695,fr473,fr1696,fr1187,fr1691],[40,106,95,113,672,628,132,32,816,128,219,256,57,128,48,617,226,146,520,128,218,113]⟩,⟨[fr81,fr1563,fr311,fr1717,fr32,fr313,fr1718,fr1719,fr1720,fr1721,fr1722,fr202,fr1723,fr1724,fr1725,fr1726,fr53,fr1727,fr365,fr1728,fr404,fr1729],[4,13,10,10,76,112,2,4,112,4,16,44,18,24,4,110,8,6,36,3,2,1]⟩,⟨[fr26,fr368,fr162,fr1730,fr296,fr32,fr1731,fr1732,fr1582,fr1733,fr458,fr1734,fr1735,fr77,fr524,fr115,fr1736,fr1737,fr1738,fr1739],[24,9,16,10,84,176,4,112,16,9,32,16,100,10,36,48,47,28,16,9]⟩,⟨[fr2,fr3,fr129,fr130,fr6,fr1740,fr14,fr1582,fr345,fr442,fr1741,fr580,fr19,fr376,fr69,fr1742,fr70,fr347,fr1737,fr1743,fr1744,fr1745],[15,57,153,252,724,12,646,48,153,96,48,106,18,216,340,60,104,30,588,48,57,153]⟩,⟨[fr2,fr3,fr4,fr130,fr106,fr6,fr7,fr119,fr261,fr120,fr218,fr572,fr329,fr1942,fr1943,fr19,fr20,fr1847,fr1944,fr1945],[2,10,18,52,1,42,36,4,15,4,2,52,8,8,4,6,16,4,8,2]⟩,⟨[fr2,fr3,fr4,fr130,fr106,fr6,fr483,fr1664,fr485,fr486,fr1666,fr122,fr57,fr1986,fr489,fr1943,fr124,fr19,fr1987,fr1988,fr1989],[198,946,2968,5020,94,3244,344,1333,344,220,5020,688,1353,688,4620,680,158,408,688,246,8]⟩,⟨[fr2,fr3,fr4,fr130,fr6,fr216,fr119,fr260,fr261,fr120,fr262,fr572,fr1994,fr1995,fr1943,fr124,fr19,fr20,fr1847,fr1996,fr117,fr25],[60,228,221,1224,1008,58,178,232,279,178,48,1224,192,192,164,84,72,455,28,192,152,164]⟩,⟨[fr276,fr277,fr2017,fr2018,fr2019,fr6,fr2020,fr7,fr2021,fr2022,fr1313,fr2023,fr2024,fr2025,fr53,fr2026,fr2027,fr2028,fr603,fr2029,fr2030,fr2031],[2,4,9,16,9,84,18,112,32,4,112,16,2,6,44,18,16,110,36,18,1,12]⟩,⟨[fr2,fr3,fr129,fr56,fr58,fr6,fr59,fr90,fr302,fr219,fr2032,fr180,fr65,fr221,fr222,fr124,fr19,fr68,fr125,fr2033,fr2034,fr2035],[4,20,13,4,2,84,8,168,4,104,16,13,32,16,76,26,12,24,39,44,16,13]⟩,⟨[fr2,fr3,fr129,fr56,fr130,fr194,fr90,fr2036,fr219,fr2037,fr197,fr198,fr221,fr222,fr19,fr65,fr69,fr70,fr2033,fr2038,fr2035,fr144],[15,57,153,3,252,24,838,12,646,48,153,96,48,106,18,282,340,104,588,48,153,12]⟩,⟨[fr276,fr277,fr493,fr130,fr520,fr1773,fr205,fr1915,fr1923,fr593,fr1776,fr152,fr529,fr1925,fr1851,fr2005,fr561,fr587,fr2061,fr1857,fr2008,fr990,fr555],[28,56,2,55,159,26,252,17,51,124,43,51,12,212,56,28,67,180,18,212,14,24,4]⟩,⟨[fr2,fr3,fr4,fr130,fr106,fr6,fr7,fr119,fr261,fr120,fr218,fr572,fr329,fr1942,fr1943,fr19,fr20,fr1847,fr1944,fr1945],[2,10,18,52,1,42,36,4,15,4,2,52,8,8,4,6,16,4,8,2]⟩,⟨[fr2,fr3,fr4,fr130,fr106,fr6,fr483,fr1664,fr485,fr486,fr1666,fr122,fr57,fr1986,fr489,fr1943,fr124,fr19,fr1987,fr1988,fr1989],[198,946,2968,5020,94,3244,344,1333,344,220,5020,688,1353,688,4620,680,158,408,688,246,8]⟩,⟨[fr2,fr4,fr56,fr458,fr482,fr1301,fr2062,fr2063,fr565,fr524,fr2064,fr431,fr2065,fr57,fr1343,fr209,fr568,fr2066,fr85,fr2067,fr2068,fr2069],[70,591,42,972,88,918,352,357,330,918,68,1392,176,349,3320,1432,250,176,714,172,176,4]⟩,⟨[fr2,fr4,fr56,fr482,fr1301,fr2062,fr2063,fr565,fr524,fr2064,fr1901,fr2077,fr57,fr1343,fr209,fr568,fr1904,fr85,fr124,fr2078,fr2079,fr2080],[70,591,42,262,990,1048,357,504,990,68,1392,176,349,3608,1228,250,176,714,420,1564,176,4]⟩,⟨[fr2,fr3,fr4,fr130,fr6,fr216,fr119,fr260,fr261,fr120,fr262,fr572,fr1994,fr1995,fr1943,fr124,fr19,fr20,fr1847,fr1996,fr117,fr25],[60,228,221,1224,1008,58,178,232,279,178,48,1224,192,192,164,84,72,455,28,192,152,164]⟩,⟨[fr2,fr3,fr56,fr106,fr130,fr1301,fr1302,fr2129,fr524,fr2130,fr2131,fr2132,fr442,fr2044,fr2133,fr85,fr266,fr19,fr41,fr2078,fr2134,fr144],[10,50,10,5,146,48,210,16,48,10,260,40,98,210,40,32,174,30,15,126,40,154]⟩,⟨[fr276,fr277,fr493,fr130,fr1773,fr1990,fr205,fr85,fr527,fr528,fr1776,fr529,fr114,fr1851,fr313,fr2141,fr561,fr229,fr2142,fr2143,fr2144,fr1610,fr2145],[8,16,10,428,370,51,360,404,16,225,217,60,730,16,164,8,130,450,48,4,29,160,10]⟩,⟨[fr276,fr277,fr493,fr130,fr520,fr1773,fr205,fr527,fr1776,fr2135,fr2136,fr2137,fr2023,fr1291,fr561,fr2166,fr2167,fr524,fr2029,fr2168,fr2030,fr2169,fr510],[108,216,33,998,56,67,1008,306,67,48,1278,24,192,216,199,192,662,234,46,90,108,381,93]⟩,⟨[fr276,fr277,fr493,fr130,fr1773,fr557,fr205,fr1915,fr442,fr1776,fr2170,fr114,fr2171,fr90,fr92,fr561,fr2172,fr1993,fr524,fr2173,fr2174,fr2175,fr510],[6,12,16,168,204,86,294,41,48,13,14,360,56,232,12,68,56,56,30,224,6,44,8]⟩,⟨[fr2,fr3,fr4,fr130,fr6,fr216,fr119,fr7,fr261,fr120,fr218,fr572,fr64,fr57,fr573,fr574,fr124,fr19,fr575,fr576,fr144,fr25],[10,38,108,204,168,9,8,92,55,8,8,204,32,62,32,32,14,12,128,32,6,2]⟩,⟨[fr276,fr277,fr493,fr1773,fr521,fr205,fr1915,fr442,fr1776,fr2170,fr2176,fr2177,fr2178,fr561,fr2179,fr2180,fr47,fr524,fr2181,fr2182,fr2183,fr2175,fr510],[4,8,9,10,1,168,22,238,32,8,206,32,4,39,32,138,54,18,100,334,2,24,4]⟩,⟨[fr276,fr277,fr493,fr130,fr1773,fr521,fr557,fr205,fr1923,fr528,fr152,fr529,fr114,fr2184,fr1851,fr90,fr769,fr561,fr87,fr2142,fr524,fr2185,fr2143],[2,12,2,9,14,2,17,26,9,4,9,2,52,8,4,14,8,10,4,24,6,24,4]⟩,⟨[fr276,fr277,fr124,fr32,fr2020,fr57,fr2215,fr2216,fr2217,fr524,fr2218,fr2219,fr2137,fr2024,fr2220,fr47,fr152,fr2186,fr2221,fr2222,fr2223,fr2224,fr2225],[108,216,114,861,10,295,162,256,10,162,41,573,216,108,576,190,41,8,54,117,22,5,19]⟩]
private theorem frk17:FQ.allOk 22 frc17=true:=by decide +kernel
private noncomputable def frc18:List FQ.C:=[⟨[fr26,fr28,fr29,fr30,fr31,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46,fr47,fr48],[12,36,8,104,8,18,11,6,16,6,23,2,104,8,16,8,12,8,48,18,34,8]⟩,⟨[fr2,fr4,fr5,fr56,fr6,fr106,fr7,fr8,fr107,fr108,fr109,fr110,fr111,fr17,fr112,fr113,fr41,fr69,fr114,fr115,fr116,fr117,fr118],[1,36,19,13,80,3,42,6,8,2,80,8,19,16,8,8,5,26,12,11,8,8,19]⟩,⟨[fr2,fr145,fr3,fr146,fr147,fr90,fr148,fr149,fr150,fr151,fr152,fr153,fr154,fr155,fr156,fr157,fr19,fr20,fr158,fr159,fr160,fr161,fr25],[30,50,114,121,42,504,80,140,320,17,140,24,612,96,92,96,36,299,508,96,178,42,184]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr216,fr119,fr260,fr261,fr120,fr262,fr263,fr264,fr259,fr265,fr266,fr19,fr20,fr267,fr268,fr117,fr269,fr25],[30,114,67,42,504,80,140,320,63,140,24,612,96,21,96,100,36,253,608,96,178,21,184]⟩,⟨[fr276,fr277,fr278,fr279,fr280,fr281,fr282,fr283,fr284,fr285,fr53,fr286,fr287,fr288,fr41,fr45,fr289,fr290,fr291,fr292,fr293,fr294,fr295],[30,186,186,99,714,410,63,12,842,357,98,28,126,12,919,692,410,1026,11,357,2,130,49]⟩,⟨[fr2,fr296,fr4,fr5,fr6,fr106,fr7,fr8,fr205,fr11,fr297,fr14,fr110,fr298,fr17,fr66,fr299,fr113,fr69,fr300,fr213,fr128,fr301],[62,2,1194,522,1580,26,1764,72,796,144,84,1580,144,261,288,266,144,136,96,144,110,261,8]⟩,⟨[fr26,fr28,fr310,fr311,fr296,fr312,fr313,fr57,fr37,fr314,fr315,fr316,fr317,fr46,fr318,fr44,fr319,fr320,fr17,fr321,fr322,fr323,fr324],[36,126,54,20,264,15,126,96,15,6,264,24,54,56,24,24,28,96,54,14,24,54,4]⟩,⟨[fr2,fr3,fr129,fr58,fr342,fr343,fr178,fr387,fr388,fr389,fr390,fr90,fr65,fr331,fr69,fr70,fr391,fr392,fr393,fr160,fr394,fr395,fr25],[128,1064,6822,354,2719,448,16512,160,6822,19608,160,5438,1468,10176,10548,2069,4902,16604,160,8576,6822,68,9644]⟩,⟨[fr2,fr3,fr129,fr56,fr396,fr397,fr398,fr399,fr400,fr303,fr198,fr401,fr205,fr222,fr402,fr19,fr69,fr403,fr404,fr405,fr308,fr406,fr407],[9775,35881,64881,62140,118040,46032,8768,242074,27488,64881,54976,27488,92064,88290,66524,5094,45508,43254,180956,27488,57973,64881,316]⟩,⟨[fr26,fr28,fr310,fr202,fr408,fr296,fr409,fr57,fr37,fr410,fr411,fr412,fr413,fr361,fr414,fr44,fr415,fr320,fr365,fr416,fr417,fr418,fr419],[12,42,18,88,5,42,14,8,5,2,88,8,18,56,8,8,28,32,18,8,12,18,20]⟩,⟨[fr2,fr3,fr4,fr5,fr56,fr6,fr7,fr90,fr205,fr462,fr297,fr14,fr463,fr111,fr442,fr464,fr113,fr402,fr19,fr68,fr465,fr466,fr128],[5,19,54,7,1,102,84,60,90,2,4,102,16,5,122,16,16,66,6,2,44,16,5]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr216,fr119,fr260,fr261,fr120,fr262,fr263,fr264,fr259,fr265,fr266,fr19,fr20,fr267,fr268,fr117,fr269,fr25],[30,114,67,42,504,80,140,320,63,140,24,612,96,21,96,100,36,253,608,96,178,21,184]⟩,⟨[fr276,fr277,fr278,fr279,fr280,fr281,fr282,fr283,fr284,fr285,fr53,fr286,fr205,fr100,fr288,fr41,fr45,fr289,fr290,fr292,fr293,fr294,fr295],[60,120,120,198,1214,776,126,24,1552,607,152,56,252,82,24,1706,1252,524,1668,607,4,260,76]⟩,⟨[fr2,fr296,fr4,fr5,fr6,fr106,fr7,fr8,fr205,fr11,fr297,fr14,fr110,fr298,fr17,fr66,fr299,fr113,fr69,fr300,fr213,fr128,fr301],[62,2,1194,522,1580,26,1764,72,796,144,84,1580,144,261,288,266,144,136,96,144,110,261,8]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr495,fr521,fr557,fr85,fr558,fr229,fr559,fr288,fr560,fr514,fr205,fr561,fr6,fr562,fr563,fr506,fr517,fr519],[34,68,54,68,630,798,150,20,2058,17,32,4,4,98,8,815,182,210,8,1148,60,8,16]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr557,fr584,fr85,fr558,fr585,fr511,fr554,fr560,fr114,fr514,fr586,fr561,fr6,fr587,fr516,fr588,fr506,fr517],[6,12,44,12,620,12,5,1260,15,12,48,12,60,1052,24,40,1012,48,804,24,108,36,24]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr814,fr90,fr815,fr816,fr817,fr229,fr818,fr819,fr820,fr191,fr366,fr794,fr821,fr822,fr823,fr824,fr825,fr826],[156,62,124,94,124,299,294,14,352,40,173,40,598,249,206,31,20,40,31,6,8,46,54]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr849,fr850,fr787,fr71,fr789,fr851,fr840,fr852,fr603,fr273,fr0,fr847,fr853,fr825,fr848],[116,6,80,2,80,29,110,34,2,36,87,29,8,148,68,94,504,116,38,4,66,42]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr712,fr874,fr875,fr876,fr877,fr878,fr542,fr879,fr65,fr880,fr881,fr882,fr883,fr884,fr885,fr733],[18,286,6,286,110,110,125,6,108,110,24,536,250,374,150,28,440,23,114,12,126]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr899,fr900,fr767,fr901,fr902,fr71,fr903,fr891,fr904,fr905,fr812,fr366,fr794,fr896,fr838,fr839],[12,10,20,36,20,16,3,36,5,84,4,112,9,4,3,28,128,16,5,8,16,32,12]⟩,⟨[fr276,fr277,fr278,fr659,fr556,fr557,fr130,fr281,fr969,fr970,fr284,fr971,fr972,fr878,fr205,fr756,fr288,fr973,fr974,fr609,fr291,fr975],[1710,3420,3420,2640,2640,1386,7148,2222,1804,684,8550,2640,4590,1596,3608,5834,684,4219,3520,4538,2053,114]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr76,fr87,fr202,fr1049,fr858,fr71,fr891,fr860,fr1050,fr0,fr366,fr1047,fr896,fr1051,fr1052,fr825],[60,20,40,36,40,16,55,58,84,24,4,112,135,55,154,130,174,10,8,16,30,16,44]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr76,fr288,fr767,fr202,fr1060,fr902,fr71,fr891,fr90,fr905,fr812,fr893,fr366,fr894,fr896,fr1052,fr872],[16,20,40,36,40,8,13,12,24,84,56,4,112,3,13,8,100,12,16,12,8,8,4,12]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr76,fr87,fr202,fr1049,fr858,fr71,fr891,fr90,fr1050,fr881,fr366,fr1047,fr894,fr896,fr1051,fr825,fr872],[232,120,240,216,240,88,271,570,504,8,24,672,627,271,8,666,810,62,40,8,88,66,40,96]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr87,fr202,fr1049,fr858,fr71,fr891,fr90,fr1064,fr1065,fr52,fr366,fr1067,fr894,fr896,fr1051,fr825,fr872],[464,240,480,432,480,176,137,1008,16,48,1344,39,137,16,1620,288,480,124,80,16,176,132,80,192]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr288,fr767,fr202,fr1060,fr902,fr71,fr891,fr908,fr90,fr1079,fr812,fr69,fr366,fr894,fr896,fr1080,fr872],[3,5,10,9,10,2,9,25,21,12,1,28,18,9,5,2,24,5,30,3,2,2,1,4]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr76,fr87,fr202,fr1049,fr858,fr71,fr891,fr860,fr90,fr1050,fr812,fr0,fr366,fr1078,fr894,fr896,fr872],[86,90,180,162,180,44,173,510,378,160,18,504,363,173,558,28,450,58,492,52,8,28,44,72]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr76,fr288,fr767,fr202,fr1060,fr902,fr891,fr90,fr905,fr812,fr27,fr366,fr894,fr896,fr1080,fr872],[3,5,10,9,10,2,3,6,6,21,12,1,28,3,2,24,5,5,3,2,2,1,4]⟩,⟨[fr0,fr643,fr277,fr749,fr659,fr556,fr130,fr6,fr1099,fr661,fr1100,fr1015,fr705,fr1101,fr666,fr100,fr554,fr1102,fr1103,fr757,fr1104,fr1105,fr1106],[192,40,80,80,51,51,168,224,8,224,51,32,64,48,116,5,72,148,68,16,32,16,32]⟩,⟨[fr1124,fr814,fr29,fr30,fr1125,fr313,fr57,fr1126,fr1127,fr1128,fr1129,fr939,fr389,fr1130,fr1131,fr1132,fr52,fr114,fr1133,fr1134,fr1135,fr1136],[1,1,16,16,14,52,112,8,8,4,112,16,36,1,24,116,11,34,16,4,8,16]⟩,⟨[fr0,fr643,fr277,fr749,fr659,fr100,fr712,fr6,fr7,fr1154,fr1155,fr284,fr1156,fr1015,fr1157,fr1158,fr1159,fr1160,fr554,fr1103,fr757,fr1104,fr1161,fr1162],[456,95,190,190,123,10,123,399,512,10,19,532,123,76,147,359,255,258,171,164,28,76,38,76]⟩,⟨[fr760,fr798,fr785,fr814,fr799,fr205,fr202,fr800,fr801,fr960,fr802,fr789,fr1015,fr803,fr804,fr1188,fr1189,fr1190,fr806,fr1191,fr1192,fr807,fr808,fr961],[80,74,1476,1396,353,6804,4334,324,5834,5194,40,1476,20,1252,40,2046,1126,563,30,20,10,40,670,618]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr900,fr87,fr202,fr1049,fr858,fr71,fr891,fr1208,fr1064,fr812,fr69,fr366,fr794,fr896,fr872],[16,10,20,36,20,16,4,5,84,48,4,112,12,4,24,124,16,4,5,8,16,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr786,fr787,fr71,fr789,fr1015,fr790,fr1209,fr273,fr1193,fr69,fr366,fr794,fr920,fr1210,fr796,fr825],[65,10,20,18,20,20,65,42,2,56,45,20,8,1,54,188,49,51,5,4,8,4,41,8]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr854,fr900,fr85,fr1211,fr787,fr71,fr789,fr1015,fr557,fr851,fr792,fr0,fr366,fr794,fr928,fr1212,fr825],[28,14,28,36,28,10,16,3,84,4,112,18,10,16,8,24,108,28,7,8,16,8,16]⟩,⟨[fr760,fr798,fr53,fr785,fr814,fr959,fr799,fr205,fr202,fr800,fr801,fr960,fr802,fr789,fr1015,fr803,fr804,fr1188,fr806,fr1191,fr1192,fr807,fr961],[80,74,1689,1476,1396,456,353,6804,5674,324,5834,5194,40,1476,20,1252,40,920,30,20,10,40,618]⟩]
private theorem frk18:FQ.allOk 23 frc18=true:=by decide +kernel
private noncomputable def frc19:List FQ.C:=[⟨[fr760,fr761,fr762,fr763,fr962,fr764,fr765,fr120,fr814,fr900,fr767,fr963,fr771,fr774,fr1015,fr777,fr812,fr366,fr965,fr928,fr1235,fr967,fr968,fr931],[1402,586,1172,122,5916,1172,2008,1402,606,55,7644,364,6768,2008,184,24,600,293,92,184,92,580,636,1034]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr766,fr229,fr202,fr924,fr843,fr71,fr789,fr1015,fr557,fr790,fr927,fr922,fr52,fr366,fr794,fr928,fr1236],[22,20,40,36,40,13,22,16,84,24,4,112,9,13,16,20,2,108,16,6,10,8,16,8]⟩,⟨[fr760,fr761,fr762,fr763,fr962,fr764,fr765,fr76,fr120,fr814,fr767,fr202,fr963,fr771,fr774,fr1015,fr12,fr366,fr965,fr928,fr1235,fr1256,fr968,fr825],[168,104,208,10,728,208,263,17,168,95,714,290,34,802,263,84,142,52,42,84,42,80,26,72]⟩,⟨[fr276,fr277,fr278,fr659,fr313,fr520,fr280,fr6,fr1022,fr1257,fr1258,fr1259,fr1260,fr1025,fr561,fr85,fr1261,fr288,fr1262,fr974,fr609,fr1263],[2400,4800,4800,3165,2053,648,3165,9456,6000,2676,960,12000,3165,2120,1592,5352,8044,960,3040,4220,4064,160]⟩,⟨[fr2,fr145,fr3,fr6,fr483,fr485,fr177,fr1289,fr1390,fr1291,fr1391,fr442,fr209,fr1392,fr471,fr1393,fr124,fr19,fr1366,fr1394,fr1185,fr1395,fr23],[5,56,19,84,5,5,4,102,16,84,56,12,74,16,70,140,7,6,84,84,176,16,83]⟩,⟨[fr0,fr687,fr458,fr863,fr1429,fr296,fr1430,fr1442,fr1443,fr47,fr1444,fr1445,fr1446,fr1447,fr1448,fr1449,fr1450,fr17,fr1451,fr1452,fr1453,fr1454,fr1455],[18,10,24,22,5,42,1,4,76,4,2,56,8,10,8,40,10,64,8,44,16,8,22]⟩,⟨[fr760,fr761,fr762,fr763,fr764,fr765,fr76,fr120,fr814,fr767,fr921,fr963,fr771,fr1533,fr774,fr777,fr926,fr780,fr1534,fr1535,fr1536,fr1537,fr968],[27,57,114,8,114,46,86,50,19,588,180,28,513,10,46,59,20,443,37,119,157,5,51]⟩,⟨[fr2,fr4,fr458,fr130,fr564,fr7,fr119,fr1538,fr1539,fr120,fr1540,fr1541,fr1542,fr1543,fr57,fr568,fr1544,fr574,fr1545,fr1546,fr1547,fr1548,fr144],[14,30,84,244,1,238,16,2,2,16,12,110,4,32,31,52,32,160,168,18,36,6,8]⟩,⟨[fr2,fr145,fr467,fr56,fr7,fr119,fr120,fr121,fr154,fr1555,fr1556,fr66,fr1557,fr471,fr19,fr683,fr198,fr69,fr1558,fr480,fr160,fr25],[10,84,314,291,168,20,20,8,466,32,84,38,32,178,12,168,314,262,16,32,297,8]⟩,⟨[fr2,fr145,fr467,fr1339,fr90,fr205,fr149,fr152,fr1591,fr1592,fr1593,fr1594,fr66,fr1595,fr471,fr19,fr65,fr198,fr69,fr1596,fr1597,fr213],[2,20,74,1,42,152,4,4,2,116,8,20,10,8,48,6,43,74,64,4,8,2]⟩,⟨[fr276,fr277,fr493,fr494,fr646,fr520,fr1549,fr521,fr229,fr87,fr1622,fr589,fr513,fr1623,fr1551,fr586,fr561,fr587,fr1554,fr1336,fr507,fr1624],[6,16,2,16,24,20,33,4,76,78,2,4,78,4,24,8,25,29,5,2,4,6]⟩,⟨[fr2,fr296,fr4,fr458,fr130,fr564,fr7,fr119,fr1538,fr1539,fr120,fr1540,fr431,fr1637,fr1638,fr57,fr568,fr1639,fr113,fr1640,fr1641,fr1548,fr144],[14,110,140,84,244,1,128,16,2,2,16,12,278,4,32,141,52,32,50,18,36,6,8]⟩,⟨[fr2,fr145,fr3,fr467,fr7,fr90,fr1680,fr1681,fr1682,fr1683,fr1684,fr442,fr209,fr66,fr1685,fr19,fr20,fr1686,fr1687,fr1688,fr1689,fr1690,fr1691],[70,58,176,204,1428,1176,181,56,1428,224,262,464,182,90,224,84,1074,470,235,224,4,456,204]⟩,⟨[fr26,fr28,fr310,fr311,fr296,fr312,fr313,fr57,fr37,fr314,fr315,fr316,fr317,fr202,fr318,fr44,fr191,fr320,fr17,fr322,fr323],[12,42,18,8,88,5,42,32,5,2,88,8,18,16,8,8,14,32,18,8,18]⟩,⟨[fr2,fr145,fr3,fr467,fr7,fr1381,fr149,fr1382,fr152,fr1383,fr154,fr1749,fr1813,fr157,fr471,fr19,fr20,fr1386,fr1387,fr158,fr1814,fr160,fr1815],[45,92,171,63,756,206,72,480,72,36,918,144,155,144,242,54,388,276,104,452,144,267,63]⟩,⟨[fr26,fr28,fr310,fr311,fr296,fr312,fr313,fr57,fr37,fr314,fr315,fr316,fr317,fr202,fr318,fr44,fr191,fr320,fr17,fr322,fr323],[12,42,18,8,88,5,42,32,5,2,88,8,18,16,8,8,14,32,18,8,18]⟩,⟨[fr2,fr145,fr3,fr467,fr56,fr1339,fr90,fr9,fr1869,fr12,fr1870,fr1179,fr1871,fr1594,fr32,fr1182,fr1872,fr471,fr1742,fr1345,fr1873,fr1874,fr1875],[414,1009,3650,1530,434,1287,135,174,10920,174,1605,20583,348,2539,183,348,33705,16642,3479,8939,348,1530,253]⟩,⟨[fr2,fr3,fr129,fr130,fr194,fr90,fr9,fr1898,fr1899,fr12,fr1900,fr1901,fr1902,fr1903,fr1904,fr266,fr19,fr20,fr1905,fr1906,fr1907,fr1187,fr309],[20,76,28,336,91,142,32,166,35,32,16,408,64,14,64,142,24,138,99,330,64,95,14]⟩,⟨[fr276,fr277,fr493,fr130,fr520,fr90,fr558,fr1923,fr593,fr522,fr152,fr1924,fr1925,fr1851,fr1926,fr1927,fr561,fr587,fr1928,fr1427,fr1857,fr1929,fr1797,fr990],[108,216,69,512,1292,2142,401,240,1042,401,240,102,2088,60,156,108,811,1686,156,389,2244,54,314,126]⟩,⟨[fr276,fr277,fr493,fr520,fr1773,fr1990,fr205,fr1915,fr85,fr585,fr527,fr1776,fr554,fr529,fr1991,fr1926,fr1927,fr1992,fr1993,fr524,fr1857,fr1929,fr1610,fr1860],[556,1112,216,4616,4654,1680,34314,1315,25522,1390,6372,929,1390,1634,24302,1112,556,1112,16420,2562,8768,278,4758,226]⟩,⟨[fr26,fr28,fr29,fr30,fr31,fr32,fr33,fr34,fr35,fr36,fr37,fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46,fr47,fr48],[12,36,8,104,8,18,11,6,16,6,23,2,104,8,16,8,12,8,48,18,34,8]⟩,⟨[fr276,fr277,fr493,fr521,fr90,fr584,fr85,fr558,fr593,fr522,fr1081,fr2003,fr2004,fr2005,fr53,fr502,fr2006,fr365,fr190,fr1855,fr77,fr2007,fr2008,fr990],[10,20,9,11,1540,3,294,30,40,390,14,1540,20,10,100,57,20,369,1256,286,780,20,5,18]⟩,⟨[fr2,fr4,fr5,fr56,fr6,fr106,fr7,fr8,fr205,fr2009,fr297,fr14,fr110,fr111,fr17,fr299,fr113,fr41,fr69,fr114,fr115,fr300,fr128],[1,36,19,5,80,3,42,6,16,8,2,80,8,19,16,8,8,5,26,12,11,8,19]⟩,⟨[fr276,fr277,fr493,fr520,fr1773,fr1990,fr205,fr1915,fr85,fr585,fr527,fr1776,fr554,fr529,fr1991,fr1926,fr1927,fr1992,fr1993,fr524,fr1857,fr1929,fr1610,fr1860],[556,1112,216,4616,4654,1680,34314,1315,25522,1390,6372,929,1390,1634,24302,1112,556,1112,16420,2562,8768,278,4758,226]⟩,⟨[fr2,fr4,fr56,fr130,fr564,fr483,fr2070,fr2071,fr1664,fr485,fr2072,fr1666,fr1638,fr57,fr1343,fr209,fr568,fr2073,fr229,fr124,fr2074,fr2075,fr2076],[70,591,42,1392,88,642,352,357,678,642,68,1392,176,1,2216,880,250,176,714,420,172,176,4]⟩,⟨[fr276,fr277,fr493,fr130,fr1773,fr521,fr205,fr2081,fr1849,fr1776,fr1081,fr114,fr1851,fr2004,fr90,fr313,fr2005,fr561,fr2082,fr229,fr2083,fr2008,fr2084,fr555],[632,1264,382,6460,4011,1114,736,1264,3465,3649,660,10648,448,816,362,5424,632,1906,816,6930,740,316,76,3068]⟩,⟨[fr276,fr277,fr493,fr130,fr1773,fr521,fr205,fr2081,fr1849,fr1776,fr1081,fr1851,fr2004,fr90,fr313,fr2005,fr561,fr2082,fr229,fr2083,fr563,fr2008,fr2084,fr555],[632,1264,382,6460,4011,1114,736,1264,3465,3649,660,448,816,362,5424,632,1906,816,6930,740,10648,316,76,3068]⟩,⟨[fr26,fr28,fr310,fr311,fr296,fr312,fr313,fr57,fr37,fr314,fr315,fr316,fr317,fr202,fr318,fr44,fr191,fr320,fr17,fr322,fr323],[12,42,18,8,88,5,42,32,5,2,88,8,18,16,8,8,14,32,18,8,18]⟩,⟨[fr276,fr277,fr493,fr130,fr1773,fr521,fr1915,fr205,fr1849,fr1776,fr1081,fr1850,fr1851,fr1926,fr313,fr1927,fr561,fr53,fr2097,fr229,fr1993,fr563,fr1929,fr1860],[632,1264,242,3884,2541,1030,674,2488,2751,3215,524,632,800,464,760,632,1406,3960,464,5502,1028,7232,316,68]⟩,⟨[fr2,fr3,fr129,fr56,fr58,fr6,fr326,fr327,fr207,fr2111,fr388,fr442,fr2112,fr205,fr222,fr68,fr69,fr70,fr2113,fr2114,fr2115,fr2116],[26,158,884,122,38,2496,315,60,2304,48,884,96,48,630,60,1882,1420,305,2284,48,884,8]⟩,⟨[fr276,fr277,fr2017,fr2117,fr2118,fr2020,fr2119,fr2120,fr2121,fr2122,fr1777,fr2123,fr53,fr2124,fr767,fr205,fr288,fr361,fr45,fr1795,fr2125,fr2126,fr2127,fr2128],[60,120,198,608,256,93,252,126,24,864,120,304,120,56,120,252,24,925,564,860,180,304,4,74]⟩,⟨[fr276,fr277,fr493,fr520,fr1773,fr1990,fr205,fr85,fr585,fr527,fr1776,fr554,fr529,fr1991,fr1926,fr313,fr1927,fr1992,fr1993,fr524,fr1857,fr1929,fr1610,fr1860],[1428,2856,498,10058,17232,3435,71442,78056,940,2856,6927,940,3402,52596,2856,10520,1428,2856,28360,6126,26644,714,9874,448]⟩,⟨[fr2,fr296,fr4,fr5,fr56,fr6,fr7,fr90,fr261,fr2164,fr109,fr329,fr298,fr568,fr464,fr19,fr1944,fr2165,fr118,fr144],[10,58,124,46,2,204,168,64,32,8,204,32,23,38,32,12,32,16,23,8]⟩]
private theorem frk19:FQ.allOk 23 frc19=true:=by decide +kernel
private noncomputable def frc20:List FQ.C:=[⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25],[15,57,86,21,306,252,15,44,58,59,44,12,306,48,21,2,48,18,124,48,48,38,21,41]⟩,⟨[fr2,fr4,fr5,fr56,fr6,fr106,fr7,fr119,fr120,fr121,fr14,fr122,fr111,fr123,fr113,fr124,fr19,fr41,fr125,fr115,fr126,fr127,fr128],[2,30,14,18,52,1,42,4,4,2,52,8,14,8,8,2,6,1,16,10,8,16,14]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr106,fr7,fr8,fr205,fr149,fr152,fr206,fr207,fr208,fr16,fr209,fr17,fr210,fr211,fr69,fr212,fr213,fr214,fr215],[171,1053,4284,1781,7184,258,8442,52,2898,104,104,402,7184,312,1781,330,208,312,258,1292,312,825,1781,54]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr259,fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25],[30,114,193,42,612,504,30,88,116,139,88,24,612,96,21,4,96,36,227,96,96,76,21,82]⟩,⟨[fr2,fr3,fr129,fr130,fr6,fr7,fr119,fr120,fr302,fr135,fr122,fr303,fr304,fr305,fr211,fr19,fr41,fr69,fr306,fr126,fr307,fr308,fr309,fr25],[5,19,389,268,84,274,18,18,4,268,16,69,184,16,124,6,320,166,46,16,54,3,69,4]⟩,⟨[fr2,fr3,fr129,fr130,fr325,fr326,fr327,fr328,fr329,fr330,fr304,fr123,fr205,fr17,fr113,fr19,fr331,fr125,fr332,fr333,fr334,fr127,fr335,fr25],[48,204,885,1080,9,594,42,1080,168,885,3736,168,1188,1494,168,90,1006,843,599,1340,168,1006,885,1030]⟩,⟨[fr2,fr3,fr129,fr130,fr342,fr343,fr344,fr316,fr345,fr46,fr346,fr90,fr65,fr331,fr69,fr70,fr347,fr348,fr349,fr350,fr127,fr351,fr352,fr25],[70,250,1380,3720,389,68,3720,176,1380,6220,176,778,128,1612,2328,559,920,172,2540,176,1622,1380,4,1664]⟩,⟨[fr26,fr368,fr369,fr370,fr371,fr124,fr372,fr373,fr374,fr375,fr376,fr377,fr130,fr41,fr378,fr379,fr120,fr380,fr381,fr382,fr383,fr384,fr385,fr386],[192,477,80,82,324,82,32,896,128,477,1592,128,648,624,476,960,288,701,398,548,128,704,477,832]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr106,fr7,fr8,fr205,fr149,fr152,fr206,fr207,fr208,fr16,fr209,fr17,fr210,fr211,fr69,fr212,fr213,fr214,fr215],[171,1053,4284,1781,7184,258,8442,52,2898,104,104,402,7184,312,1781,330,208,312,258,1292,312,825,1781,54]⟩,⟨[fr2,fr3,fr4,fr5,fr56,fr6,fr106,fr7,fr119,fr120,fr476,fr14,fr477,fr57,fr16,fr32,fr478,fr479,fr211,fr480,fr24,fr481,fr25],[756,2608,10810,3874,1700,16004,203,1952,290,290,1250,16004,488,2453,3874,2310,488,26250,300,488,3874,188,92]⟩,⟨[fr276,fr277,fr493,fr494,fr495,fr496,fr229,fr87,fr511,fr512,fr513,fr514,fr515,fr53,fr502,fr516,fr504,fr190,fr505,fr506,fr517,fr518,fr519,fr510],[93,186,88,186,1790,1402,2688,2980,400,128,2980,200,701,766,394,200,197,781,338,3156,200,701,13,183]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr259,fr17,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25],[30,114,193,42,612,504,30,88,116,139,88,24,612,96,21,4,96,36,227,96,96,76,21,82]⟩,⟨[fr276,fr277,fr278,fr32,fr100,fr535,fr536,fr90,fr205,fr537,fr538,fr539,fr152,fr540,fr541,fr500,fr130,fr542,fr543,fr544,fr92,fr545,fr507],[20,40,40,16,24,44,16,124,84,26,32,25,26,4,124,16,19,72,16,56,36,12,16]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr520,fr495,fr85,fr229,fr558,fr559,fr497,fr522,fr288,fr589,fr590,fr500,fr561,fr587,fr503,fr591,fr506,fr507,fr510],[4,8,7,8,23,82,37,173,189,7,6,20,44,6,9,173,10,46,94,10,13,18,10,2]⟩,⟨[fr0,fr612,fr613,fr614,fr615,fr90,fr616,fr617,fr618,fr619,fr542,fr620,fr621,fr622,fr623,fr624,fr625,fr626,fr19,fr627,fr628,fr629,fr630,fr631],[320,36,69,69,416,408,24,24,24,600,192,96,69,16,108,96,48,468,315,92,48,96,492,64]⟩,⟨[fr0,fr643,fr277,fr644,fr645,fr646,fr496,fr76,fr229,fr647,fr648,fr620,fr649,fr650,fr651,fr652,fr653,fr524,fr654,fr655,fr656,fr657,fr658,fr510],[12014,801,1602,150,1602,2553,2553,1008,8043,383,7854,504,2553,6435,8253,6619,504,491,3404,252,504,4935,514,5503]⟩,⟨[fr276,fr277,fr278,fr659,fr556,fr130,fr6,fr442,fr660,fr661,fr662,fr85,fr663,fr205,fr664,fr665,fr666,fr100,fr554,fr667,fr609,fr668,fr669,fr670],[940,1880,1880,255,255,5208,8916,520,248,5084,512,1024,255,1544,2072,512,6612,861,1272,340,176,512,892,20]⟩,⟨[fr0,fr643,fr277,fr671,fr672,fr673,fr57,fr47,fr6,fr7,fr674,fr675,fr676,fr677,fr678,fr679,fr680,fr681,fr682,fr683,fr654,fr684,fr685,fr686],[16,10,20,18,20,22,47,45,42,104,2,56,8,22,8,17,50,8,61,39,9,4,8,8]⟩,⟨[fr0,fr643,fr277,fr671,fr672,fr673,fr57,fr47,fr6,fr7,fr674,fr675,fr676,fr677,fr678,fr679,fr681,fr700,fr683,fr654,fr684,fr685,fr686,fr701],[46,15,30,27,30,33,54,51,63,134,3,84,12,33,23,42,12,75,42,19,6,12,1,11]⟩,⟨[fr0,fr643,fr277,fr671,fr672,fr556,fr76,fr130,fr6,fr702,fr703,fr676,fr85,fr704,fr705,fr706,fr707,fr708,fr709,fr41,fr654,fr685,fr710,fr711],[10,5,10,9,10,18,10,21,42,1,28,2,9,2,5,2,2,40,15,3,5,2,3,1]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr786,fr787,fr788,fr789,fr790,fr791,fr792,fr793,fr191,fr366,fr794,fr795,fr796,fr797],[40,20,40,36,40,19,18,14,84,4,112,16,19,10,16,100,6,27,10,8,16,8,24]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr786,fr787,fr788,fr789,fr790,fr791,fr811,fr812,fr191,fr366,fr794,fr795,fr796,fr813,fr797],[103,62,124,72,124,131,355,375,336,16,358,28,131,31,28,328,36,300,31,14,28,29,18,75]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr786,fr787,fr788,fr789,fr840,fr791,fr792,fr273,fr191,fr26,fr794,fr795,fr796,fr825,fr797],[76,20,40,36,40,19,48,24,84,4,112,16,19,40,16,100,176,57,20,8,16,24,20,40]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr841,fr842,fr843,fr844,fr71,fr789,fr840,fr845,fr46,fr273,fr69,fr26,fr794,fr846,fr847,fr825,fr848],[180,10,120,18,120,45,12,50,2,56,8,135,45,220,92,158,788,174,160,4,8,62,102,70]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr49,fr205,fr906,fr907,fr788,fr789,fr908,fr909,fr791,fr767,fr918,fr919,fr812,fr366,fr920,fr795,fr796,fr797],[25,15,30,27,30,9,3,63,3,84,6,9,9,7,6,6,84,16,3,9,6,6,4,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr814,fr85,fr921,fr786,fr787,fr788,fr789,fr791,fr792,fr922,fr191,fr366,fr794,fr795,fr923,fr797],[272,100,200,180,200,107,120,84,420,8,20,560,80,107,80,556,116,249,52,32,80,56,80]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr766,fr229,fr924,fr843,fr925,fr71,fr789,fr790,fr791,fr926,fr927,fr54,fr366,fr928,fr929,fr930,fr931],[52,40,80,72,80,31,12,20,12,168,8,224,16,21,31,28,16,16,204,96,24,16,16,4,20]⟩,⟨[fr760,fr53,fr932,fr933,fr49,fr934,fr57,fr935,fr7,fr936,fr937,fr938,fr939,fr389,fr940,fr71,fr941,fr908,fr942,fr943,fr944,fr945,fr946,fr947],[16,68,9,48,4,16,36,12,24,12,4,112,12,36,4,7,9,24,4,12,88,8,16,32]⟩,⟨[fr2,fr41,fr613,fr147,fr56,fr90,fr948,fr949,fr950,fr951,fr952,fr953,fr736,fr442,fr568,fr954,fr139,fr955,fr124,fr956,fr628,fr957,fr958,fr144],[3,29,8,8,40,34,2,2,2,50,16,8,8,16,9,8,4,30,24,1,4,8,41,12]⟩,⟨[fr760,fr761,fr762,fr763,fr962,fr764,fr765,fr120,fr814,fr767,fr963,fr771,fr925,fr774,fr776,fr777,fr964,fr366,fr965,fr929,fr966,fr967,fr968,fr931],[2094,1030,2060,149,8249,2060,2972,1710,878,10710,510,9362,192,2972,1074,277,192,515,96,192,89,1055,924,1724]⟩,⟨[fr760,fr761,fr762,fr976,fr977,fr76,fr120,fr814,fr205,fr855,fr921,fr978,fr152,fr979,fr980,fr981,fr557,fr87,fr982,fr769,fr983,fr366,fr984,fr985],[36,120,240,240,123,127,160,87,376,12,368,116,12,40,720,123,40,232,564,40,80,152,96,80]⟩,⟨[fr760,fr761,fr762,fr763,fr764,fr765,fr120,fr991,fr771,fr788,fr71,fr774,fr776,fr777,fr964,fr992,fr780,fr52,fr366,fr795,fr967,fr993,fr994,fr931],[3458,1740,3480,272,3480,1517,2754,928,15588,352,1941,1517,1788,422,352,19488,13308,1002,870,352,1582,1152,44,3106]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr71,fr789,fr790,fr791,fr792,fr793,fr366,fr794,fr795,fr995],[16,20,40,36,40,19,18,14,84,144,4,112,16,27,19,10,16,100,30,10,8,16,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr921,fr786,fr787,fr788,fr789,fr790,fr791,fr767,fr811,fr191,fr366,fr1010,fr920,fr795,fr995],[98,160,320,288,320,307,854,822,672,912,60,32,896,68,307,170,68,60,800,591,110,56,60,68,128]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr205,fr202,fr906,fr907,fr788,fr71,fr789,fr908,fr791,fr918,fr917,fr863,fr366,fr794,fr795,fr995],[16,20,40,36,40,23,4,84,144,4,112,16,9,23,40,16,84,16,30,10,8,16,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr921,fr786,fr787,fr788,fr789,fr790,fr791,fr767,fr811,fr191,fr366,fr1010,fr920,fr795,fr995],[98,160,320,288,320,307,854,822,672,912,60,32,896,68,307,170,68,60,800,591,110,56,60,68,128]⟩]
private theorem frk20:FQ.allOk 24 frc20=true:=by decide +kernel
private noncomputable def frc21:List FQ.C:=[⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr130,fr6,fr1013,fr703,fr1014,fr1015,fr677,fr1016,fr1017,fr1018,fr1019,fr1020,fr53,fr667,fr1021,fr610,fr710,fr711],[60,120,108,120,81,12,252,536,12,336,48,15,81,92,168,48,204,96,184,76,24,48,4,44]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr921,fr786,fr787,fr788,fr789,fr790,fr791,fr811,fr191,fr922,fr366,fr1010,fr795,fr995],[56,70,140,126,140,139,368,354,294,384,60,14,392,56,139,80,56,350,267,30,50,32,56,56]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr6,fr7,fr1031,fr1032,fr1033,fr1014,fr677,fr1034,fr1026,fr1035,fr723,fr1036,fr1037,fr667,fr1028,fr610,fr1038],[105,210,189,210,103,46,25,441,912,90,21,588,84,103,39,204,84,422,103,84,75,48,84,84]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr814,fr49,fr90,fr202,fr815,fr816,fr817,fr229,fr1044,fr1045,fr818,fr819,fr820,fr366,fr1010,fr821,fr1046,fr826],[9,10,20,18,20,15,5,42,38,2,56,1,12,7,7,1,74,24,5,3,1,7,1]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr814,fr85,fr202,fr786,fr787,fr788,fr789,fr791,fr767,fr792,fr191,fr366,fr1047,fr920,fr795,fr923,fr825,fr797],[640,240,480,432,480,253,288,192,1008,16,48,1344,176,253,176,16,1332,579,124,80,16,176,132,256,192]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr71,fr789,fr790,fr791,fr792,fr793,fr366,fr1047,fr795,fr995],[16,20,40,36,40,19,18,14,84,144,4,112,16,27,19,10,16,100,30,10,8,16,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr789,fr791,fr811,fr191,fr26,fr366,fr1047,fr795,fr923,fr995,fr825],[76,20,40,36,40,59,58,154,84,24,4,112,16,59,16,130,147,20,10,8,16,30,16,60]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr202,fr786,fr787,fr788,fr71,fr789,fr790,fr791,fr767,fr811,fr69,fr366,fr1047,fr920,fr795,fr923,fr797],[320,200,400,360,400,419,1126,840,312,40,1120,104,915,419,128,104,56,1014,1110,114,24,56,104,14,160]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr205,fr202,fr906,fr907,fr788,fr71,fr789,fr908,fr791,fr918,fr917,fr863,fr366,fr1047,fr795,fr995],[16,20,40,36,40,23,4,84,144,4,112,16,9,23,40,16,84,16,30,10,8,16,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr789,fr791,fr811,fr191,fr26,fr366,fr1047,fr795,fr923,fr995,fr825],[76,20,40,36,40,59,58,154,84,24,4,112,16,59,16,130,147,20,10,8,16,30,16,60]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr520,fr130,fr6,fr1053,fr703,fr1014,fr1015,fr1054,fr1016,fr561,fr1018,fr1055,fr1056,fr53,fr667,fr1057,fr610,fr1058,fr710],[80,160,144,160,159,160,336,1008,16,448,64,129,159,64,224,64,156,288,304,116,32,64,44,64]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr202,fr786,fr787,fr788,fr71,fr789,fr791,fr792,fr811,fr922,fr26,fr366,fr1047,fr795,fr923,fr995],[152,40,80,72,80,89,192,168,48,8,224,32,207,89,32,116,144,120,40,20,16,32,60,32]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr202,fr786,fr787,fr788,fr71,fr789,fr790,fr791,fr811,fr1059,fr366,fr1047,fr795,fr923,fr995,fr797],[66,80,160,144,160,235,456,336,1036,16,448,64,349,235,158,64,518,236,40,32,64,118,62,2]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr789,fr791,fr767,fr811,fr191,fr893,fr366,fr1047,fr920,fr795,fr923,fr797],[320,200,400,360,400,419,1110,1254,840,312,40,1120,104,419,104,56,1014,915,128,114,24,56,104,14,160]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr205,fr202,fr906,fr907,fr788,fr71,fr789,fr908,fr361,fr791,fr918,fr52,fr366,fr1047,fr795,fr1061,fr797],[128,80,160,144,160,83,336,304,16,448,64,45,83,96,112,64,428,96,68,32,64,28,64]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr814,fr85,fr921,fr786,fr787,fr788,fr789,fr791,fr792,fr922,fr191,fr366,fr1047,fr795,fr923,fr797],[272,100,200,180,200,107,120,84,420,8,20,560,80,107,80,556,116,249,52,32,80,56,80]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr786,fr787,fr788,fr71,fr789,fr790,fr791,fr767,fr792,fr52,fr922,fr54,fr366,fr920,fr795,fr923,fr995],[18,10,20,18,20,9,10,42,2,56,4,9,9,2,4,4,56,12,10,40,6,4,4,6,8]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr130,fr6,fr442,fr1013,fr703,fr1014,fr1015,fr677,fr1016,fr1017,fr1018,fr1019,fr1068,fr667,fr1057,fr610,fr1069,fr711],[80,160,144,160,59,288,336,432,16,16,448,64,69,59,128,96,64,332,128,36,32,64,68,64]⟩,⟨[fr276,fr277,fr493,fr198,fr494,fr646,fr130,fr496,fr557,fr229,fr87,fr442,fr512,fr513,fr514,fr649,fr561,fr516,fr504,fr1070,fr1071,fr517,fr1072,fr1073],[8,16,8,24,16,25,1,25,64,168,272,16,8,208,32,25,40,32,132,100,16,32,20,8]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr789,fr776,fr790,fr791,fr767,fr811,fr191,fr366,fr1047,fr920,fr795,fr797],[65,45,90,81,90,92,255,246,189,80,9,252,22,92,7,33,22,14,225,198,26,4,14,22,36]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr786,fr787,fr788,fr71,fr789,fr776,fr790,fr791,fr767,fr792,fr54,fr366,fr920,fr795,fr995,fr797],[24,20,40,36,40,15,12,8,84,4,112,8,9,15,4,16,8,8,100,56,12,8,8,4,12]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr6,fr7,fr1074,fr675,fr1014,fr677,fr1026,fr1035,fr229,fr731,fr700,fr880,fr667,fr1075,fr1076,fr610,fr1077,fr701],[20,40,36,40,13,61,5,84,76,4,112,4,13,32,4,12,74,13,32,13,4,12,4,13,16]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr789,fr790,fr791,fr767,fr811,fr812,fr191,fr366,fr1078,fr920,fr795,fr797],[65,45,90,81,90,92,255,246,189,80,9,252,22,92,33,22,14,225,7,198,26,4,14,22,36]⟩,⟨[fr276,fr277,fr493,fr198,fr494,fr646,fr130,fr85,fr229,fr442,fr1081,fr595,fr531,fr1015,fr1082,fr561,fr1083,fr504,fr1084,fr1085,fr1086,fr533,fr1087,fr510],[24,48,64,120,48,279,232,1176,1776,48,56,1440,224,169,279,720,224,428,448,668,112,224,140,32]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr786,fr787,fr788,fr789,fr790,fr791,fr767,fr811,fr191,fr812,fr366,fr1078,fr920,fr795,fr797],[65,45,90,81,90,92,255,246,189,80,9,252,22,92,33,22,14,225,198,7,26,4,14,22,36]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr130,fr6,fr1013,fr703,fr1014,fr1015,fr677,fr1017,fr1018,fr1019,fr1020,fr53,fr1088,fr667,fr1089,fr610,fr1069,fr711],[80,160,144,160,107,32,336,688,16,448,64,21,107,224,64,268,128,240,128,100,32,64,4,64]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr6,fr7,fr1074,fr675,fr1014,fr677,fr1026,fr1035,fr229,fr731,fr700,fr880,fr1037,fr667,fr1089,fr1076,fr610,fr701],[135,270,243,270,143,38,11,567,1020,27,756,66,143,294,66,42,532,143,216,195,78,12,42,66,108]⟩,⟨[fr760,fr761,fr762,fr53,fr976,fr977,fr900,fr90,fr202,fr313,fr1091,fr1092,fr788,fr71,fr981,fr832,fr1093,fr1094,fr52,fr288,fr984,fr795,fr995,fr1095],[416,208,416,954,416,233,146,3108,2848,416,148,2656,208,183,233,536,208,2372,124,564,40,208,512,16]⟩,⟨[fr760,fr761,fr762,fr962,fr784,fr785,fr76,fr12,fr814,fr85,fr202,fr921,fr1096,fr907,fr788,fr789,fr790,fr791,fr288,fr366,fr795,fr1097,fr1098,fr797],[482,318,636,1586,636,655,337,150,173,1512,506,100,72,1770,216,655,226,216,504,184,216,12,2,266]⟩,⟨[fr760,fr932,fr1163,fr313,fr202,fr1164,fr1165,fr1166,fr1167,fr1168,fr304,fr71,fr941,fr1085,fr832,fr1169,fr1170,fr1171,fr1172,fr1173,fr1174,fr1175,fr1176,fr796,fr797],[28,13,27,112,24,14,14,8,224,28,72,15,13,4,48,188,80,56,35,16,4,2,28,44,20]⟩,⟨[fr2,fr145,fr467,fr7,fr90,fr948,fr1177,fr1178,fr1179,fr952,fr1180,fr1181,fr442,fr568,fr1182,fr139,fr471,fr331,fr124,fr1183,fr1184,fr1185,fr1186,fr1187],[9,24,24,102,124,6,6,6,150,48,24,24,48,27,24,12,90,22,72,58,32,12,24,61]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr786,fr787,fr788,fr789,fr790,fr791,fr792,fr191,fr1193,fr366,fr794,fr795,fr796,fr797],[46,20,40,36,40,19,18,14,84,4,112,16,19,10,16,100,27,18,10,8,16,14,12]⟩,⟨[fr760,fr761,fr762,fr763,fr962,fr764,fr765,fr120,fr814,fr767,fr768,fr769,fr770,fr771,fr774,fr1085,fr812,fr191,fr366,fr965,fr1206,fr1207,fr967,fr783,fr931],[425,166,332,48,1710,332,596,414,278,2184,11,11,104,2006,596,92,62,107,83,46,92,46,153,162,263]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr786,fr787,fr788,fr789,fr790,fr791,fr792,fr1193,fr191,fr366,fr794,fr795,fr796,fr797],[46,20,40,36,40,19,18,14,84,4,112,16,19,10,16,100,18,27,10,8,16,14,12]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr288,fr767,fr768,fr769,fr888,fr889,fr71,fr891,fr892,fr812,fr1213,fr27,fr366,fr794,fr896,fr897,fr898],[30,20,40,36,40,16,15,24,84,18,18,4,112,15,15,100,52,54,28,10,8,16,50,12]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr899,fr900,fr767,fr202,fr901,fr902,fr71,fr891,fr1085,fr904,fr905,fr812,fr366,fr794,fr894,fr1214,fr896,fr839],[56,44,88,144,88,56,17,24,18,336,224,16,448,39,17,8,96,500,48,22,32,8,4,56,40]⟩]
private theorem frk21:FQ.allOk 24 frc21=true:=by decide +kernel
private noncomputable def frc22:List FQ.C:=[⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr900,fr85,fr1039,fr554,fr1040,fr843,fr789,fr1085,fr790,fr1215,fr1216,fr863,fr366,fr794,fr1217,fr1218,fr825,fr848],[52,14,28,54,28,52,42,8,126,10,10,6,168,52,24,156,162,20,159,7,12,24,12,4,4]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr899,fr900,fr767,fr901,fr902,fr71,fr891,fr1085,fr904,fr905,fr812,fr366,fr794,fr894,fr1214,fr896,fr838,fr839],[56,44,88,144,88,56,17,136,18,336,16,448,39,17,8,96,500,48,22,32,8,4,56,112,40]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr1039,fr1040,fr843,fr71,fr789,fr1085,fr790,fr1215,fr812,fr273,fr1216,fr46,fr366,fr794,fr1217,fr1218,fr847],[65,10,20,18,20,20,14,42,51,2,56,45,20,8,52,54,94,188,151,51,5,4,8,4,143]⟩,⟨[fr760,fr53,fr932,fr933,fr934,fr57,fr202,fr935,fr936,fr937,fr938,fr939,fr389,fr71,fr941,fr1085,fr908,fr944,fr1222,fr1223,fr945,fr1224,fr1225,fr946,fr1226],[28,84,13,12,27,112,112,14,14,8,224,28,72,15,13,4,48,188,24,7,16,4,2,28,20]⟩,⟨[fr2,fr41,fr613,fr147,fr90,fr205,fr1227,fr1228,fr1229,fr735,fr952,fr1197,fr736,fr442,fr568,fr1230,fr1200,fr955,fr124,fr1231,fr1232,fr1233,fr1234,fr144],[3,29,8,8,34,80,2,2,2,50,16,8,8,16,9,8,4,30,24,1,4,8,1,12]⟩,⟨[fr81,fr82,fr198,fr1237,fr1238,fr1239,fr87,fr1240,fr205,fr1241,fr1242,fr1243,fr1244,fr1085,fr30,fr1245,fr238,fr1246,fr1247,fr100,fr1248,fr1249,fr1250,fr103],[136,24,364,136,91,91,384,16,304,84,16,400,91,64,560,72,168,204,312,165,32,64,32,8]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr288,fr767,fr202,fr1060,fr902,fr71,fr891,fr1085,fr908,fr905,fr366,fr794,fr894,fr1214,fr896,fr1052,fr825],[48,40,80,72,80,8,27,40,168,96,8,224,21,27,24,8,212,20,16,24,12,8,32,16]⟩,⟨[fr760,fr53,fr932,fr1163,fr313,fr202,fr1164,fr6,fr1165,fr1166,fr1167,fr1253,fr71,fr941,fr557,fr832,fr1254,fr43,fr1169,fr52,fr288,fr1176,fr995,fr1255],[32,150,17,38,232,306,26,52,26,16,262,16,15,17,20,52,16,52,208,18,48,16,54,2]⟩,⟨[fr760,fr761,fr762,fr976,fr977,fr76,fr120,fr814,fr205,fr855,fr921,fr978,fr152,fr979,fr980,fr981,fr557,fr87,fr982,fr769,fr983,fr366,fr984,fr985],[36,120,240,240,123,127,160,87,376,12,368,116,12,40,720,123,40,232,564,40,80,152,96,80]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr712,fr536,fr557,fr90,fr1280,fr1281,fr1282,fr1283,fr1284,fr1285,fr1286,fr1287,fr1070,fr1288,fr1021,fr507,fr294],[20,56,36,56,39,19,39,16,24,52,56,8,4,112,16,39,24,92,92,64,80,16,12]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr712,fr536,fr557,fr90,fr1280,fr1281,fr1321,fr1283,fr1322,fr1323,fr1286,fr1287,fr769,fr1324,fr1021,fr1325,fr294],[20,56,92,56,39,19,39,16,24,52,56,8,4,112,16,39,24,92,36,64,80,16,12]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr712,fr536,fr557,fr90,fr1280,fr1281,fr1282,fr1283,fr1284,fr1285,fr1286,fr1287,fr1070,fr1355,fr1288,fr1021,fr507],[20,56,36,56,39,19,39,16,24,52,56,8,4,112,16,39,24,92,92,12,64,80,16]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr712,fr536,fr557,fr90,fr1280,fr1281,fr1321,fr1283,fr1322,fr1323,fr1286,fr1287,fr1355,fr769,fr1324,fr1021,fr1325],[20,56,92,56,39,19,39,16,24,52,56,8,4,112,16,39,24,92,12,36,64,80,16]⟩,⟨[fr276,fr277,fr278,fr659,fr556,fr557,fr130,fr1396,fr1397,fr1398,fr1399,fr663,fr1016,fr1017,fr1400,fr1070,fr100,fr554,fr1401,fr1402,fr609,fr1403,fr1404],[20,56,56,75,75,124,52,8,4,112,16,75,88,24,92,192,45,36,72,108,224,16,56]⟩,⟨[fr276,fr277,fr278,fr659,fr313,fr556,fr557,fr130,fr281,fr969,fr970,fr284,fr1428,fr663,fr972,fr878,fr756,fr1070,fr288,fr973,fr1402,fr609,fr1278],[20,56,56,47,11,47,40,52,56,8,4,112,16,47,4,24,92,108,36,16,80,112,16]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr6,fr1022,fr1257,fr1461,fr1462,fr1463,fr1464,fr1025,fr1026,fr723,fr1465,fr288,fr1262,fr1324,fr1021,fr1278],[15,42,81,42,47,20,17,39,42,6,3,84,12,47,3,48,22,47,27,12,60,84,12]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr712,fr557,fr6,fr1022,fr1257,fr1481,fr1462,fr1482,fr1323,fr1025,fr1483,fr723,fr92,fr1484,fr1324,fr1021,fr1485],[20,56,108,56,47,11,47,40,52,56,8,4,112,16,47,4,24,92,36,16,80,112,16]⟩,⟨[fr276,fr277,fr493,fr494,fr646,fr520,fr1549,fr521,fr229,fr87,fr1550,fr92,fr589,fr513,fr500,fr1551,fr586,fr502,fr1552,fr524,fr1553,fr1554,fr1336,fr507],[138,276,8,276,354,14,501,112,714,1480,68,68,34,936,136,354,104,182,136,258,483,69,68,136]⟩,⟨[fr276,fr277,fr278,fr659,fr313,fr520,fr1625,fr1626,fr205,fr1627,fr1628,fr1629,fr152,fr1630,fr1631,fr1632,fr1633,fr561,fr1634,fr769,fr1635,fr609,fr1325,fr1636],[10,28,28,23,10,8,14,2,26,3,28,4,3,2,56,8,23,4,32,18,32,40,8,6]⟩,⟨[fr81,fr82,fr1644,fr246,fr202,fr1645,fr1646,fr1647,fr1648,fr1649,fr1650,fr1651,fr120,fr1652,fr1653,fr1654,fr6,fr1655,fr1245,fr57,fr1656,fr1657,fr1658,fr1659,fr1660],[1344,104,1006,328,104,241,205,1024,378,64,1050,460,1024,200,1312,32,28,672,392,360,32,2100,2416,336,32]⟩,⟨[fr2,fr4,fr130,fr6,fr483,fr1661,fr1662,fr1663,fr1664,fr485,fr1665,fr1666,fr155,fr1343,fr209,fr66,fr1667,fr1668,fr124,fr69,fr1669,fr1670,fr1671,fr1672],[98,1418,7598,1428,3730,42,512,42,1865,3730,76,7598,256,14408,6838,314,256,84,6398,5852,149,254,256,2]⟩,⟨[fr2,fr4,fr5,fr56,fr6,fr106,fr7,fr90,fr9,fr12,fr1707,fr1708,fr802,fr16,fr442,fr1709,fr211,fr19,fr41,fr125,fr115,fr1710,fr1711],[16,282,127,24,472,13,378,288,32,32,18,472,72,127,16,72,72,66,11,141,92,72,127]⟩,⟨[fr81,fr82,fr977,fr313,fr19,fr90,fr1756,fr1757,fr1758,fr1759,fr1760,fr1761,fr1762,fr1763,fr1085,fr236,fr1764,fr1765,fr1766,fr1767,fr1768,fr1769,fr1770,fr1771,fr1772],[98,21,2,202,2,42,14,63,56,14,350,42,56,2,98,61,56,126,144,28,20,4,49,127,35]⟩,⟨[fr2,fr4,fr130,fr6,fr216,fr119,fr1800,fr1801,fr1712,fr261,fr120,fr1713,fr572,fr136,fr1343,fr209,fr66,fr1667,fr1668,fr124,fr69,fr1802,fr1803,fr1804],[98,1418,6406,1428,149,3134,42,512,42,1567,3134,76,6406,256,12024,5646,314,256,84,5206,4660,254,256,2]⟩,⟨[fr2,fr145,fr3,fr146,fr147,fr90,fr205,fr1805,fr1806,fr1807,fr1808,fr554,fr1809,fr219,fr1699,fr156,fr1810,fr471,fr19,fr20,fr1183,fr1811,fr438,fr1812],[15,4,57,62,21,306,252,35,24,58,47,24,12,306,48,25,48,32,18,116,41,48,38,21]⟩,⟨[fr276,fr277,fr493,fr520,fr1848,fr521,fr205,fr1849,fr1081,fr1850,fr1851,fr1852,fr313,fr1853,fr53,fr1854,fr603,fr881,fr190,fr1855,fr1856,fr1857,fr1858,fr1859,fr1860],[22,252,2,26,364,32,412,104,12,412,252,364,36,126,720,208,164,390,266,81,338,410,63,364,2]⟩,⟨[fr2,fr3,fr4,fr5,fr56,fr6,fr106,fr7,fr119,fr120,fr476,fr14,fr477,fr57,fr16,fr32,fr478,fr479,fr211,fr480,fr24,fr481,fr25],[756,2608,10810,3874,1700,16004,203,1952,290,290,1250,16004,488,2453,3874,2310,488,26250,300,488,3874,188,92]⟩,⟨[fr81,fr82,fr977,fr313,fr19,fr1884,fr205,fr1885,fr1886,fr1887,fr1888,fr1889,fr1890,fr1085,fr1891,fr236,fr1892,fr1765,fr520,fr1893,fr1894,fr1895,fr1896,fr1897,fr105],[76,15,10,400,2,108,100,38,12,306,28,48,10,76,14,55,48,76,18,88,176,38,157,23,26]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr259,fr18,fr211,fr19,fr20,fr1386,fr21,fr22,fr23,fr24],[30,114,133,42,612,504,70,48,116,119,48,24,612,96,21,96,80,36,207,82,16,96,76,21]⟩,⟨[fr276,fr277,fr493,fr130,fr520,fr1773,fr205,fr85,fr1915,fr585,fr511,fr1776,fr554,fr560,fr1916,fr1778,fr1917,fr561,fr587,fr1918,fr1427,fr1919,fr1920,fr1921,fr1922],[84,168,72,152,872,471,2004,2016,74,210,328,545,210,96,2004,168,84,631,1107,168,68,168,42,8,108]⟩,⟨[fr81,fr82,fr313,fr1644,fr1645,fr1646,fr90,fr1930,fr1931,fr1932,fr1933,fr1934,fr12,fr1935,fr53,fr1936,fr1654,fr1655,fr1245,fr1937,fr1657,fr1938,fr1939,fr1940,fr1941],[5056,516,12584,10450,4703,4355,2808,4128,6670,4080,9198,696,4128,1752,23472,4384,672,2528,4188,672,18396,408,1264,4140,264]⟩,⟨[fr2,fr3,fr4,fr130,fr106,fr1301,fr1960,fr1961,fr565,fr524,fr1962,fr328,fr15,fr209,fr1963,fr1964,fr603,fr19,fr41,fr1965,fr1966,fr1967,fr1968,fr1969],[38,830,1494,4516,1569,1218,2380,2380,1080,1218,350,4516,56,632,56,4760,2170,234,4293,6996,4760,56,1006,56]⟩,⟨[fr81,fr82,fr1644,fr246,fr202,fr1645,fr1646,fr1647,fr1648,fr1649,fr1650,fr1651,fr120,fr1652,fr1653,fr1654,fr6,fr1655,fr1245,fr57,fr1656,fr1657,fr1658,fr1659,fr1660],[1344,104,1006,328,104,241,205,1024,378,64,1050,460,1024,200,1312,32,28,672,392,360,32,2100,2416,336,32]⟩,⟨[fr2,fr4,fr5,fr56,fr6,fr106,fr7,fr90,fr9,fr12,fr1707,fr1708,fr802,fr16,fr1709,fr211,fr124,fr19,fr41,fr125,fr115,fr1710,fr1711],[2,30,14,2,52,1,42,32,4,4,2,52,8,14,8,8,2,6,1,16,10,8,14]⟩,⟨[fr2,fr3,fr4,fr56,fr130,fr106,fr1301,fr1960,fr2041,fr2042,fr565,fr524,fr2043,fr328,fr1749,fr2044,fr2045,fr2046,fr211,fr124,fr41,fr1183,fr2047,fr2048],[640,3400,6728,932,19004,3842,5458,6384,3896,6384,3793,5458,1216,19004,1312,16664,1312,12768,1164,1740,8591,1272,1312,148]⟩,⟨[fr276,fr277,fr493,fr130,fr520,fr1773,fr205,fr85,fr1915,fr585,fr511,fr1776,fr554,fr560,fr1916,fr1777,fr1778,fr1917,fr561,fr587,fr1918,fr2060,fr1919,fr1920,fr1922],[252,504,172,368,2256,1257,5100,5208,114,662,960,1371,662,248,5100,112,392,252,1597,2837,392,176,392,126,300]⟩]
private theorem frk22:FQ.allOk 24 frc22=true:=by decide +kernel
private noncomputable def frc23:List FQ.C:=[⟨[fr81,fr82,fr313,fr1644,fr1645,fr1646,fr90,fr1930,fr1931,fr1932,fr1933,fr1934,fr12,fr1935,fr53,fr1936,fr1654,fr1655,fr1245,fr1937,fr1657,fr1938,fr1939,fr1940,fr1941],[5056,516,12584,10450,4703,4355,2808,4128,6670,4080,9198,696,4128,1752,23472,4384,672,2528,4188,672,18396,408,1264,4140,264]⟩,⟨[fr2,fr3,fr4,fr130,fr106,fr1301,fr1960,fr1961,fr565,fr524,fr1962,fr328,fr15,fr209,fr1963,fr1964,fr603,fr19,fr41,fr1965,fr1966,fr1967,fr1968,fr1969],[38,830,1494,4516,1569,1218,2380,2380,1080,1218,350,4516,56,632,56,4760,2170,234,4293,6996,4760,56,1006,56]⟩,⟨[fr2,fr3,fr129,fr56,fr130,fr325,fr7,fr2091,fr2092,fr1666,fr1683,fr2093,fr442,fr478,fr85,fr211,fr198,fr69,fr70,fr2094,fr2095,fr2096,fr144],[94,502,2776,328,7316,97,768,945,180,7316,192,2776,384,192,1890,170,5843,4510,995,192,2776,22,90]⟩,⟨[fr2,fr3,fr129,fr56,fr58,fr6,fr483,fr2091,fr485,fr2092,fr2105,fr2106,fr2107,fr442,fr2108,fr85,fr266,fr19,fr68,fr125,fr2109,fr2110,fr1821],[1,287,424,189,118,2110,2,252,2,48,1342,192,424,376,192,504,942,426,1202,753,592,192,424]⟩,⟨[fr276,fr277,fr659,fr100,fr2188,fr1626,fr205,fr1923,fr2189,fr152,fr2190,fr2191,fr2192,fr2151,fr2193,fr1025,fr2194,fr2195,fr926,fr2196,fr47,fr92,fr609,fr2197,fr2198],[10,28,22,3,44,36,26,11,4,11,2,56,8,20,22,8,4,9,20,4,3,18,36,2,28]⟩,⟨[fr276,fr277,fr659,fr100,fr712,fr536,fr90,fr558,fr2199,fr538,fr152,fr2208,fr1631,fr2204,fr2209,fr1085,fr972,fr779,fr2210,fr769,fr2211,fr609,fr2212,fr2213,fr2214],[306,612,82,408,82,114,2142,85,267,918,267,102,1836,612,82,92,39,520,1780,102,243,272,46,204,90]⟩]
private theorem frk23:FQ.allOk 24 frc23=true:=by decide +kernel
private noncomputable def frc24:List FQ.C:=[⟨[fr81,fr82,fr83,fr19,fr227,fr228,fr246,fr89,fr247,fr248,fr249,fr250,fr251,fr252,fr17,fr253,fr254,fr239,fr240,fr241,fr255,fr256,fr257,fr258,fr105],[12444,1552,12444,5116,12150,29850,14255,498,13148,6720,1280,54610,4016,14925,24368,4016,13440,26152,15850,71024,4016,22189,14925,46,8168]⟩,⟨[fr276,fr277,fr493,fr494,fr495,fr496,fr229,fr87,fr497,fr498,fr499,fr500,fr501,fr53,fr502,fr503,fr504,fr190,fr505,fr506,fr507,fr508,fr509,fr510],[93,186,88,186,1790,1402,2980,2688,400,128,2980,200,701,766,394,200,197,781,338,176,200,701,13,183]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr520,fr495,fr496,fr521,fr229,fr87,fr497,fr522,fr498,fr499,fr500,fr523,fr503,fr524,fr190,fr525,fr507,fr526,fr508,fr510],[36,72,11,72,270,85,266,125,23,588,336,56,16,16,588,64,125,64,78,162,128,64,68,125,8]⟩,⟨[fr276,fr277,fr493,fr494,fr130,fr495,fr496,fr521,fr229,fr87,fr497,fr522,fr498,fr499,fr500,fr501,fr502,fr503,fr524,fr190,fr525,fr507,fr526,fr508,fr510],[144,288,44,288,1290,1404,630,92,1932,1344,224,144,64,1932,256,315,340,256,312,228,512,256,272,315,32]⟩,⟨[fr0,fr643,fr277,fr671,fr672,fr673,fr712,fr76,fr6,fr713,fr714,fr715,fr716,fr717,fr718,fr719,fr720,fr721,fr722,fr723,fr724,fr725,fr656,fr726,fr727],[62,30,60,54,60,24,24,30,126,6,6,168,18,6,24,28,6,36,18,150,262,32,18,17,7]⟩,⟨[fr0,fr643,fr277,fr671,fr672,fr673,fr57,fr712,fr76,fr6,fr7,fr728,fr675,fr716,fr717,fr718,fr720,fr721,fr729,fr730,fr731,fr732,fr725,fr656,fr733],[128,40,80,72,80,39,15,39,32,168,288,8,224,16,16,39,16,84,36,16,164,64,52,16,32]⟩,⟨[fr0,fr643,fr277,fr749,fr659,fr313,fr556,fr76,fr130,fr750,fr751,fr752,fr284,fr753,fr754,fr721,fr755,fr205,fr756,fr288,fr725,fr757,fr758,fr759,fr295],[52160,17800,35600,35600,28575,23967,28575,1448,6744,64640,24564,5000,95360,8480,28575,19440,8480,49128,60596,21960,38100,35936,8480,480,17600]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr865,fr841,fr866,fr843,fr867,fr71,fr789,fr868,fr840,fr845,fr46,fr812,fr273,fr365,fr794,fr869,fr870,fr871,fr872],[164,9,110,14,110,41,158,46,2,51,6,123,41,11,202,86,142,223,1349,158,3,6,372,1,379]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr288,fr767,fr768,fr769,fr888,fr889,fr71,fr890,fr891,fr90,fr892,fr812,fr893,fr366,fr894,fr895,fr896,fr897,fr898],[106,130,260,234,260,56,85,156,546,84,84,26,728,21,4,85,52,648,254,190,78,44,2,56,152,256]⟩,⟨[fr760,fr996,fr114,fr997,fr998,fr49,fr999,fr205,fr202,fr6,fr1000,fr1001,fr1002,fr1003,fr1004,fr71,fr981,fr851,fr1005,fr1006,fr53,fr1007,fr1008,fr1009],[32,24,72,24,21,8,20,120,192,48,12,8,224,24,8,11,21,48,8,188,112,16,32,32]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr12,fr85,fr202,fr786,fr787,fr788,fr71,fr1011,fr789,fr1012,fr790,fr791,fr811,fr69,fr366,fr1010,fr795,fr995],[32,40,80,72,80,73,228,168,168,8,224,2,159,30,73,30,20,2,200,236,20,14,2,32]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr205,fr202,fr906,fr907,fr788,fr71,fr1011,fr789,fr1012,fr908,fr791,fr917,fr0,fr366,fr1010,fr795,fr995],[32,40,80,72,80,73,236,168,168,8,224,2,159,30,73,30,248,2,200,228,20,14,2,32]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr12,fr85,fr202,fr1039,fr921,fr554,fr1040,fr843,fr1041,fr789,fr1042,fr927,fr1043,fr893,fr366,fr1010,fr846,fr1009],[2,10,20,18,20,8,3,18,42,72,3,12,3,2,56,8,8,8,44,6,17,8,8,8,8]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr205,fr202,fr906,fr907,fr788,fr71,fr1011,fr789,fr1012,fr908,fr791,fr917,fr304,fr366,fr1010,fr795,fr995],[32,40,80,72,80,73,236,168,168,8,224,2,159,30,73,30,20,2,200,228,20,14,2,32]⟩,⟨[fr760,fr996,fr114,fr997,fr998,fr49,fr999,fr205,fr202,fr6,fr1000,fr1001,fr1002,fr1003,fr1004,fr71,fr981,fr851,fr1005,fr1006,fr53,fr1048,fr1008,fr1009],[32,24,72,24,21,8,20,120,192,48,12,8,224,24,8,11,21,48,8,188,112,16,32,32]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr886,fr887,fr87,fr1049,fr858,fr1062,fr779,fr890,fr891,fr1063,fr840,fr791,fr1064,fr1065,fr273,fr366,fr1066,fr896,fr825,fr872],[52,30,60,54,60,6,10,126,6,168,5,6,13,10,13,20,5,192,42,20,10,1,11,4,24]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr814,fr49,fr205,fr202,fr906,fr907,fr788,fr87,fr1011,fr789,fr776,fr1012,fr791,fr918,fr919,fr366,fr795,fr1090,fr797],[14,10,20,18,20,2,9,6,42,12,2,56,4,9,4,2,2,4,4,70,21,5,4,1,8]⟩,⟨[fr760,fr761,fr762,fr763,fr764,fr765,fr766,fr767,fr768,fr769,fr770,fr771,fr772,fr71,fr774,fr775,fr776,fr777,fr778,fr780,fr52,fr366,fr965,fr782,fr783],[840,200,400,74,400,285,134,2940,536,536,140,2752,152,555,285,3520,1184,562,152,2240,712,100,76,152,204]⟩,⟨[fr760,fr798,fr53,fr785,fr814,fr205,fr202,fr1194,fr1195,fr1196,fr801,fr1197,fr789,fr1198,fr803,fr1199,fr1200,fr805,fr191,fr1201,fr1202,fr1203,fr1204,fr1205,fr808,fr809],[32,9,43,21,64,102,80,6,6,6,150,16,21,8,27,16,12,94,75,3,12,8,4,16,3,44]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr6,fr1346,fr1347,fr485,fr1348,fr1349,fr662,fr1085,fr1350,fr1351,fr1287,fr1352,fr1353,fr1021,fr668,fr1354,fr1162],[20,40,36,40,29,28,24,84,20,80,20,4,112,16,27,29,16,100,56,60,48,16,8,24]⟩,⟨[fr276,fr277,fr493,fr494,fr646,fr520,fr85,fr585,fr511,fr554,fr560,fr513,fr514,fr1085,fr1425,fr516,fr504,fr1426,fr524,fr1427,fr1335,fr1336,fr517,fr555],[4,8,4,8,19,20,84,8,84,8,4,104,16,7,19,16,76,26,12,4,50,24,16,38]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr1502,fr7,fr1503,fr1266,fr120,fr1504,fr1268,fr1269,fr1198,fr1505,fr1271,fr1506,fr1507,fr1508,fr1509,fr1021,fr1278,fr1510],[12,24,36,24,21,28,24,4,84,16,104,16,4,112,16,11,21,16,100,32,16,64,32,16,20]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr57,fr47,fr1502,fr7,fr1503,fr1266,fr120,fr1504,fr1268,fr1269,fr1505,fr1271,fr1506,fr1516,fr603,fr1508,fr1509,fr1021,fr1278,fr1510],[3,6,9,6,7,14,13,1,21,4,42,4,1,28,4,7,4,18,7,32,4,24,8,4,13]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr205,fr1746,fr1747,fr11,fr1748,fr14,fr1749,fr1750,fr1751,fr139,fr69,fr1386,fr1752,fr1753,fr1754,fr1234,fr1755],[6,18,52,26,144,68,3,12,4,4,12,4,144,16,26,16,8,44,8,3,16,8,10,26]⟩,⟨[fr276,fr277,fr493,fr1773,fr1774,fr85,fr593,fr1789,fr560,fr1790,fr1777,fr1791,fr1792,fr313,fr1793,fr502,fr1794,fr1782,fr190,fr1427,fr1783,fr1795,fr1796,fr1797,fr1798,fr1799],[2302,9604,257,16204,16064,17342,240,2500,1302,18842,9484,120,8032,29052,4802,2891,120,5000,2616,12798,5308,18750,2401,9421,8032,212]⟩,⟨[fr2,fr3,fr129,fr130,fr325,fr7,fr1661,fr1816,fr1817,fr1666,fr155,fr1818,fr365,fr1819,fr1668,fr46,fr140,fr124,fr198,fr1306,fr125,fr1820,fr1671,fr308,fr1821],[6,18,63,100,22,44,48,48,4,100,16,63,32,16,96,108,16,10,120,8,59,72,16,10,63]⟩,⟨[fr81,fr82,fr19,fr1822,fr1841,fr90,fr1756,fr1650,fr1652,fr1842,fr1762,fr1843,fr1826,fr603,fr1844,fr1657,fr1845,fr100,fr65,fr1767,fr380,fr1846,fr1847,fr1831,fr1832,fr1833],[64,24,72,223,18,576,52,84,16,400,64,223,32,320,64,168,188,118,256,32,221,244,276,16,40,223]⟩,⟨[fr81,fr52,fr1970,fr30,fr1971,fr32,fr1972,fr1973,fr7,fr1974,fr1975,fr47,fr1976,fr39,fr1977,fr1978,fr1979,fr1980,fr1981,fr17,fr288,fr273,fr1982,fr1983,fr1984,fr1985],[152,496,946,2624,940,1408,810,1360,2720,1436,685,810,200,2624,120,32,76,32,2872,1544,264,2559,448,38,640,32]⟩,⟨[fr81,fr52,fr1970,fr30,fr1971,fr32,fr1972,fr1973,fr7,fr1974,fr1975,fr47,fr1976,fr39,fr1977,fr1978,fr1979,fr1980,fr1981,fr17,fr288,fr273,fr1982,fr1983,fr1984,fr1985],[152,496,946,2624,940,1408,810,1360,2720,1436,685,810,200,2624,120,32,76,32,2872,1544,264,2559,448,38,640,32]⟩,⟨[fr2,fr3,fr4,fr5,fr56,fr6,fr106,fr7,fr119,fr2085,fr120,fr2086,fr109,fr2087,fr1750,fr442,fr1819,fr229,fr140,fr41,fr125,fr2088,fr2089,fr2090],[28,124,230,387,56,692,14,256,30,210,30,40,692,64,387,8,64,420,60,586,315,64,387,4]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr106,fr7,fr90,fr9,fr2146,fr12,fr13,fr14,fr2087,fr1750,fr442,fr2147,fr229,fr140,fr2148,fr2149,fr225,fr1755,fr2150],[1349,13667,56580,20547,76676,5162,117786,50450,394,2211,394,6030,76676,1032,20547,16284,1032,4422,7968,1032,3949,15263,20547,962]⟩,⟨[fr2,fr296,fr3,fr4,fr5,fr6,fr7,fr90,fr9,fr2146,fr11,fr12,fr13,fr14,fr2087,fr1750,fr2147,fr229,fr19,fr2148,fr2163,fr1755,fr144,fr25],[10,57,38,93,7,204,44,64,1,31,79,1,8,204,32,7,32,62,12,32,16,7,6,2]⟩,⟨[fr276,fr277,fr659,fr100,fr712,fr536,fr90,fr205,fr2199,fr1280,fr2200,fr152,fr2201,fr2202,fr2203,fr2204,fr2205,fr1198,fr2195,fr779,fr2206,fr769,fr667,fr609,fr2207,fr294],[585,1638,294,313,294,468,1521,352,681,1462,234,681,117,3276,468,1170,294,362,389,1276,2872,1053,392,772,181,263]⟩]
private theorem frk24:FQ.allOk 25 frc24=true:=by decide +kernel
private noncomputable def frc25:List FQ.C:=[⟨[fr2,fr129,fr56,fr130,fr6,fr131,fr9,fr132,fr133,fr12,fr134,fr135,fr136,fr137,fr138,fr139,fr140,fr17,fr69,fr70,fr115,fr141,fr142,fr143,fr144,fr25],[9,91,37,352,102,3,16,6,6,16,6,352,24,91,24,12,24,179,202,66,27,24,48,91,4,8]⟩,⟨[fr81,fr82,fr83,fr227,fr228,fr229,fr89,fr230,fr231,fr232,fr233,fr234,fr235,fr17,fr236,fr237,fr238,fr239,fr240,fr241,fr242,fr243,fr103,fr244,fr245,fr105],[5678,806,5678,8647,14312,24072,374,4224,3213,612,24072,2112,7156,16472,2558,2112,6426,9850,6659,7776,6164,2112,3082,7156,14,3042]⟩,⟨[fr760,fr761,fr762,fr763,fr764,fr765,fr766,fr767,fr768,fr769,fr770,fr771,fr772,fr71,fr773,fr774,fr775,fr776,fr777,fr778,fr779,fr780,fr52,fr366,fr781,fr782,fr783],[1936,128,256,248,256,589,104,5712,1024,1024,272,5920,456,1347,152,589,7360,1840,1144,456,304,4276,1392,140,76,456,240]⟩,⟨[fr760,fr761,fr762,fr198,fr784,fr785,fr76,fr854,fr202,fr855,fr856,fr152,fr857,fr858,fr859,fr789,fr557,fr860,fr840,fr861,fr862,fr792,fr863,fr794,fr864,fr825],[139,80,328,144,328,139,16,64,148,11,84,11,16,448,64,139,302,96,496,64,168,316,417,32,64,226]⟩,⟨[fr760,fr761,fr762,fr763,fr962,fr764,fr765,fr120,fr814,fr766,fr767,fr768,fr769,fr770,fr771,fr772,fr774,fr1251,fr778,fr922,fr12,fr366,fr965,fr1206,fr1252,fr782,fr931],[967,426,852,46,2950,852,1139,686,172,205,2562,9,9,122,3324,136,1139,352,136,518,822,213,244,352,176,136,145]⟩,⟨[fr276,fr277,fr671,fr873,fr673,fr520,fr1264,fr7,fr1265,fr1266,fr120,fr1267,fr1268,fr1269,fr1270,fr1251,fr1271,fr1272,fr1273,fr1088,fr1274,fr1275,fr1021,fr1276,fr1277,fr1278,fr1279],[48,96,144,96,63,96,16,336,92,240,92,16,448,8,63,56,8,428,132,8,69,168,128,56,28,8,64]⟩,⟨[fr276,fr277,fr493,fr494,fr646,fr520,fr496,fr229,fr559,fr497,fr288,fr589,fr1333,fr500,fr1334,fr1251,fr503,fr504,fr524,fr389,fr1335,fr1336,fr1337,fr1338,fr507,fr555,fr510],[133,266,38,266,231,304,231,1197,262,1582,262,57,1520,46,231,182,46,1288,285,1460,924,380,182,91,46,601,114]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr106,fr7,fr119,fr948,fr85,fr1697,fr120,fr1698,fr109,fr1699,fr1700,fr1701,fr1702,fr1703,fr124,fr41,fr1704,fr1705,fr308,fr1706,fr25],[12,36,54,54,200,17,88,45,42,84,42,45,8,200,32,54,32,84,32,65,105,91,32,20,54,16]⟩,⟨[fr2,fr3,fr129,fr130,fr6,fr7,fr119,fr948,fr85,fr1712,fr120,fr1713,fr572,fr1180,fr1714,fr1715,fr139,fr1703,fr19,fr1070,fr69,fr70,fr1186,fr308,fr1716,fr25],[109,347,1201,4652,1372,906,246,56,112,56,246,76,4652,304,1201,304,112,304,30,2402,2742,886,304,155,1201,132]⟩,⟨[fr276,fr277,fr493,fr1773,fr1774,fr85,fr229,fr1775,fr1776,fr512,fr590,fr1777,fr1778,fr1779,fr313,fr1780,fr502,fr1781,fr1782,fr190,fr1427,fr1783,fr1784,fr1785,fr1786,fr1787,fr1788],[104,228,54,1509,922,1842,2060,10,112,100,1842,116,112,461,908,114,282,112,20,266,402,149,100,57,224,461,12]⟩,⟨[fr81,fr82,fr19,fr1822,fr7,fr90,fr1756,fr1650,fr1652,fr1823,fr1761,fr1824,fr1825,fr1826,fr603,fr1827,fr1657,fr46,fr683,fr239,fr1767,fr1828,fr1829,fr1830,fr1831,fr1832,fr1833],[52,9,27,195,426,66,6,32,6,426,28,24,195,26,204,24,64,2,270,276,12,77,120,24,13,15,195]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr205,fr149,fr1876,fr1877,fr1878,fr152,fr1879,fr1708,fr251,fr1700,fr1880,fr1200,fr69,fr1881,fr1882,fr1234,fr1883,fr25],[3,9,26,9,68,34,1,6,2,2,2,9,2,2,68,8,9,8,4,18,8,4,5,9,4]⟩,⟨[fr81,fr82,fr19,fr1822,fr7,fr1946,fr205,fr1947,fr1948,fr1949,fr152,fr1950,fr1951,fr1952,fr1953,fr1954,fr1955,fr254,fr304,fr1956,fr520,fr17,fr198,fr1957,fr1958,fr1959],[11872,198,946,12030,5020,94,3244,9248,5936,5785,9248,220,5020,11184,688,5936,688,11872,19124,680,408,6067,12030,2968,246,8]⟩,⟨[fr2,fr3,fr4,fr5,fr6,fr106,fr7,fr119,fr948,fr85,fr1697,fr120,fr1698,fr109,fr1699,fr1700,fr1701,fr1702,fr1703,fr124,fr41,fr1704,fr1705,fr308,fr1706,fr25],[12,36,54,54,200,17,88,45,42,84,42,45,8,200,32,54,32,84,32,65,105,91,32,20,54,16]⟩,⟨[fr2,fr129,fr130,fr6,fr131,fr205,fr149,fr2010,fr2011,fr152,fr2012,fr2013,fr940,fr2014,fr1880,fr1200,fr1703,fr17,fr69,fr70,fr115,fr2015,fr1234,fr2016,fr144,fr25],[9,91,352,102,3,74,16,6,6,16,6,352,24,91,24,12,24,179,202,66,27,24,11,91,4,8]⟩,⟨[fr81,fr82,fr19,fr1822,fr7,fr1946,fr205,fr1947,fr1948,fr1949,fr152,fr1950,fr1951,fr1952,fr1953,fr1954,fr1955,fr254,fr304,fr1956,fr520,fr17,fr198,fr1957,fr1958,fr1959],[11872,198,946,12030,5020,94,3244,9248,5936,5785,9248,220,5020,11184,688,5936,688,11872,19124,680,408,6067,12030,2968,246,8]⟩,⟨[fr276,fr277,fr493,fr520,fr1773,fr1774,fr85,fr1990,fr229,fr559,fr497,fr1776,fr288,fr589,fr590,fr2151,fr2152,fr1792,fr2153,fr2154,fr2155,fr2156,fr2157,fr2158,fr1798,fr2159,fr555],[5126,10252,600,7020,34796,15542,39406,282,66864,8548,10252,2866,8548,3184,39406,10044,208,7771,5126,208,1196,2563,755,8326,7771,522,532]⟩]
private theorem frk25:FQ.allOk 26 frc25=true:=by decide +kernel
private noncomputable def frc26:List FQ.C:=[⟨[fr81,fr82,fr83,fr19,fr84,fr85,fr86,fr87,fr88,fr89,fr90,fr91,fr92,fr93,fr94,fr95,fr96,fr97,fr98,fr99,fr100,fr46,fr101,fr102,fr103,fr104,fr105],[108,24,108,72,108,400,7,176,117,30,276,84,117,16,400,64,108,64,168,172,157,237,209,64,40,108,32]⟩]
private theorem frk26:FQ.allOk 27 frc26=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
set_option maxRecDepth 19000
set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part0 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·rcases d6 with d6|d6
  ·rcases r9 with r9|r9
   ·rcases c with c|c|c
    ·exact FQ.f1 frk0 0 ⟨c,plusaug89,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·exact FQ.f24 frk20 0 ⟨F,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,j8,m4,plusaug23,plusaug31,plusrootb157,r,r9,s3,x,trivial⟩
     ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·exact FQ.f1 frk0 1 ⟨plusaug23,plusone62,trivial⟩
       ·exact FQ.f23 frk18 0 ⟨N,Q,rowX63,a1,a3,a4,a9,b2,b4,b7,b8,bad62,c,c9,j8,m4,n3,p,plusaug89,plusone62,plusparA2,r,trivial⟩
       ·exact FQ.f1 frk0 2 ⟨plusone62,plusparA2,trivial⟩
       ·exact FQ.f6 frk6 0 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
       ·exact FQ.f21 frk15 0 ⟨F,rowX63,a1,a3,a4,a9,b4,b8,bad62,c,c9,j8,l9,m4,plusaug31,plusaug89,plusone62,plusparA2,plusrootb157,r,score61,trivial⟩
       ·exact FQ.f3 frk3 0 ⟨Q,d4,plusaug20,plusone62,trivial⟩
       ·exact FQ.f3 frk3 1 ⟨a1,c,plusaug89,plusone62,trivial⟩
      ·exact FQ.f27 frk26 0 ⟨C,F,J,N,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug20,plusaug31,plusparA2,r,r9,s3,x,trivial⟩
      ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
       ·exact FQ.f1 frk0 3 ⟨plusaug23,plusone62,trivial⟩
       ·exact FQ.f23 frk18 1 ⟨F,Q,U,rowX63,a1,a3,a4,a9,b4,bad62,c,c9,d6,j8,m4,p,plusaug31,plusaug89,plusone62,plusparA2,r,r9,s3,trivial⟩
       ·exact FQ.f24 frk20 1 ⟨F,Q,U,rowX63,a1,a3,a4,b1,b9,bad62,c,c9,d6,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusparA2,r,r9,s3,trivial⟩
       ·exact FQ.f6 frk6 1 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
       ·exact FQ.f26 frk25 0 ⟨F,U,rowX63,a1,a4,a9,b1,b2,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug31,plusaug89,plusone62,plusparA2,r,r9,s3,w,x,trivial⟩
       ·exact FQ.f3 frk3 2 ⟨Q,d4,plusaug20,plusone62,trivial⟩
       ·exact FQ.f3 frk3 3 ⟨a1,c,plusaug89,plusone62,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·exact FQ.f23 frk18 2 ⟨F,L,N,Q,U,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,m4,plusaug23,plusaug31,plusrootb157,r,r9,s3,x,trivial⟩
     ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
      ·exact FQ.f1 frk0 4 ⟨plusaug23,plusone62,trivial⟩
      ·exact FQ.f20 frk14 0 ⟨Q,rowX63,a3,a4,a9,b4,bad62,c,c9,j,j8,l9,m4,p,plusaug89,plusone62,plusrootb157,r,r9,trivial⟩
      ·exact FQ.f22 frk16 0 ⟨F,N,U,rowX63,a3,a4,a9,bad62,c,c9,d6,j8,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusrootb157,r,r9,s3,trivial⟩
      ·exact FQ.f10 frk9 0 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
      ·exact FQ.f22 frk16 1 ⟨F,N,U,rowX63,a4,a9,bad62,c,c9,d6,j8,m4,p,plusaug23,plusaug31,plusaug89,plusone62,plusrootb157,r,r9,s3,w,trivial⟩
      ·exact FQ.f3 frk3 4 ⟨Q,d4,plusaug20,plusone62,trivial⟩
      ·exact FQ.f6 frk6 2 ⟨rowX63,c,plusaug89,plusone62,plusrootb157,r9,trivial⟩
   ·rcases c with c|c|c
    ·exact FQ.f1 frk0 5 ⟨c,plusaug89,trivial⟩
    ·exact FQ.f24 frk20 2 ⟨F,N,Q,U,a1,a3,a4,a9,b0,b1,b9,bad62,c,c9,d6,e2,j8,m4,p,plusaug89,r,r9,s3,score62,trivial⟩
    ·exact FQ.f22 frk16 2 ⟨F,N,Q,U,a3,a4,a9,b0,b4,bad62,c,c9,d6,j8,m4,p,plusaug23,plusrootb157,r,r9,s3,score62,trivial⟩
  ·rcases r9 with r9|r9
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 6 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f26 frk25 1 ⟨C,F,J,Q,U,a1,b2,b4,b7,bad62,c,c9,d6,j8,l9,m4,n3,plusaug89,pluspolar62,plusrootb157,q2,r,r9,s3,score62,x,trivial⟩
     ·exact FQ.f25 frk24 0 ⟨C,F,J,N,Q,U,rowX63,b2,b4,b7,bad62,c,c9,d6,j8,m4,n3,plusaug89,pluspolar62,plusrootb157,r,r9,s3,score62,x,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 7 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f24 frk20 3 ⟨F,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,j8,m4,plusaug23,plusaug31,plusrootb157,r,r9,s3,x,trivial⟩
      ·exact FQ.f23 frk18 3 ⟨F,N,Q,U,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,plusrootb157,r,r9,s3,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 8 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f7 frk7 0 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
      ·exact FQ.f23 frk18 4 ⟨B,C,J,Q,U,b4,b7,bad62,c,d6,j8,l9,n3,plusaug23,plusaug31,plusaug89,pluspolar62.1,plusrootb157,r9,s3,score62,w,x,trivial⟩
   ·rcases c with c|c|c
    ·exact FQ.f1 frk0 9 ⟨c,plusaug89,trivial⟩
    ·exact FQ.f23 frk18 5 ⟨F,M,Q,U,a1,a3,a4,a9,b0,b8,bad62,c,c9,d6,j8,l9,m4,p,plusaug89,r,r9,s3,score62,trivial⟩
    ·exact FQ.f22 frk16 3 ⟨F,N,Q,U,a3,a4,a9,b0,b4,b8,bad62,c,c9,d6,j8,m4,p,plusrootb157,r,r9,s3,score62,trivial⟩
 ·rcases r7 with r7|r7
  ·rcases d6 with d6|d6
   ·rcases n9 with n9|n9
    ·rcases r9 with r9|r9
     ·rcases pluspolar62 with pluspolar62|pluspolar62
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 10 ⟨c,plusaug89,trivial⟩
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·exact FQ.f24 frk20 4 ⟨F,N,U,a1,a4,b0,b1,b9,bad62,c,c9,d6,j8,m4,p,plusaug23,plusaug42,plusaug89,pluspolar62,r,r7,r9,s3,x,trivial⟩
        ·exact FQ.f2 frk2 0 ⟨j8,plusaug42,q2,trivial⟩
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk0 11 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f23 frk18 6 ⟨N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,j8,m4,p,plusaug42,plusaug89,plusone62,pluspolar62,r,s3,x,trivial⟩
         ·exact FQ.f24 frk20 5 ⟨F,N,U,a1,a3,b7,bad62,c,c9,d6,j8,m4,n3,n9,p,plusaug23,plusaug42,plusone62,pluspolar62,q2,r,r9,s3,x,trivial⟩
         ·exact FQ.f10 frk9 1 ⟨a1,b4,b8,c,j8,plusaug20,plusaug89,plusone62,pluspolar62,q2,w,trivial⟩
         ·exact FQ.f24 frk20 6 ⟨F,N,U,a1,b7,bad62,c,c9,d6,j8,m4,n3,n9,plusaug42,plusaug89,plusone62,pluspolar62,plusrootb157,q2,r,r9,s3,score62,x,trivial⟩
         ·exact FQ.f3 frk3 5 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f3 frk3 6 ⟨a1,c,plusaug89,plusone62,trivial⟩
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk0 12 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f20 frk14 1 ⟨rowX63,a3,a4,b4,b7,bad62,c,d2,e9,j,j8,l9,n3,p,plusaug18,plusaug89,plusone62,pluspolar62,r9,trivial⟩
         ·exact FQ.f24 frk20 7 ⟨N,U,a3,b1,b7,b9,bad62,c,c9,d6,j8,m4,n3,n9,p,plusaug18,plusaug23,plusone62,pluspolar62,plusrootb157,r,r9,s3,x,trivial⟩
         ·exact FQ.f10 frk9 2 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
         ·exact FQ.f23 frk18 7 ⟨F,N,U,a3,b7,bad62,c,c9,d6,j8,m4,n3,n9,plusaug18,plusaug89,plusone62,pluspolar62,plusrootb157,r,r9,s3,score62,x,trivial⟩
         ·exact FQ.f3 frk3 7 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f6 frk6 3 ⟨rowX63,c,plusaug89,plusone62,plusrootb157,r9,trivial⟩
        ·exact FQ.f23 frk18 8 ⟨F,N,U,rowX63,b4,b7,bad62,c,c9,d6,j8,m4,n3,p,plusaug18,plusaug23,plusaug89,pluspolar62,plusrootb157,r,r9,s3,score62,trivial⟩
      ·rcases plusaug18 with plusaug18|plusaug18
       ·rcases c with c|c|c
        ·exact FQ.f1 frk0 13 ⟨c,plusaug89,trivial⟩
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk0 14 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f23 frk18 9 ⟨N,Q,U,a1,a3,a4,a9,b0,b8,bad62,c,c9,d6,j8,m4,p,plusaug18,plusaug89,plusone62,r,r9,s3,x,trivial⟩
         ·exact FQ.f11 frk10 0 ⟨U,d6,j8,plusaug18,plusone62,pluspolar62.1,q2,r9,s3,x,trivial⟩
         ·exact FQ.f10 frk9 3 ⟨a1,a9,b4,b8,c,j8,plusaug20,plusaug89,plusone62,q2,w,trivial⟩
         ·exact FQ.f20 frk14 2 ⟨F,U,a1,a3,a4,a9,bad62,c,d6,j8,l9,plusaug18,plusaug89,plusone62,pluspolar62.1,q2,r9,s3,score61,x,trivial⟩
         ·exact FQ.f3 frk3 8 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f3 frk3 9 ⟨a1,c,plusaug89,plusone62,trivial⟩
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk0 15 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f19 frk13 0 ⟨Q,a3,a4,a9,b0,b4,bad62,c,d2,e9,j8,l9,p,plusaug18,plusaug89,plusone62,pluspolar62.1,x,trivial⟩
         ·exact FQ.f11 frk10 1 ⟨U,d6,j8,plusaug18,plusone62,pluspolar62.1,q2,r9,s3,x,trivial⟩
         ·exact FQ.f10 frk9 4 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
         ·exact FQ.f20 frk14 3 ⟨F,U,a3,a4,a9,bad62,c,d6,j8,l9,plusaug18,plusaug89,plusone62,pluspolar62.1,plusrootb157,q2,r9,s3,score61,x,trivial⟩
         ·exact FQ.f3 frk3 10 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f4 frk4 0 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·rcases e1 with e1|e1
         ·exact FQ.f4 frk4 1 ⟨a9,d4,e1,e2,j8,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f1 frk0 16 ⟨c,plusaug89,trivial⟩
          ·exact FQ.f23 frk18 10 ⟨F,N,Q,U,rowX63,a1,a4,b0,b3,b4,bad62,c,c9,d6,e1,m4,p,plusaug18,plusaug23,plusaug42,pluspolar62.2,r,s3,trivial⟩
          ·exact FQ.f22 frk16 4 ⟨F,L,U,rowX63,a4,b3,b4,bad62,c,c9,d6,e1,l9,m4,p,plusaug18,plusaug23,plusaug42,pluspolar62.1,plusrootb157,r,r9,trivial⟩
        ·exact FQ.f2 frk2 1 ⟨j8,plusaug42,q2,trivial⟩
        ·exact FQ.f2 frk2 2 ⟨plusaug18,plusaug42,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 17 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f24 frk20 8 ⟨F,N,Q,U,a1,a3,a4,a9,b0,b1,b9,bad62,c,c9,d6,e2,j8,m4,p,plusaug89,r,r9,s3,score62,trivial⟩
      ·exact FQ.f22 frk16 5 ⟨F,N,Q,U,a3,a4,a9,b0,b4,bad62,c,c9,d6,j8,m4,p,plusaug23,plusrootb157,r,r9,s3,score62,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 18 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f24 frk20 9 ⟨F,N,Q,U,rowX63,a1,a3,b0,b1,b9,bad62,c,c9,d4,d6,j4,m4,n9,p,r,s3,score62,x,trivial⟩
     ·exact FQ.f21 frk15 1 ⟨F,N,Q,rowX63,a3,a9,b0,b1,b4,b9,bad62,c,c9,m4,n9,p,plusaug20,plusrootb157,r,score62,x,trivial⟩
   ·rcases pluspolar62 with pluspolar62|pluspolar62
    ·rcases c with c|c|c
     ·exact FQ.f1 frk0 19 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f25 frk24 1 ⟨B,C,F,J,Q,U,a1,a4,b4,bad62,c,c9,d6,j8,l9,m4,p,plusaug89,pluspolar62,plusrootb157,r,s3,score62,x,trivial⟩
     ·exact FQ.f24 frk20 10 ⟨B,C,F,J,Q,U,a4,b0,b4,bad62,c,c9,d6,j8,l9,m4,p,plusaug89,pluspolar62,plusrootb157,r,s3,score62,x,trivial⟩
    ·rcases r9 with r9|r9
     ·rcases plusaug31 with plusaug31|plusaug31
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 20 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk20 11 ⟨F,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,j8,m4,plusaug23,plusaug31,plusrootb157,r,r9,s3,x,trivial⟩
       ·exact FQ.f23 frk18 11 ⟨F,N,Q,U,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,plusrootb157,r,r9,s3,x,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 21 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f7 frk7 1 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
       ·exact FQ.f23 frk18 12 ⟨B,C,J,Q,U,b4,b7,bad62,c,d6,j8,l9,n3,plusaug20,plusaug23,plusaug31,plusaug89,pluspolar62.1,plusrootb157,s3,score62,w,x,trivial⟩
     ·rcases c with c|c|c
      ·exact FQ.f1 frk0 22 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f23 frk18 13 ⟨F,M,Q,U,a1,a3,a4,a9,b0,b8,bad62,c,c9,d6,j8,l9,m4,p,plusaug89,r,r9,s3,score62,trivial⟩
      ·exact FQ.f22 frk16 6 ⟨F,N,Q,U,a3,a4,a9,b0,b4,b8,bad62,c,c9,d6,j8,m4,p,plusrootb157,r,r9,s3,score62,trivial⟩
  ·rcases c with c|c|c
   ·exact FQ.f1 frk0 23 ⟨c,plusaug89,trivial⟩
   ·rcases d6 with d6|d6
    ·exact FQ.f25 frk24 2 ⟨B,C,F,J,M,N,Q,U,rowX63,a1,a4,b4,b8,bad62,c,c9,d6,m4,plusaug23,plusaug89,q2,r,r7,s3,x,trivial⟩
    ·exact FQ.f25 frk24 3 ⟨B,C,F,J,M,Q,U,rowX63,a1,a4,b4,b8,bad62,c,c9,d6,l9,m4,plusaug23,plusaug89,q2,r,r7,s3,x,trivial⟩
   ·exact FQ.f22 frk16 7 ⟨B,C,F,J,M,a4,b3,b4,b7,bad62,c,c9,l9,m4,n3,p,plusaug23,plusaug89,plusrootb157,r,r7,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part1 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (a4:0≤ H)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases j8 with j8|j8
 ·exact tree67NrFlat_part0 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f1 frk0 24 ⟨c,plusaug89,trivial⟩
  ·exact FQ.f24 frk20 12 ⟨B,C,J,M,N,Q,rowX63,a1,a4,b1,b4,b8,b9,bad62,c,c9,d4,j8,m4,p,plusaug23,plusaug89,r,trivial⟩
  ·exact FQ.f22 frk16 8 ⟨B,C,J,N,rowX63,a4,b1,b4,b9,bad62,c,c9,j8,l9,m4,p,plusaug23,plusaug89,plusrootb157,r,w,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusaug89 with plusaug89|plusaug89
 ·exact FQ.f23 frk18 14 ⟨B,C,F,J,M,Q,rowX63,a0,a4,a9,b0,b1,b9,bad62,c9,d4,j,j4,m4,plusaug89,plusrootb157,r,score62,trivial⟩
 ·exact tree67NrFlat_part1 M j4 U a4 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part3 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q2 with q2|q2
 ·exact tree67NrFlat_part2 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f20 frk14 4 ⟨F,M,Q,a0,a4,a9,b3,b8,bad62,c,c9,d4,j,m4,p,plusaug23,q2,r,w,x,trivial⟩
  ·exact FQ.f22 frk16 9 ⟨F,N,Q,a1,a4,a9,b1,b3,b8,b9,bad62,c,c9,d4,m4,p,plusaug20,plusaug23,q2,r,w,x,trivial⟩
  ·exact FQ.f20 frk14 5 ⟨F,Q,a3,a4,a9,b3,b8,bad62,c,c9,d4,j,m4,p,plusaug20,plusaug23,plusrootb157,q2,r,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases l9 with l9|l9
 ·exact tree67NrFlat_part3 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f23 frk18 15 ⟨B,C,F,J,M,a0,a3,a4,a9,b1,b4,b9,bad62,c,c9,e2,j,j4,l9,m4,old62,plusrootb157,r,trivial⟩
  ·exact FQ.f24 frk20 13 ⟨B,C,F,J,M,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,j,l9,m4,old62,plusrootb157,r,x,trivial⟩
  ·exact FQ.f20 frk14 6 ⟨B,C,F,J,M,N,a4,a9,b4,b8,bad62,c,j,j4,l9,old62,plusrootb157,w,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part5 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases A with A|A
 ·rcases e1 with e1|e1
  ·exact FQ.f4 frk4 2 ⟨A,a9,d4,e1,e2,trivial⟩
  ·rcases n3 with n3|n3
   ·rcases r9 with r9|r9
    ·rcases l9 with l9|l9
     ·rcases c1 with c1|c1|c1
      ·exact FQ.f22 frk16 10 ⟨B,C,J,rowX63,a3,a4,bad62,c,c1,c9,d1,e1,l9,m4,p,plusaug20,pluspolar62,plusrootb157,r,r9,trivial⟩
      ·exact FQ.f24 frk20 14 ⟨A,F,L,U,rowX63,a4,b2,b7,bad62,c,c1,c9,d6,e2,l9,m4,n3,p,plusaug20,pluspolar62,plusrootb157,r,r9,x,trivial⟩
      ·exact FQ.f22 frk16 11 ⟨A,F,L,U,rowX63,a3,a4,bad62,c,c1,c9,d1,d6,e1,l9,m4,plusaug20,plusaug23,pluspolar62,plusrootb157,r,r9,trivial⟩
     ·exact FQ.f24 frk20 15 ⟨A,B,C,F,J,L,U,a0,a4,bad62,c,c9,d6,e2,j,l9,m4,plusaug23,pluspolar62,plusrootb157,r,r9,score61,x,trivial⟩
    ·rcases l9 with l9|l9
     ·exact FQ.f24 frk20 16 ⟨B,C,J,L,U,a4,b0,b3,bad62,c,c9,d1,d6,e1,l9,m4,p,plusaug20,plusaug23,pluspolar62,plusrootb157,r,r9,score62,trivial⟩
     ·rcases I with I|I|I
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
        ·exact FQ.f24 frk20 17 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,e2,j,l9,m4,plusadv12,plusaug42,pluspolar62,plusrootb157,r,r9,trivial⟩
        ·exact FQ.f22 frk16 12 ⟨I,L,M,U,a0,a3,a4,b0,bad62,c,c9,d6,e1,j,l9,m4,plusadv12,plusrootb157,r,r9,trivial⟩
        ·exact FQ.f24 frk20 18 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,e2,j,m4,plusadv12,plusaug42,pluspolar62,plusrootb157,r,r9,x,trivial⟩
        ·exact FQ.f24 frk20 19 ⟨A,B,C,I,J,U,a0,a4,b0,bad62,c,c9,d1,d2,e2,e9,m4,p,plusadv12,plusaug42,pluspolar62,r,r9,x,trivial⟩
       ·exact FQ.f25 frk24 4 ⟨A,B,C,I,J,L,U,a0,a4,b4,bad62,c,c9,d2,d6,e2,e9,j,m4,p,plusaug42,pluspolar62,r,r9,x,trivial⟩
       ·exact FQ.f25 frk24 5 ⟨A,B,C,I,J,L,M,U,a0,a4,b0,bad62,c,c9,d2,d6,e9,j,l9,m4,p,plusaug42,pluspolar62,r,x,trivial⟩
      ·exact FQ.f19 frk13 1 ⟨F,I,L,M,U,a3,a4,b0,bad62,c,d6,e2,j,l9,r9,score61,trivial⟩
      ·exact FQ.f22 frk16 13 ⟨A,B,C,I,J,L,M,U,a4,b0,bad62,c,d6,e2,j,plusaug23,pluspolar62,r9,score61,x,trivial⟩
   ·exact FQ.f25 frk24 6 ⟨A,B,C,J,L,M,U,a0,a4,b4,b7,bad62,c,c9,d6,j,m4,n3,p,plusaug23,pluspolar62,plusrootb157,r,score62,x,trivial⟩
 ·rcases r9 with r9|r9
  ·rcases n9 with n9|n9
   ·rcases e1 with e1|e1
    ·exact FQ.f26 frk25 2 ⟨A,B,C,F,J,L,rowX63,a4,b1,b9,bad62,c,c9,d0,d2,d6,e1,e2,j,m4,n,p,plusaug20,pluspolar62,q4,r,score61,trivial⟩
    ·rcases r7 with r7|r7
     ·rcases n3 with n3|n3
      ·rcases I with I|I|I
       ·rcases plusaug18 with plusaug18|plusaug18
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·exact FQ.f24 frk20 20 ⟨A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j,m4,p,plusadv12,plusaug41,pluspolar62,plusrootb157,r,r9,x,trivial⟩
           ·exact FQ.f22 frk16 14 ⟨A,F,I,L,a3,a4,b0,bad62,c,c9,d6,j,m4,p,plusadv12,plusaug41,plusrootb157,r,r9,w,x,trivial⟩
           ·exact FQ.f24 frk20 21 ⟨A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j,m4,plusadv12,plusaug18,plusaug41,pluspolar62,plusrootb157,r,r9,score61,x,trivial⟩
           ·exact FQ.f23 frk18 16 ⟨A,B,C,I,J,U,a4,bad62,c,c9,d1,m4,p,plusadv12,plusaug41,pluspolar62,plusrootb157,r,r7,r9,score61,w,x,trivial⟩
          ·rcases j8 with j8|j8
           ·exact FQ.f21 frk15 2 ⟨A,I,K,L,a0,a3,a4,b0,bad62,c,d0,d6,j,j8,p,plusaug18,pluspolar62,plusrootb157,r,r9,x,trivial⟩
           ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
            ·exact FQ.f24 frk20 22 ⟨A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j8,m4,p,plusaug41,pluslocal67,plusparA2,plusrootb157,r,r9,w,x,trivial⟩
            ·exact FQ.f24 frk20 23 ⟨A,B,C,I,J,L,N,b7,bad62,c,c0,d0,d6,j8,n3,n9,plusaug41,pluslocal67,plusparA2,plusrootb157,r,r9,w,x,trivial⟩
            ·exact FQ.f23 frk18 17 ⟨A,B,C,I,J,L,M,b7,bad62,c,d0,d6,j,j8,n3,n9,plusaug41,pluslocal67,r9,score61,w,x,trivial⟩
            ·exact FQ.f1 frk0 25 ⟨pluslocal67,plusparA2,trivial⟩
            ·exact FQ.f26 frk25 3 ⟨A,B,C,I,J,L,M,rowX63,b0,b1,b7,b9,bad62,c,c9,d6,e1,j,j8,m4,n3,p,pluslocal67,plusrootb157,r,w,trivial⟩
            ·exact FQ.f25 frk24 7 ⟨A,B,C,I,J,L,b1,b7,bad62,c,c0,d0,d6,j,j8,n3,n9,plusaug18,plusaug41,pluslocal67,plusrootb157,r,r9,score61,x,trivial⟩
            ·exact FQ.f2 frk2 3 ⟨plusaug18,pluslocal67,trivial⟩
            ·exact FQ.f23 frk18 18 ⟨B,C,I,J,L,U,b7,bad62,c,d6,j,j8,n3,n9,plusaug18,plusaug41,pluslocal67,r7,r9,score61,x,trivial⟩
          ·exact FQ.f2 frk2 4 ⟨plusaug18,plusaug41,trivial⟩
         ·exact FQ.f25 frk24 8 ⟨A,B,C,I,J,K,L,N,a4,b1,b9,bad62,c,d0,d2,d6,n,p,plusaug18,plusparA2,pluspolar62,q,q4,r,r9,x,trivial⟩
         ·rcases l9 with l9|l9
          ·exact FQ.f23 frk18 19 ⟨A,B,C,I,J,K,L,rowX63,a3,a4,bad62,c,d0,d1,d6,l9,p,plusaug18,pluspolar62,plusrootb157,r,r9,x,trivial⟩
          ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
           ·exact FQ.f22 frk16 15 ⟨A,B,C,I,J,L,M,a4,bad62,c,d0,d6,j,l9,plusadv12,plusaug18,plusparA2,pluspolar62,r9,score61,x,trivial⟩
           ·exact FQ.f22 frk16 16 ⟨A,I,K,L,a3,a4,bad62,c,c9,d6,j,l9,m4,plusadv12,plusaug18,plusparA2,plusrootb157,r,r7,r9,x,trivial⟩
           ·exact FQ.f22 frk16 17 ⟨A,B,C,I,J,L,M,a4,bad62,c,d0,d6,j,l9,plusadv12,plusaug18,plusparA2,pluspolar62,r9,score61,x,trivial⟩
           ·exact FQ.f24 frk20 24 ⟨A,B,C,I,J,L,a0,a4,bad62,c,c9,d6,j,l9,m4,n,p,plusadv12,plusaug18,pluspolar62,q,r,r9,x,trivial⟩
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·exact FQ.f24 frk20 25 ⟨A,B,C,I,J,L,N,U,a4,b4,bad62,c,c9,d6,m4,p,plusaug18,plusaug42,pluspolar62,plusrootb157,r,r7,x,trivial⟩
         ·exact FQ.f24 frk20 26 ⟨A,B,C,I,J,L,M,N,rowX63,a4,bad62,c,c9,d0,d6,j,m4,n,p,plusaug42,pluspolar62,q,r,r7,x,trivial⟩
         ·exact FQ.f2 frk2 5 ⟨plusaug18,plusaug42,trivial⟩
       ·rcases c1 with c1|c1|c1
        ·exact FQ.f24 frk20 27 ⟨A,I,L,rowX63,a0,a3,a4,b2,b3,b7,bad62,c,c0,c1,c9,d0,d6,j,m4,n3,p,plusrootb157,r,r9,trivial⟩
        ·exact FQ.f24 frk20 28 ⟨F,I,L,U,rowX63,a4,b2,b7,bad62,c,c1,c9,d6,e1,j,m4,n3,p,plusaug20,pluspolar62,plusrootb157,r,r9,w,trivial⟩
        ·exact FQ.f22 frk16 18 ⟨A,F,I,L,U,rowX63,a3,a4,bad62,c,c1,c9,d6,j,m4,plusaug23,plusrootb157,r,r9,score61,x,trivial⟩
       ·exact FQ.f24 frk20 29 ⟨A,B,C,F,I,J,L,N,U,a4,bad62,c,c9,d6,e2,j,m4,pluspolar62,plusrootb157,r,r7,r9,score61,x,trivial⟩
      ·rcases pluscross67 with pluscross67|pluscross67
       ·exact FQ.f23 frk18 20 ⟨B,C,J,L,U,a0,a4,b4,b7,bad62,c,d6,e2,j,n3,p,plusaug23,pluscross67,pluspolar62,plusrootb157,r9,score62,trivial⟩
       ·exact FQ.f24 frk20 30 ⟨A,B,C,J,L,M,N,U,a4,b1,b4,b7,b9,bad62,c,d6,e1,n3,p,plusaug23,pluscross67,pluspolar62,plusrootb157,score61,trivial⟩
     ·exact FQ.f22 frk16 19 ⟨B,C,F,J,L,M,U,a4,bad62,c,d6,e2,j,p,plusaug23,pluspolar62,r7,r9,score61,x,trivial⟩
   ·exact FQ.f24 frk20 31 ⟨A,B,C,F,J,L,N,bad62,c,c9,d0,d6,e2,j,m4,n9,p,plusaug20,pluspolar62,r,r9,score61,score62,x,trivial⟩
  ·rcases I with I|I|I
   ·rcases plusrootb158 with plusrootb158|plusrootb158
    ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
     ·exact FQ.f24 frk20 32 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluspolar62,plusrootb157,r,r9,trivial⟩
     ·exact FQ.f25 frk24 9 ⟨A,C,I,J,L,a0,a3,a4,b0,b3,b7,bad62,c,c0,c9,d0,d6,j,m4,p,plusadv12,plusrootb157,r,r9,trivial⟩
     ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
      ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
       ·exact FQ.f24 frk20 33 ⟨A,B,C,I,J,L,M,N,a4,b0,b4,bad62,c,c9,d6,j,m4,n,plusadv12,pluslocal67,pluspolar62,plusrootb158,q,r,r9,trivial⟩
       ·exact FQ.f25 frk24 10 ⟨A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d2,d6,e9,j,m4,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9,trivial⟩
       ·exact FQ.f25 frk24 11 ⟨A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d2,d6,e9,j,m4,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9,trivial⟩
       ·exact FQ.f1 frk0 26 ⟨pluslocal67,plusparA2,trivial⟩
       ·exact FQ.f24 frk20 34 ⟨A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb157,r,r9,trivial⟩
       ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
        ·exact FQ.f24 frk20 35 ⟨A,B,C,I,J,L,M,N,a4,b0,b4,bad62,c,c9,d6,j,m4,n,plusadv12,plusaug40,pluspolar62,plusrootb158,q,r,r9,trivial⟩
        ·exact FQ.f24 frk21 0 ⟨B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,e2,j,m4,p,plusadv12,plusaug40,pluspolar62,plusrootb157,r,r9,x,trivial⟩
        ·exact FQ.f1 frk0 27 ⟨plusaug40,pluslocal67,trivial⟩
       ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
        ·exact FQ.f24 frk21 1 ⟨A,B,C,I,J,L,M,N,a4,b0,b4,bad62,c,c9,d6,j,m4,plusadv12,plusaug42,pluslocal67,pluspolar62,plusrootb158,r,r9,trivial⟩
        ·exact FQ.f22 frk16 20 ⟨B,C,I,J,L,M,N,a4,b4,bad62,c,d6,e2,j,p,plusadv12,plusaug42,pluspolar62,plusrootb158,r9,score62,trivial⟩
        ·exact FQ.f2 frk2 6 ⟨plusaug42,pluslocal67,trivial⟩
       ·exact FQ.f24 frk21 2 ⟨B,C,I,J,L,M,N,a4,b0,b4,bad62,c,c9,d6,e2,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9,trivial⟩
      ·exact FQ.f25 frk24 12 ⟨A,B,C,I,J,L,M,N,a4,b0,b1,b4,b9,bad62,c,c9,d6,m4,p,plusadv12,plusparA2,pluspolar62,plusrootb158,r,r9,trivial⟩
      ·exact FQ.f25 frk24 13 ⟨A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d2,d6,e9,j,m4,plusadv12,plusparA2,pluspolar62,plusrootb158,r,r9,trivial⟩
     ·exact FQ.f24 frk21 3 ⟨A,B,C,I,J,U,a0,a4,b0,bad62,c,c9,d1,d2,e9,m4,p,plusadv12,pluspolar62,plusrootb158,r,r9,x,trivial⟩
    ·rcases r7 with r7|r7
     ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
      ·exact FQ.f24 frk21 4 ⟨A,B,C,I,J,L,N,U,a4,b0,bad62,c,c9,d6,m4,n,p,plusaug41,pluspolar62,plusrootb158,q,r,r7,w,x,trivial⟩
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·exact FQ.f24 frk21 5 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluspolar62,plusrootb158,r,r9,trivial⟩
       ·exact FQ.f25 frk24 14 ⟨A,C,I,J,L,a0,a3,a4,b0,b3,b7,bad62,c,c0,c9,d0,d6,j,m4,p,plusadv12,plusrootb158,r,r9,trivial⟩
       ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
        ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
         ·exact FQ.f24 frk21 6 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,plusadv12,pluslocal67,plusparA2,pluspolar62,plusrootb158,r,r7,r9,w,trivial⟩
         ·exact FQ.f24 frk21 7 ⟨A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,j,m4,n,plusadv12,pluslocal67,pluspolar62,plusrootb158,q,r,r7,x,trivial⟩
         ·exact FQ.f23 frk18 21 ⟨A,B,C,I,J,K,L,M,a4,b0,bad62,c,d0,d6,j,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r7,r9,w,trivial⟩
         ·exact FQ.f1 frk0 28 ⟨pluslocal67,plusparA2,trivial⟩
         ·exact FQ.f24 frk21 8 ⟨A,B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r9,trivial⟩
         ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
          ·exact FQ.f24 frk21 9 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,plusadv12,plusaug40,plusparA2,pluspolar62,plusrootb158,r,r7,r9,w,trivial⟩
          ·exact FQ.f24 frk21 10 ⟨B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,e2,j,m4,p,plusadv12,plusaug40,pluspolar62,plusrootb158,r,r7,r9,trivial⟩
          ·exact FQ.f1 frk0 29 ⟨plusaug40,pluslocal67,trivial⟩
         ·exact FQ.f24 frk21 11 ⟨A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,m4,p,plusadv12,pluslocal67,plusparA2,pluspolar62,plusrootb158,r,r7,r9,trivial⟩
         ·exact FQ.f24 frk21 12 ⟨A,B,C,I,J,L,N,a4,b0,bad62,c,c9,d0,d6,j,m4,plusadv12,pluslocal67,pluspolar62,plusrootb158,r,r7,r9,x,trivial⟩
        ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
         ·exact FQ.f24 frk21 13 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,m4,n,plusadv12,plusaug42,plusparA2,pluspolar62,plusrootb158,q,r,r7,x,trivial⟩
         ·exact FQ.f1 frk0 30 ⟨plusaug41,plusaug42,trivial⟩
         ·exact FQ.f23 frk18 22 ⟨A,B,C,I,J,K,L,M,N,a4,b0,bad62,c,d0,d6,n,p,plusaug42,plusparA2,pluspolar62,q,r,r9,x,trivial⟩
        ·exact FQ.f23 frk18 23 ⟨A,B,C,I,J,K,L,M,a4,b0,bad62,c,d0,d6,n,plusadv12,plusparA2,pluspolar62,plusrootb158,q,r,r7,w,x,trivial⟩
       ·rcases j8 with j8|j8
        ·exact FQ.f24 frk21 14 ⟨A,B,C,I,J,L,a4,b0,bad62,c,c9,d0,d6,j,j8,m4,p,plusaug20,pluspolar62,plusrootb158,r,r7,x,trivial⟩
        ·rcases plusrootb159 with plusrootb159|plusrootb159
         ·exact FQ.f25 frk24 15 ⟨A,B,C,I,J,K,L,a4,bad62,c,c9,d1,d2,d6,e9,j8,m4,p,plusadv12,plusaug41,pluspolar62,plusrootb159,r,w,x,trivial⟩
         ·exact FQ.f23 frk18 24 ⟨A,B,C,I,J,K,L,a4,b0,bad62,c,d0,d6,n,p,plusadv12,plusaug20,pluspolar62,plusrootb159,q,r,r7,w,x,trivial⟩
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·exact FQ.f24 frk21 15 ⟨A,B,C,I,J,L,N,U,a4,b4,bad62,c,c9,d6,m4,p,plusaug41,plusaug42,pluspolar62,plusrootb158,r,r7,x,trivial⟩
       ·exact FQ.f24 frk21 16 ⟨A,B,C,I,J,L,N,a4,bad62,c,c9,d0,d6,j,m4,n,p,plusaug20,plusaug41,plusaug42,pluspolar62,q,r,r7,r9,trivial⟩
       ·exact FQ.f2 frk2 7 ⟨plusaug41,plusaug42,trivial⟩
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·exact FQ.f24 frk21 17 ⟨B,C,I,J,L,M,a4,b0,b3,bad62,c,c9,d0,d6,e2,j,m4,p,plusadv12,pluspolar62,plusrootb158,r,r7,x,trivial⟩
      ·exact FQ.f24 frk21 18 ⟨B,C,F,I,J,L,M,U,a0,a4,b0,b3,bad62,c,c9,d6,j,m4,p,plusadv12,plusrootb158,r,r7,r9,trivial⟩
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·exact FQ.f24 frk21 19 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,e2,j,m4,n,plusadv12,plusaug42,pluspolar62,plusrootb158,q,r,x,trivial⟩
       ·exact FQ.f24 frk21 20 ⟨A,B,C,I,J,L,M,N,a4,bad62,c,c9,d0,d6,e2,j,m4,n,p,plusaug42,pluspolar62,q,r,r9,x,trivial⟩
       ·rcases plusrootb160 with plusrootb160|plusrootb160
        ·exact FQ.f24 frk21 21 ⟨B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,j,m4,n,p,plusadv12,plusaug42,pluspolar62,plusrootb160,q,r,r7,x,trivial⟩
        ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
         ·exact FQ.f24 frk21 22 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,j,m4,n,plusadv12,plusaug42,pluslocal67,pluspolar62,plusrootb160,q,r,x,trivial⟩
         ·exact FQ.f23 frk18 25 ⟨A,B,C,I,J,K,L,N,a4,b0,bad62,c,d0,d6,j,n,plusadv12,plusaug42,pluslocal67,pluspolar62,q,r,r7,x,trivial⟩
         ·exact FQ.f23 frk18 26 ⟨A,B,C,I,J,K,L,M,a4,b0,bad62,c,d0,d6,j,n,plusadv12,plusaug42,pluslocal67,pluspolar62,plusrootb160,q,r,x,trivial⟩
         ·exact FQ.f23 frk18 27 ⟨A,B,C,I,J,K,L,M,N,a4,b0,bad62,c,d6,n,p,plusaug42,pluslocal67,pluspolar62,q,r,r7,x,trivial⟩
         ·exact FQ.f24 frk21 23 ⟨B,C,F,I,J,L,M,a4,b0,b3,bad62,c,c9,d0,d6,j,m4,p,plusadv12,pluslocal67,plusrootb160,r,r7,x,trivial⟩
         ·rcases plusaug40 with plusaug40|plusaug40|plusaug40
          ·exact FQ.f24 frk21 24 ⟨A,B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,j,m4,n,plusadv12,plusaug40,plusaug42,pluspolar62,plusrootb160,q,r,x,trivial⟩
          ·exact FQ.f24 frk21 25 ⟨B,C,I,J,L,M,a4,b0,bad62,c,c9,d0,d6,j,m4,p,plusadv12,plusaug40,plusaug42,pluspolar62,plusrootb160,r,r7,x,trivial⟩
          ·exact FQ.f1 frk0 31 ⟨plusaug40,pluslocal67,trivial⟩
         ·exact FQ.f2 frk2 8 ⟨plusaug42,pluslocal67,trivial⟩
         ·exact FQ.f24 frk21 26 ⟨B,C,I,J,L,M,N,a4,b0,bad62,c,c9,d6,j,m4,n,p,plusadv12,plusaug42,pluslocal67,pluspolar62,plusrootb160,q,r,x,trivial⟩
      ·exact FQ.f25 frk24 16 ⟨A,B,C,I,J,L,U,a0,a4,b0,bad62,c,c9,d1,d2,d6,e2,e9,m4,p,plusadv12,pluspolar62,r,r7,x,trivial⟩
   ·exact FQ.f24 frk21 27 ⟨A,B,C,I,J,L,a3,a4,b0,b3,bad62,c,c9,d0,d6,j,m4,p,plusaug20,plusaug23,plusrootb157,r,r9,score62,trivial⟩
   ·exact FQ.f24 frk21 28 ⟨A,B,C,I,J,L,M,N,U,a4,b0,b4,bad62,c,c9,d6,j,m4,plusaug23,pluspolar62,r,score61,score62,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part6 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
 (N:0≤ 1-z)
 (d4:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (w:0≤ -2*d+o)
 (e2:0≤ 1+2*d-o)
 (b9:0≤ 1-y)
 (b0:0≤ g₁)
 (b1:0≤ -a+2*o+i+y)
 (b3:0≤ g)
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q4 with q4|q4
 ·rcases A with A|A
  ·rcases l9 with l9|l9
   ·rcases plusaug31 with plusaug31|plusaug31
    ·exact FQ.f23 frk18 28 ⟨A,B,C,J,L,U,a4,b0,bad62,c,d6,d7,e2,l9,p,plusaug20,plusaug23,plusaug31,pluspolar62,plusrootb157,q,q4,x,trivial⟩
    ·rcases c1 with c1|c1|c1
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·exact FQ.f21 frk15 3 ⟨A,F,L,U,rowX63,a3,a4,a9,b0,bad62,c,c1,d4,d6,d7,l9,p,plusaug42,plusrootb157,q,q4,trivial⟩
      ·exact FQ.f22 frk16 21 ⟨A,L,U,rowX63,a0,a3,a4,bad62,c,c1,c9,d6,e2,l9,m4,p,plusaug20,plusaug31,plusaug42,pluspolar62,plusrootb157,r,trivial⟩
      ·exact FQ.f23 frk18 29 ⟨L,U,rowX63,a0,a3,a4,b0,b2,b7,bad62,c,c0,c1,d6,l9,p,plusaug20,plusaug31,plusaug42,pluspolar62,plusrootb157,r,trivial⟩
     ·exact FQ.f22 frk16 22 ⟨A,F,L,U,rowX63,a4,b0,bad62,c,c1,c9,d6,l9,m4,p,plusaug20,plusaug23,plusaug31,pluspolar62,plusrootb157,r,w,trivial⟩
     ·exact FQ.f21 frk15 4 ⟨F,K,L,U,rowX63,a3,a4,b0,bad62,c,c1,d1,d6,e2,l9,plusaug23,plusaug31,plusrootb157,r,trivial⟩
   ·exact FQ.f23 frk18 30 ⟨A,B,C,J,L,N,U,a4,b0,b4,bad62,c,d6,d7,e2,j,l9,p,plusaug23,pluspolar62,plusrootb157,q,q4,x,trivial⟩
  ·rcases e1 with e1|e1
   ·exact FQ.f25 frk24 17 ⟨A,B,C,F,J,L,rowX63,a4,b1,b9,bad62,c,c9,d0,d6,e1,e2,j,m4,p,plusaug20,pluspolar62,plusrootb157,r,score61,trivial⟩
   ·rcases n3 with n3|n3
    ·rcases r9 with r9|r9
     ·rcases plusaug18 with plusaug18|plusaug18
      ·rcases pluscross67 with pluscross67|pluscross67
       ·rcases c1 with c1|c1|c1
        ·exact FQ.f24 frk21 29 ⟨A,L,a3,a4,b0,b2,b7,bad62,c,c0,c1,d0,d6,d7,j,p,plusaug18,pluscross67,pluspolar62,plusrootb157,q,q4,r,r9,x,trivial⟩
        ·exact FQ.f24 frk21 30 ⟨F,L,U,a4,b0,b2,b7,bad62,c,c1,c9,d6,e1,j,m4,n3,p,plusaug18,plusaug20,pluscross67,pluspolar62,plusrootb157,r,r9,trivial⟩
        ·exact FQ.f23 frk18 31 ⟨A,F,L,U,a3,a4,b0,bad62,c,c1,c9,d6,d7,j,m4,plusaug18,pluscross67,pluspolar62,plusrootb157,q,q4,r,r9,score61,trivial⟩
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·rcases I with I|I|I
         ·exact FQ.f24 frk21 31 ⟨A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j,m4,p,plusaug41,pluscross67,pluspolar62,plusrootb157,r,r9,x,trivial⟩
         ·exact FQ.f25 frk24 18 ⟨A,F,I,L,U,a4,b0,b2,b7,bad62,c,c9,d6,d7,j,m4,n3,p,plusaug41,pluspolar62,plusrootb157,q,q4,r,r9,w,trivial⟩
         ·exact FQ.f24 frk21 32 ⟨A,B,C,F,I,J,L,N,U,a4,b1,b9,bad62,c,d6,d7,plusaug18,plusaug41,pluspolar62,plusrootb157,q,q4,r9,score61,x,trivial⟩
        ·rcases I with I|I|I
         ·rcases pluslocal67 with pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67|pluslocal67
          ·exact FQ.f24 frk21 33 ⟨A,B,C,I,J,L,M,N,a4,bad62,c,c9,d6,j,m4,p,pluscross67,pluslocal67,pluspolar62,plusrootb157,r,r9,x,trivial⟩
          ·rcases l9 with l9|l9
           ·exact FQ.f23 frk18 32 ⟨A,B,C,I,J,K,L,a3,a4,b0,bad62,c,d0,d6,l9,p,plusaug18,pluslocal67,pluspolar62,plusrootb157,r,x,trivial⟩
           ·exact FQ.f23 frk18 33 ⟨A,B,C,I,J,L,N,a4,bad62,c,d0,d6,d7,j,l9,plusaug41,pluscross67,pluslocal67,pluspolar62,plusrootb157,q,q4,r9,w,trivial⟩
          ·exact FQ.f23 frk18 34 ⟨A,B,C,I,J,L,rowX63,a3,a4,bad62,c,d0,d6,d7,e1,j,p,pluslocal67,pluspolar62,plusrootb157,q,q4,w,trivial⟩
          ·exact FQ.f24 frk21 34 ⟨A,B,C,I,J,K,L,N,a4,b1,b9,bad62,c,d0,d6,p,plusaug18,pluscross67,pluslocal67,pluspolar62,plusrootb157,r,r9,x,trivial⟩
          ·rcases l9 with l9|l9
           ·exact FQ.f24 frk21 35 ⟨A,B,C,I,J,K,L,rowX63,a3,a4,b0,bad62,c,d0,d6,d7,l9,p,plusaug18,pluspolar62,plusrootb157,q,q4,r,x,trivial⟩
           ·exact FQ.f24 frk22 0 ⟨A,B,C,I,J,L,N,a3,a4,b1,b9,bad62,c,d6,d7,j,l9,pluscross67,pluslocal67,pluspolar62,plusrootb157,q,q4,w,x,trivial⟩
          ·rcases l9 with l9|l9
           ·exact FQ.f24 frk22 1 ⟨A,B,C,I,J,K,L,rowX63,a3,a4,bad62,c,d0,d6,d7,l9,p,plusaug18,pluspolar62,plusrootb157,q,q4,r,r9,x,trivial⟩
           ·exact FQ.f24 frk22 2 ⟨A,B,C,I,J,L,N,a4,b1,bad62,c,d0,d6,d7,j,l9,plusaug18,plusaug41,pluscross67,pluslocal67,pluspolar62,plusrootb157,q,q4,r9,trivial⟩
          ·exact FQ.f2 frk2 9 ⟨plusaug18,pluslocal67,trivial⟩
          ·exact FQ.f22 frk16 23 ⟨A,I,K,L,a3,a4,bad62,c,d0,d6,d7,j,p,plusaug18,plusaug20,pluslocal67,plusrootb157,q,q4,r,r9,x,trivial⟩
         ·rcases c1 with c1|c1|c1
          ·exact FQ.f24 frk22 3 ⟨A,I,L,rowX63,a3,a4,b0,b2,b7,bad62,c,c0,c1,d0,d6,d7,j,p,plusaug18,pluspolar62,plusrootb157,q,q4,r,x,trivial⟩
          ·exact FQ.f24 frk22 4 ⟨F,I,L,U,a4,b0,b2,b7,bad62,c,c1,c9,d6,e1,j,m4,n3,p,plusaug20,pluspolar62,plusrootb157,r,r9,w,trivial⟩
          ·exact FQ.f23 frk18 35 ⟨A,F,I,L,U,rowX63,a3,a4,b0,bad62,c,c1,c9,d6,d7,j,m4,plusaug18,plusrootb157,q,q4,r,score61,trivial⟩
         ·exact FQ.f23 frk19 0 ⟨A,B,C,F,I,J,L,N,U,a3,a4,bad62,c,d6,d7,j,plusaug18,pluspolar62,plusrootb157,q,q4,r9,score61,x,trivial⟩
        ·exact FQ.f2 frk2 10 ⟨plusaug18,plusaug41,trivial⟩
      ·rcases I with I|I|I
       ·exact FQ.f23 frk19 1 ⟨A,B,C,I,J,L,N,rowX63,a4,b0,bad62,c,d0,d6,d7,e1,j,p,plusaug18,plusaug20,pluspolar62,plusrootb157,q,q4,trivial⟩
       ·exact FQ.f24 frk22 5 ⟨C,F,I,J,L,U,b0,b2,b3,b7,bad62,c,d6,d7,e1,j,n3,p,plusaug18,plusaug20,plusrootb157,q,q4,r9,trivial⟩
       ·exact FQ.f26 frk25 4 ⟨A,B,C,F,I,J,L,N,U,rowX63,a4,b1,b9,bad62,c,c9,d6,d7,m4,plusaug18,plusaug23,pluspolar62,plusrootb157,q,q4,r,x,trivial⟩
     ·rcases I with I|I|I
      ·exact FQ.f24 frk22 6 ⟨A,B,C,I,J,K,L,N,a4,b0,bad62,c,d0,d6,d7,j,p,pluspolar62,plusrootb157,q,q4,r,r9,w,trivial⟩
      ·exact FQ.f24 frk22 7 ⟨A,I,L,a3,a4,b0,b2,b3,b7,bad62,c,c9,d0,d6,e1,j,m4,n3,p,plusaug20,plusaug23,r,r9,score62,trivial⟩
      ·exact FQ.f23 frk19 2 ⟨A,B,C,F,I,J,L,M,N,U,a4,b0,bad62,c,d6,d7,plusaug23,pluspolar62,plusrootb157,q,q4,r9,score61,w,trivial⟩
    ·rcases pluscross67 with pluscross67|pluscross67
     ·exact FQ.f23 frk19 3 ⟨B,C,J,L,M,N,U,a4,b4,b7,bad62,c,d6,e2,j,n3,p,plusaug23,pluscross67,pluspolar62,plusrootb157,score62,trivial⟩
     ·exact FQ.f24 frk22 8 ⟨A,B,C,J,L,M,N,U,a4,b1,b4,b7,b9,bad62,c,d6,e1,n3,p,plusaug23,pluscross67,pluspolar62,plusrootb157,score61,trivial⟩
 ·exact tree67NrFlat_part5 M U d0 a4 a0 j d1 N d4 a9 w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug40 plusaug41 plusaug42 pluscross67 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part7 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases pluspolar62 with pluspolar62|pluspolar62
 ·exact tree67NrFlat_part6 M U d0 a4 a0 j d1 N d4 a9 w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 pluscross67 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62
 ·rcases q4 with q4|q4
  ·rcases plusaug18 with plusaug18|plusaug18
   ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
    ·rcases I with I|I|I
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·exact FQ.f26 frk25 5 ⟨B,C,I,J,L,N,a3,a4,b1,b4,b9,bad62,c,c9,d6,d7,m4,p,plusadv12,plusaug18,plusaug41,pluspolar62.1,plusrootb157,q,q4,r,x,trivial⟩
      ·exact FQ.f24 frk22 9 ⟨B,C,I,J,L,M,U,rowX63,a0,a4,b4,b7,bad62,c,c0,d6,j,p,plusadv12,pluspolar62.1,plusrootb157,r,w,trivial⟩
      ·exact FQ.f22 frk16 24 ⟨F,L,M,N,a3,a4,a9,b1,b4,b9,bad62,c,d6,d7,j4,old62,plusadv12,plusaug41,pluspolar62.1,q,q4,w,trivial⟩
      ·rcases r9 with r9|r9
       ·rcases pluscross67 with pluscross67|pluscross67
        ·exact FQ.f19 frk13 2 ⟨F,U,a3,a4,a9,b4,bad62,c,j4,old62,p,plusadv12,plusaug41,pluscross67,pluspolar62.1,r9,trivial⟩
        ·exact FQ.f20 frk14 7 ⟨F,U,a4,b1,b4,b9,bad62,c,d1,j4,old62,p,plusadv12,plusaug41,pluscross67,pluspolar62.1,r9,w,trivial⟩
       ·exact FQ.f21 frk15 5 ⟨I,Q,U,a3,a4,a9,b1,b4,b9,bad62,c,d7,p,plusadv12,plusaug41,pluspolar62.1,q,q4,r9,w,trivial⟩
     ·exact FQ.f24 frk22 10 ⟨B,C,I,J,L,M,U,rowX63,a0,a4,b4,b7,bad62,c,c0,d6,j,p,plusaug23,pluspolar62.1,plusrootb157,r,w,trivial⟩
     ·exact FQ.f22 frk16 25 ⟨F,I,L,N,U,a3,a4,a9,b1,b4,b9,bad62,c,d6,d7,j4,old62,plusaug41,pluspolar62.1,q,q4,w,trivial⟩
    ·exact FQ.f26 frk25 6 ⟨B,C,F,J,L,N,U,a4,b1,b4,b9,bad62,c,c9,d6,d7,m4,p,plusaug23,plusaug41,pluspolar62.1,plusrootb157,q,q4,r,w,x,trivial⟩
    ·exact FQ.f2 frk2 11 ⟨plusaug18,plusaug41,trivial⟩
   ·rcases e1 with e1|e1
    ·exact FQ.f21 frk15 6 ⟨F,L,U,a3,a4,b1,b4,b9,bad62,c,d6,e1,e2,j,j4,old62,p,plusaug20,pluspolar62.1,trivial⟩
    ·rcases I with I|I|I
     ·rcases r9 with r9|r9
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·exact FQ.f25 frk24 19 ⟨B,C,I,J,L,M,N,a4,b1,b4,b9,bad62,c,c9,d0,d6,m4,p,plusadv12,pluspolar62.1,plusrootb157,r,r9,x,trivial⟩
       ·exact FQ.f24 frk22 11 ⟨B,C,I,J,L,M,U,rowX63,a0,a4,b4,b7,bad62,c,c0,d6,j,p,plusadv12,plusaug18,pluspolar62.1,plusrootb157,r,trivial⟩
       ·exact FQ.f22 frk16 26 ⟨F,L,N,a4,a9,b1,b4,b9,bad62,c,d0,d6,d7,e1,old62,p,plusadv12,plusaug18,pluspolar62.1,q,q4,trivial⟩
       ·rcases pluscross67 with pluscross67|pluscross67
        ·exact FQ.f21 frk15 7 ⟨F,I,L,U,a3,a4,a9,b1,b4,b9,bad62,c,d6,e1,n,p,plusadv12,plusaug18,pluscross67,pluspolar62.1,q,trivial⟩
        ·exact FQ.f21 frk15 8 ⟨F,I,L,U,a3,a4,a9,b1,b4,b9,bad62,c,d6,e1,n,p,plusadv12,plusaug18,pluscross67,pluspolar62.1,q,trivial⟩
      ·exact FQ.f22 frk16 27 ⟨I,L,N,U,a3,a4,a9,b1,b4,b9,bad62,c,d6,d7,p,plusaug18,plusaug20,pluspolar62.1,q,q4,r9,trivial⟩
     ·exact FQ.f24 frk22 12 ⟨B,C,I,J,L,M,U,rowX63,a0,a4,b4,b7,bad62,c,c0,d6,j,p,plusaug18,plusaug23,pluspolar62.1,plusrootb157,r,trivial⟩
     ·exact FQ.f22 frk16 28 ⟨F,I,L,N,U,a4,a9,b1,b4,b9,bad62,c,d6,d7,e1,n,old62,plusaug18,pluspolar62.1,q,q4,trivial⟩
  ·rcases pluscross67 with pluscross67|pluscross67
   ·rcases e1 with e1|e1
    ·exact FQ.f22 frk16 29 ⟨F,L,U,a0,a4,a9,b1,b4,b9,bad62,c,d2,d6,e1,e2,j,n,p,pluscross67,pluspolar62.1,q4,score61,trivial⟩
    ·rcases r9 with r9|r9
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·exact FQ.f23 frk19 4 ⟨F,L,N,a4,b1,b9,bad62,c,c9,d0,d6,e1,e2,m4,p,plusadv12,plusaug20,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,r9,trivial⟩
      ·exact FQ.f24 frk22 13 ⟨B,C,J,L,U,a0,a4,b7,bad62,c,c0,d6,e2,j,p,plusadv12,plusaug20,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,r9,trivial⟩
      ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
       ·exact FQ.f20 frk14 8 ⟨F,L,M,N,a3,a4,a9,b4,bad62,c,d6,j4,old62,plusadv12,plusaug41,pluscross67,pluspolar62.1,r9,trivial⟩
       ·exact FQ.f12 frk11 0 ⟨L,M,U,b4,d6,plusaug41,pluscross67,pluspolar62.1,plusrootb157,r9,trivial⟩
       ·exact FQ.f21 frk15 9 ⟨F,L,M,N,a4,a9,b4,bad62,c,d2,d6,n,p,plusadv12,plusaug41,pluscross67,pluspolar62.1,q,q4,r9,score61,trivial⟩
      ·exact FQ.f20 frk14 9 ⟨F,Q,U,a3,a4,a9,b4,bad62,c,d2,n,p,plusadv12,plusaug20,pluscross67,pluspolar62.1,q,q4,r9,score61,trivial⟩
     ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
      ·exact FQ.f25 frk24 20 ⟨B,C,F,J,L,N,a4,b1,b4,b9,bad62,c,c9,d0,d6,m4,p,plusadv12,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,w,trivial⟩
      ·exact FQ.f24 frk22 14 ⟨B,C,J,L,M,U,a0,a4,b4,b7,bad62,c,c0,d6,e2,j,p,plusadv12,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,trivial⟩
      ·rcases I with I|I|I
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·exact FQ.f21 frk15 10 ⟨I,L,M,N,a3,a4,a9,b4,bad62,c,d2,d6,n,plusadv12,plusaug41,pluscross67,pluspolar62.1,q,q4,r9,score61,trivial⟩
        ·exact FQ.f23 frk19 5 ⟨I,L,M,N,a3,a4,a9,b1,b4,b9,bad62,c,c9,d6,m4,p,plusadv12,plusaug41,pluscross67,pluspolar62.1,plusrootb157,r,w,trivial⟩
        ·exact FQ.f22 frk16 30 ⟨F,I,L,M,N,a4,a9,b1,b4,b9,bad62,c,d2,d6,n,p,plusadv12,plusaug41,pluspolar62.1,q,q4,r9,trivial⟩
       ·exact FQ.f24 frk22 15 ⟨B,C,I,J,L,M,N,a4,b4,b7,bad62,c,c0,d6,e2,j,p,plusadv12,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,trivial⟩
       ·exact FQ.f21 frk15 11 ⟨F,I,L,M,N,U,a3,a4,a9,b1,b4,b9,bad62,c,d6,n,plusaug23,pluscross67,pluspolar62.1,q,score61,trivial⟩
      ·rcases I with I|I|I
       ·exact FQ.f20 frk14 10 ⟨I,M,Q,U,a3,a4,a9,b4,bad62,c,d2,n,p,plusadv12,pluscross67,pluspolar62.1,q,q4,r9,w,trivial⟩
       ·exact FQ.f24 frk22 16 ⟨B,C,I,J,L,M,U,a0,a4,b4,b7,bad62,c,c0,d6,e2,j,p,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,trivial⟩
       ·exact FQ.f5 frk5 0 ⟨I,U,d1,plusadv12,trivial⟩
   ·rcases A with A|A
    ·exact FQ.f22 frk16 31 ⟨A,L,M,N,U,a3,a4,a9,b4,bad62,c,c9,d6,m4,p,plusaug23,pluscross67,pluspolar62.1,plusrootb157,r,score62,w,trivial⟩
    ·rcases pluscut3 with pluscut3|pluscut3
     ·rcases I with I|I|I
      ·rcases plusadv12 with plusadv12|plusadv12|plusadv12|plusadv12
       ·exact FQ.f25 frk24 21 ⟨B,C,I,J,L,M,N,a3,a4,b1,b4,b9,bad62,c,c9,d0,d6,m4,p,plusadv12,pluscross67,pluspolar62.1,plusrootb157,r,w,trivial⟩
       ·exact FQ.f7 frk7 2 ⟨L,U,b0,d6,plusadv12,plusaug20,pluscut3,plusrootb157,trivial⟩
       ·rcases plusaug41 with plusaug41|plusaug41|plusaug41
        ·exact FQ.f21 frk15 12 ⟨I,L,M,N,a3,a4,a9,b4,bad62,c,d2,d6,n,plusadv12,plusaug41,pluscross67,pluspolar62.1,q4,w,trivial⟩
        ·exact FQ.f25 frk24 22 ⟨B,C,I,J,L,M,N,a3,a4,b1,b4,b9,bad62,c,c9,d6,m4,p,plusadv12,plusaug41,pluscross67,pluspolar62.1,plusrootb157,r,w,trivial⟩
        ·exact FQ.f21 frk15 13 ⟨F,I,L,M,N,a4,a9,b4,bad62,c,d2,d6,n,p,plusadv12,plusaug41,pluscross67,pluspolar62.1,q,q4,trivial⟩
       ·exact FQ.f20 frk14 11 ⟨I,M,Q,U,a3,a4,a9,b4,bad62,c,d2,n,p,plusadv12,pluscross67,pluspolar62.1,q4,w,trivial⟩
      ·exact FQ.f7 frk7 3 ⟨I,L,U,b0,d6,plusaug20,pluscut3,plusrootb157,trivial⟩
      ·exact FQ.f21 frk15 14 ⟨I,L,M,N,U,a3,a4,a9,b1,b4,b9,bad62,c,d6,n,plusaug23,pluscross67,pluspolar62.1,q,score61,trivial⟩
     ·exact FQ.f23 frk19 6 ⟨A,B,C,F,J,L,M,N,U,a4,b4,bad62,c,d2,d6,j,n,p,pluscross67,pluscut3,pluspolar62.1,q4,score61,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part8 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (n:0≤ yy)
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases d6 with d6|d6
 ·rcases pluspolar62 with pluspolar62|pluspolar62
  ·rcases l9 with l9|l9
   ·rcases plusaug89 with plusaug89|plusaug89
    ·exact FQ.f23 frk19 7 ⟨F,Q,a0,a4,a9,b0,b1,b2,b7,b9,bad62,c,c0,c9,d4,j,m4,p,plusaug89,plusrootb157,r,score61,w,trivial⟩
    ·rcases plusaug31 with plusaug31|plusaug31
     ·exact FQ.f24 frk22 17 ⟨B,C,F,J,L,N,Q,rowX63,a4,b0,b1,b9,bad62,c,c9,d6,e2,l9,m4,plusaug23,plusaug31,pluspolar62,plusrootb157,r,trivial⟩
     ·rcases r9 with r9|r9
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·exact FQ.f23 frk19 8 ⟨F,L,U,rowX63,a4,b1,b9,bad62,c,c9,d6,l9,m4,p,plusaug23,plusaug31,plusaug42,plusaug89,plusrootb157,r,r9,x,trivial⟩
       ·exact FQ.f22 frk16 32 ⟨F,L,rowX63,a4,b1,b9,bad62,c,c9,d6,l9,m4,p,plusaug20,plusaug23,plusaug31,plusaug42,plusaug89,plusrootb157,r,w,trivial⟩
       ·rcases e1 with e1|e1
        ·exact FQ.f2 frk2 12 ⟨e1,plusaug42,plusaug8,trivial⟩
        ·rcases c1 with c1|c1|c1
         ·exact FQ.f22 frk16 33 ⟨L,Q,rowX63,a0,a3,a4,b2,b7,bad62,c,c0,c1,d6,l9,p,plusaug31,plusaug42,pluspolar62,plusrootb157,r,r9,trivial⟩
         ·exact FQ.f21 frk15 15 ⟨L,rowX63,a3,a4,bad62,c,c1,c9,d6,e1,l9,m4,p,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9,trivial⟩
         ·exact FQ.f22 frk16 34 ⟨F,L,rowX63,a3,a4,b1,b9,bad62,c,c1,c9,d4,d6,e1,l9,m4,plusaug23,plusaug42,plusrootb157,r,r9,trivial⟩
      ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
       ·exact FQ.f23 frk19 9 ⟨F,L,U,a3,a4,b0,b1,b9,bad62,c,c9,d6,l9,m4,p,plusaug23,plusaug31,plusaug42,plusaug89,plusrootb157,r,r9,trivial⟩
       ·exact FQ.f21 frk15 16 ⟨L,Q,a3,a4,bad62,c,c9,d6,e2,j,l9,m4,p,plusaug23,plusaug42,plusaug8,plusaug89,plusrootb157,r,r9,trivial⟩
       ·exact FQ.f22 frk16 35 ⟨L,Q,a3,a4,b0,b2,b7,bad62,c,c0,d6,l9,p,plusaug20,plusaug23,plusaug31,plusaug42,pluspolar62,r,r9,score62,trivial⟩
   ·exact FQ.f23 frk19 10 ⟨B,C,F,J,L,N,Q,rowX63,a4,b0,b7,bad62,c,c0,d6,e2,j,l9,pluspolar62,plusrootb157,r,score61,trivial⟩
  ·exact FQ.f24 frk22 18 ⟨B,C,J,L,M,N,Q,rowX63,a4,b1,b4,b7,b9,bad62,c,c0,d6,j,p,plusaug23,pluspolar62.1,plusrootb157,r,x,trivial⟩
 ·exact tree67NrFlat_part7 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 pluscross67 pluscut3 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part9 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases c with c|c|c
 ·exact FQ.f23 frk19 11 ⟨F,M,Q,a0,a4,a9,b0,b1,b2,b7,b9,bad62,c,c0,c9,d4,j,m4,p,plusrootb157,r,score61,w,trivial⟩
 ·exact FQ.f19 frk13 3 ⟨F,N,Q,rowX63,a1,a3,a4,a9,b1,b8,b9,bad62,c,j,n,p,plusaug20,plusrootb157,q,score61,trivial⟩
 ·exact tree67NrFlat_part8 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 n x rowX63 p L d6 a3 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part10 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
 (d0:0≤ 1-e)
 (a4:0≤ H)
 (a0:0≤ a)
 (j:0≤ a-z)
 (d1:0≤ z)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c1:0≤ -b∨0≤ -1+a∨0≤ -1+k+2*i-m)
 (I:0≤ -b∨0≤ -m∨0≤ -1+k+2*i-m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (A:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (J:0≤ a-o+2*R-T-2*g+uu)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu)
 (q:0≤ 1+yy+v-g)
 (K:0≤ 1+yy+v-g+zz)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA∨0≤ k+2*o-2*yy+2*R-2*g-2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (old62:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-3*b+P-R+2*(v+2*yy))
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug18:0≤ -o+2*d∨0≤ o-2*d-1)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug40:0≤ -e∨0≤ -g∨0≤ y-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug8:0≤ 1+o)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut3:0≤ (0)-(R+g₁)∨0≤ (R+g₁)-(1))
 (pluslocal67:0≤ -e∨0≤ i-1∨0≤ -a∨0≤ a-2∨0≤ 1-m∨0≤ -y∨0≤ o-2*d-1∨0≤ o-m)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (plusrootb158:0≤ 4-(R-T)∨0≤ (R-T)-(8))
 (plusrootb159:0≤ 8-(R-T)∨0≤ (R-T)-(12))
 (plusrootb160:0≤ 12-(R-T)∨0≤ (R-T)-(16))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157
 ·exact tree67NrFlat_part4 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B J r n3 C F d2 c9 e1 j8 n9 e9 q2 r9 l9 r7 m4 old62 score61 score62 plusaug18 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·exact tree67NrFlat_part9 M j4 U d0 a4 a0 j d1 N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p L d6 a3 b8 c1 I c b4 A b7 b2 B J r n3 C q K c0 F d7 d2 c9 e1 j8 n9 e9 r9 l9 q4 r7 m4 old62 score61 score62 plusadv12 plusaug18 plusaug20 plusaug23 plusaug31 plusaug40 plusaug41 plusaug42 plusaug8 plusaug89 pluscross67 pluscut3 pluslocal67 plusparA2 pluspolar62 plusrootb157 plusrootb158 plusrootb159 plusrootb160 bad62

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part11 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr)
 (C:0≤ yr-zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases pluscross67 with pluscross67|pluscross67
 ·rcases r9 with r9|r9
  ·rcases plusaug89 with plusaug89|plusaug89
   ·exact FQ.f24 frk22 19 ⟨C,F,Q,rowX63,a0,a3,a9,b1,b2,b4,b7,b8,b9,bad62,c8,c9,d4,e9,j,j4,m4,n3,plusaug89,q4,score62,trivial⟩
   ·rcases l9 with l9|l9
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·rcases e1 with e1|e1
      ·rcases c with c|c|c
       ·exact FQ.f1 frk0 32 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk22 20 ⟨F,Q,a1,a4,b1,b2,b4,b7,b8,b9,bad62,c,c9,e1,e2,l9,m4,n3,plusaug20,plusaug89,pluspolar62,plusrootb157,r,score62,trivial⟩
       ·exact FQ.f11 frk10 2 ⟨a9,b1,b4,b8,b9,c,e1,e2,plusaug20,plusaug89,plusrootb157,trivial⟩
      ·rcases d6 with d6|d6
       ·rcases r7 with r7|r7
        ·rcases plusaug31 with plusaug31|plusaug31
         ·rcases c with c|c|c
          ·exact FQ.f1 frk0 33 ⟨c,plusaug89,trivial⟩
          ·exact FQ.f23 frk19 12 ⟨F,L,N,U,a1,a4,b8,bad62,c,c9,d6,e1,e2,l9,m4,plusaug23,plusaug31,pluscross67,pluspolar62,r,r7,r9,s3,trivial⟩
          ·exact FQ.f22 frk17 0 ⟨F,L,N,U,a4,b0,b4,bad62,c,c9,d6,e1,l9,m4,plusaug23,plusaug31,pluscross67,pluspolar62,plusrootb157,r,r9,s3,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f1 frk0 34 ⟨c,plusaug89,trivial⟩
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·exact FQ.f1 frk0 35 ⟨plusaug23,plusone62,trivial⟩
           ·exact FQ.f23 frk19 13 ⟨N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,s3,trivial⟩
           ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
            ·exact FQ.f1 frk1 0 ⟨plusone62,plusparA2,trivial⟩
            ·exact FQ.f26 frk25 7 ⟨F,N,Q,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug20,plusaug31,plusparA2,r,r9,s3,x,trivial⟩
            ·exact FQ.f24 frk22 21 ⟨F,Q,U,rowX63,a1,a3,a4,b0,b1,b9,bad62,c,c9,d6,e1,m4,p,plusaug23,plusaug31,plusone62,plusparA2,r,s3,trivial⟩
           ·exact FQ.f6 frk6 4 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
           ·exact FQ.f26 frk25 8 ⟨F,N,U,a1,a4,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug23,plusaug31,plusaug89,plusone62,r,r9,s3,x,trivial⟩
           ·exact FQ.f3 frk3 11 ⟨Q,d4,plusaug20,plusone62,trivial⟩
           ·exact FQ.f3 frk3 12 ⟨a1,c,plusaug89,plusone62,trivial⟩
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·exact FQ.f1 frk1 1 ⟨plusaug23,plusone62,trivial⟩
           ·exact FQ.f22 frk17 1 ⟨C,Q,rowX63,a3,a4,b0,b7,bad62,c,c8,d2,e1,e9,l9,n3,p,plusaug31,pluscross67,plusone62,pluspolar62,plusrootb157,q4,trivial⟩
           ·exact FQ.f22 frk17 2 ⟨N,U,rowX63,a3,a4,b0,bad62,c,c9,d6,e1,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusrootb157,r,s3,trivial⟩
           ·exact FQ.f10 frk9 5 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
           ·exact FQ.f22 frk17 3 ⟨F,N,U,a4,b0,bad62,c,c9,d6,e1,m4,p,plusaug23,plusaug31,plusaug89,pluscross67,plusone62,pluspolar62,plusrootb157,r,r9,s3,trivial⟩
           ·exact FQ.f3 frk3 13 ⟨Q,d4,plusaug20,plusone62,trivial⟩
           ·exact FQ.f4 frk4 3 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f1 frk1 2 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f25 frk24 23 ⟨F,N,Q,U,a1,a4,a9,b0,b2,b7,b8,bad62,c,c9,d6,m4,n3,plusaug89,pluscross67,pluspolar62,r,r7,r9,s3,trivial⟩
         ·exact FQ.f24 frk22 22 ⟨C,F,L,M,N,a4,b2,b7,b8,bad62,c,c8,c9,d6,d7,l9,m4,n3,p,pluscross67,pluspolar62,q2,q4,r7,r9,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 3 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f26 frk25 9 ⟨B,C,F,Q,U,a1,a4,b7,b8,bad62,c,c8,c9,d6,e1,e9,l9,m4,n3,plusaug89,pluscross67,pluspolar62,plusrootb157,q4,r9,s3,score62,trivial⟩
        ·exact FQ.f25 frk24 24 ⟨B,C,F,Q,U,a4,b4,b7,bad62,c,c8,c9,d6,e1,e9,l9,m4,n3,plusaug89,pluscross67,pluspolar62,plusrootb157,q4,r9,s3,score62,trivial⟩
     ·rcases e1 with e1|e1
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 4 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk22 23 ⟨F,Q,a1,a4,a9,b1,b2,b4,b7,b8,b9,bad62,c,c9,e1,e2,l9,m4,n3,plusaug20,plusaug89,plusrootb157,r,score62,trivial⟩
       ·exact FQ.f11 frk10 3 ⟨a9,b1,b4,b8,b9,c,e1,e2,plusaug20,plusaug89,plusrootb157,trivial⟩
      ·rcases d6 with d6|d6
       ·rcases r7 with r7|r7
        ·rcases n9 with n9|n9
         ·rcases j8 with j8|j8
          ·rcases plusaug31 with plusaug31|plusaug31
           ·rcases c with c|c|c
            ·exact FQ.f1 frk1 5 ⟨c,plusaug89,trivial⟩
            ·exact FQ.f24 frk22 24 ⟨F,L,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,pluscross67,r,r9,s3,trivial⟩
            ·exact FQ.f23 frk19 14 ⟨F,L,N,U,a4,a9,b1,b4,b9,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,pluscross67,pluspolar62.1,plusrootb157,r,r9,s3,trivial⟩
           ·rcases c with c|c|c
            ·exact FQ.f1 frk1 6 ⟨c,plusaug89,trivial⟩
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·exact FQ.f1 frk1 7 ⟨plusaug23,plusone62,trivial⟩
             ·exact FQ.f23 frk19 15 ⟨N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,s3,trivial⟩
             ·exact FQ.f25 frk24 25 ⟨F,N,U,a1,a3,b0,b2,b7,bad62,c,c9,d6,j8,m4,n3,n9,p,plusaug20,plusaug31,pluscross67,plusone62,pluspolar62.1,r,r9,s3,trivial⟩
             ·exact FQ.f6 frk6 5 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
             ·exact FQ.f26 frk25 10 ⟨C,F,N,U,a1,b0,b2,b7,bad62,c,c8,c9,d6,e9,j8,m4,n3,n9,plusaug31,plusaug89,pluscross67,plusone62,pluspolar62.1,plusrootb157,q4,r9,s3,trivial⟩
             ·exact FQ.f3 frk3 14 ⟨Q,d4,plusaug20,plusone62,trivial⟩
             ·exact FQ.f3 frk3 15 ⟨a1,c,plusaug89,plusone62,trivial⟩
            ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
             ·exact FQ.f1 frk1 8 ⟨plusaug23,plusone62,trivial⟩
             ·exact FQ.f19 frk13 4 ⟨Q,rowX63,a3,a4,b0,b4,bad62,c,d2,e1,e9,j8,l9,p,plusaug31,plusaug89,plusone62,pluspolar62.1,trivial⟩
             ·exact FQ.f25 frk24 26 ⟨C,F,N,U,a3,b0,b2,b7,bad62,c,c9,d6,e9,j8,m4,n3,p,plusaug20,plusaug31,pluscross67,plusone62,pluspolar62.1,plusrootb157,q4,r9,s3,trivial⟩
             ·exact FQ.f10 frk9 6 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
             ·exact FQ.f24 frk22 25 ⟨B,C,F,N,U,rowX63,b0,b7,bad62,c,c8,d6,e1,e9,j8,n3,n9,plusaug31,plusaug89,plusone62,pluspolar62.1,plusrootb157,q4,s3,score62,trivial⟩
             ·exact FQ.f3 frk3 16 ⟨Q,d4,plusaug20,plusone62,trivial⟩
             ·exact FQ.f4 frk4 4 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
          ·exact FQ.f12 frk11 1 ⟨Q,b1,b9,e1,j8,plusaug20,pluscross67,pluspolar62.2,plusrootb157,r7,r9,w,trivial⟩
         ·rcases c with c|c|c
          ·exact FQ.f1 frk1 9 ⟨c,plusaug89,trivial⟩
          ·exact FQ.f24 frk22 26 ⟨F,N,Q,U,rowX63,a1,a3,b0,b1,b9,bad62,c,c9,d4,d6,j4,m4,n9,p,r,s3,score62,x,trivial⟩
          ·exact FQ.f23 frk19 16 ⟨F,L,N,U,rowX63,a3,b0,b1,b4,b9,bad62,c,c9,d6,j4,m4,n9,p,pluscross67,pluspolar62.1,r,s3,score62,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f1 frk1 10 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f26 frk25 11 ⟨F,N,Q,U,a1,a4,a9,b0,b1,b2,b7,b8,b9,bad62,c,c9,d6,m4,n3,plusaug89,r,r7,r9,s3,x,trivial⟩
         ·exact FQ.f24 frk22 27 ⟨C,F,L,M,N,Q,a4,b7,bad62,c,c8,c9,d6,d7,e2,l9,m4,n3,plusaug23,pluspolar62.2,q2,q4,r7,r9,x,trivial⟩
       ·rcases plusaug31 with plusaug31|plusaug31
        ·rcases c with c|c|c
         ·exact FQ.f1 frk1 11 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f24 frk22 28 ⟨F,N,Q,U,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,pluscross67,plusrootb157,r,r9,s3,trivial⟩
         ·exact FQ.f23 frk19 17 ⟨F,N,U,a4,a9,b0,b1,b4,b8,b9,bad62,c,c9,d6,m4,p,plusaug23,plusaug31,pluscross67,plusrootb157,r,r9,s3,trivial⟩
        ·rcases c with c|c|c
         ·exact FQ.f1 frk1 12 ⟨c,plusaug89,trivial⟩
         ·exact FQ.f7 frk7 4 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
         ·exact FQ.f13 frk12 0 ⟨U,b4,c,d6,plusaug20,plusaug31,plusaug89,pluscross67,pluspolar62.1,plusrootb157,r9,s3,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 13 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f24 frk22 29 ⟨B,C,F,M,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,e9,j,l9,m4,pluscross67,plusrootb157,q4,r9,score61,trivial⟩
     ·exact FQ.f23 frk19 18 ⟨B,C,F,M,N,a4,a9,b1,b4,b8,b9,bad62,c,c8,c9,e9,j,l9,m4,pluscross67,plusrootb157,q4,r9,score61,trivial⟩
  ·rcases c with c|c|c
   ·exact FQ.f24 frk22 30 ⟨C,F,M,Q,a3,a9,b0,b1,b2,b4,b7,b8,b9,bad62,c,c8,c9,e9,j,m4,n3,p,q4,r9,score62,trivial⟩
   ·rcases plusaug31 with plusaug31|plusaug31
    ·exact FQ.f22 frk17 4 ⟨F,N,Q,a1,a3,a4,b0,b1,b8,b9,bad62,c,c9,m4,p,plusaug23,plusaug31,plusrootb157,r,r9,trivial⟩
    ·rcases n9 with n9|n9
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·exact FQ.f26 frk25 12 ⟨C,F,N,U,a1,a3,b0,b1,b7,b8,b9,bad62,c,c8,c9,e9,m4,n3,n9,p,plusaug23,plusaug31,plusaug42,q4,r9,score62,trivial⟩
      ·exact FQ.f24 frk22 31 ⟨F,N,Q,a1,a3,b1,b2,b7,b8,b9,bad62,c,c9,e2,m4,n3,n9,plusaug23,plusaug31,plusaug42,q2,r,r9,score62,trivial⟩
      ·exact FQ.f25 frk24 27 ⟨C,N,Q,a1,a3,b0,b1,b2,b3,b7,b8,b9,bad62,c,c8,c9,e9,m4,n3,n9,plusaug23,plusaug31,plusaug42,q4,r9,score62,trivial⟩
     ·exact FQ.f22 frk17 5 ⟨F,N,Q,a1,a3,b0,b1,b8,b9,bad62,c,c9,d4,m4,n9,p,plusaug20,plusaug23,r,r9,score62,trivial⟩
   ·exact FQ.f23 frk19 19 ⟨B,C,F,N,Q,a3,a4,a9,b0,b1,b4,b8,b9,bad62,c,c9,e9,m4,p,plusaug23,plusrootb157,q4,r9,score62,trivial⟩
 ·rcases r9 with r9|r9
  ·rcases plusaug89 with plusaug89|plusaug89
   ·exact FQ.f24 frk22 32 ⟨C,F,Q,rowX63,a0,a3,a9,b1,b2,b4,b7,b8,b9,bad62,c8,c9,d4,e9,j,j4,m4,n3,plusaug89,q4,score62,trivial⟩
   ·rcases l9 with l9|l9
    ·rcases plusaug31 with plusaug31|plusaug31
     ·rcases c with c|c|c
      ·exact FQ.f1 frk1 14 ⟨c,plusaug89,trivial⟩
      ·exact FQ.f22 frk17 6 ⟨F,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,m4,p,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9,x,trivial⟩
      ·exact FQ.f21 frk15 17 ⟨F,N,a4,a9,b0,b1,b4,b8,b9,bad62,c,c9,m4,p,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9,x,trivial⟩
     ·rcases j8 with j8|j8
      ·rcases d6 with d6|d6
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 15 ⟨c,plusaug89,trivial⟩
        ·rcases plusparA2 with plusparA2|plusparA2|plusparA2
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk1 16 ⟨plusaug23,plusone62,trivial⟩
          ·exact FQ.f23 frk19 20 ⟨N,Q,rowX63,a1,a3,a4,a9,b2,b4,b7,b8,bad62,c,c9,j8,m4,n3,p,plusaug89,plusone62,plusparA2,r,trivial⟩
          ·exact FQ.f1 frk1 17 ⟨plusone62,plusparA2,trivial⟩
          ·exact FQ.f6 frk6 6 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
          ·exact FQ.f23 frk19 21 ⟨B,C,F,rowX63,a1,a3,a4,a9,b4,b8,bad62,c,c9,e9,j8,l9,m4,plusaug31,plusaug89,plusone62,plusparA2,plusrootb157,q4,score61,trivial⟩
          ·exact FQ.f3 frk3 17 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f3 frk3 18 ⟨a1,c,plusaug89,plusone62,trivial⟩
         ·exact FQ.f26 frk25 13 ⟨F,N,Q,U,a1,a3,b0,b1,b2,b3,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug20,plusaug31,plusparA2,r,r9,s3,x,trivial⟩
         ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
          ·exact FQ.f1 frk1 18 ⟨plusaug23,plusone62,trivial⟩
          ·exact FQ.f23 frk19 22 ⟨F,Q,U,rowX63,a1,a3,a4,a9,b0,b4,bad62,c,c9,d6,j8,m4,p,plusaug31,plusaug89,plusone62,plusparA2,r,s3,trivial⟩
          ·exact FQ.f24 frk22 33 ⟨F,Q,U,rowX63,a1,a3,a4,b0,b1,b9,bad62,c,c9,d6,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusparA2,r,s3,trivial⟩
          ·exact FQ.f6 frk6 7 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
          ·exact FQ.f26 frk25 14 ⟨F,U,a1,a4,a9,b0,b1,b2,b7,b9,bad62,c,c9,d6,m4,n3,p,plusaug31,plusaug89,plusone62,plusparA2,r,r9,s3,w,x,trivial⟩
          ·exact FQ.f3 frk3 19 ⟨Q,d4,plusaug20,plusone62,trivial⟩
          ·exact FQ.f3 frk3 20 ⟨a1,c,plusaug89,plusone62,trivial⟩
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk1 19 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f22 frk17 7 ⟨B,C,Q,rowX63,a3,a4,a9,b0,b4,bad62,c,c9,e9,j,j8,l9,m4,p,plusone62,plusrootb157,q4,r,trivial⟩
         ·exact FQ.f22 frk17 8 ⟨F,N,U,rowX63,a3,a4,a9,b0,bad62,c,c9,d6,j8,m4,p,plusaug20,plusaug23,plusaug31,plusone62,plusrootb157,r,s3,trivial⟩
         ·exact FQ.f10 frk9 7 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
         ·exact FQ.f22 frk17 9 ⟨F,N,U,rowX63,a4,a9,b0,bad62,c,c9,d6,j8,m4,p,plusaug23,plusaug31,plusaug89,plusone62,plusrootb157,r,s3,w,trivial⟩
         ·exact FQ.f3 frk3 21 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f4 frk4 5 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
       ·rcases c with c|c|c
        ·exact FQ.f1 frk1 20 ⟨c,plusaug89,trivial⟩
        ·exact FQ.f7 frk7 5 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
        ·exact FQ.f8 frk8 0 ⟨U,b0,c,d6,plusaug20,plusaug31,plusaug89,plusrootb157,s3,trivial⟩
      ·rcases c with c|c|c
       ·exact FQ.f1 frk1 21 ⟨c,plusaug89,trivial⟩
       ·exact FQ.f24 frk22 34 ⟨F,N,Q,rowX63,a1,a3,b1,b2,b4,b7,b8,b9,bad62,c,c9,j8,m4,n3,p,plusaug20,plusaug31,pluscross67,r,score62,trivial⟩
       ·exact FQ.f21 frk15 18 ⟨F,N,Q,rowX63,a3,b1,b2,b4,b7,b8,b9,bad62,c,j8,n3,p,plusaug20,plusaug31,plusrootb157,score62,w,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f1 frk1 22 ⟨c,plusaug89,trivial⟩
     ·exact FQ.f24 frk22 35 ⟨B,C,F,M,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c8,c9,e9,j,l9,m4,pluscross67,plusrootb157,q4,score61,trivial⟩
     ·exact FQ.f22 frk17 10 ⟨B,C,F,M,N,Q,a4,a9,b1,b4,b8,b9,bad62,c,c8,e9,j,l9,pluscross67,plusrootb157,q4,score61,w,trivial⟩
  ·rcases c with c|c|c
   ·exact FQ.f24 frk23 0 ⟨C,F,M,Q,a3,a9,b0,b1,b2,b4,b7,b8,b9,bad62,c,c8,c9,e9,j,m4,n3,p,q4,r9,score62,trivial⟩
   ·rcases plusaug31 with plusaug31|plusaug31
    ·exact FQ.f22 frk17 11 ⟨F,N,Q,a1,a3,a4,b0,b1,b8,b9,bad62,c,c9,m4,p,plusaug23,plusaug31,plusrootb157,r,r9,trivial⟩
    ·rcases n9 with n9|n9
     ·rcases plusaug42 with plusaug42|plusaug42|plusaug42
      ·exact FQ.f26 frk25 15 ⟨C,F,N,U,a1,a3,b0,b1,b7,b8,b9,bad62,c,c8,c9,e9,m4,n3,n9,p,plusaug23,plusaug31,plusaug42,q4,r9,score62,trivial⟩
      ·exact FQ.f24 frk23 1 ⟨F,N,Q,a1,a3,b1,b2,b7,b8,b9,bad62,c,c9,e2,m4,n3,n9,plusaug23,plusaug31,plusaug42,q2,r,r9,score62,trivial⟩
      ·exact FQ.f25 frk24 28 ⟨C,N,Q,a1,a3,b0,b1,b2,b3,b7,b8,b9,bad62,c,c8,c9,e9,m4,n3,n9,plusaug23,plusaug31,plusaug42,q4,r9,score62,trivial⟩
     ·exact FQ.f22 frk17 12 ⟨F,N,Q,a1,a3,b0,b1,b8,b9,bad62,c,c9,d4,m4,n9,p,plusaug20,plusaug23,r,r9,score62,trivial⟩
   ·exact FQ.f23 frk19 23 ⟨B,C,F,N,Q,a3,a4,a9,b0,b1,b4,b8,b9,bad62,c,c9,e9,m4,p,plusaug23,plusrootb157,q4,r9,score62,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part12 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases n3 with n3|n3
 ·exact tree67NrFlat_part11 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases e1 with e1|e1
  ·rcases c with c|c|c
   ·exact FQ.f22 frk17 13 ⟨F,Q,rowX63,a0,a9,b1,b4,b7,b8,b9,bad62,c,c9,d4,e1,e2,j,m4,n3,plusrootb157,r,score62,trivial⟩
   ·exact FQ.f23 frk19 24 ⟨F,Q,rowX63,a1,a9,b1,b4,b7,b8,b9,bad62,c,c9,d4,e1,e2,j,m4,n3,plusaug20,plusrootb157,r,score62,trivial⟩
   ·exact FQ.f22 frk17 14 ⟨F,Q,rowX63,a9,b1,b4,b7,b8,b9,bad62,c,c9,d4,e1,e2,j,m4,n3,plusaug20,plusrootb157,r,score62,trivial⟩
  ·rcases r7 with r7|r7
   ·rcases r9 with r9|r9
    ·rcases c with c|c|c
     ·exact FQ.f23 frk19 25 ⟨B,C,F,M,Q,rowX63,b0,b4,b7,b8,bad62,c,c8,c9,d4,e1,e9,j,m4,n3,p,q4,score62,w,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f22 frk17 15 ⟨F,N,Q,a1,a4,a9,b1,b4,b8,b9,bad62,c,c9,m4,p,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9,x,trivial⟩
      ·rcases plusaug89 with plusaug89|plusaug89
       ·exact FQ.f23 frk19 26 ⟨B,C,F,M,Q,rowX63,b0,b4,b7,b8,bad62,c8,c9,d4,e1,e9,j,m4,n3,p,plusaug89,q4,score62,w,trivial⟩
       ·rcases d6 with d6|d6
        ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
         ·exact FQ.f1 frk1 23 ⟨plusaug23,plusone62,trivial⟩
         ·exact FQ.f23 frk19 27 ⟨N,Q,U,rowX63,a1,a3,a4,b0,b8,bad62,c,c9,d6,e1,m4,p,plusaug31,plusaug89,plusone62,r,s3,trivial⟩
         ·exact FQ.f25 frk24 29 ⟨F,N,Q,U,rowX63,a1,a3,b0,b1,b7,b9,bad62,c,c9,d6,e1,m4,n3,p,plusaug31,plusone62,r,s3,score62,trivial⟩
         ·exact FQ.f6 frk6 8 ⟨a1,b8,c,plusaug20,plusaug31,plusaug89,plusone62,trivial⟩
         ·exact FQ.f24 frk23 2 ⟨F,N,U,rowX63,a1,a3,b0,b7,bad62,c,c9,d6,e1,m4,n3,p,plusaug31,plusaug89,plusone62,r,s3,score62,w,trivial⟩
         ·exact FQ.f3 frk3 22 ⟨Q,d4,plusaug20,plusone62,trivial⟩
         ·exact FQ.f3 frk3 23 ⟨a1,c,plusaug89,plusone62,trivial⟩
        ·exact FQ.f7 frk7 6 ⟨U,a1,c,d6,plusaug20,plusaug31,plusaug89,s3,trivial⟩
     ·rcases plusaug31 with plusaug31|plusaug31
      ·exact FQ.f21 frk15 19 ⟨F,N,a4,a9,b0,b1,b4,b8,b9,bad62,c,c9,m4,p,plusaug20,plusaug23,plusaug31,plusrootb157,r,r9,x,trivial⟩
      ·rcases l9 with l9|l9
       ·rcases j8 with j8|j8
        ·rcases plusaug89 with plusaug89|plusaug89
         ·exact FQ.f23 frk19 28 ⟨B,C,F,M,Q,rowX63,a9,b0,b7,b8,bad62,c,c8,c9,e1,e9,j,j8,m4,n3,p,plusaug89,q4,score62,trivial⟩
         ·rcases d6 with d6|d6
          ·rcases plusone62 with plusone62|plusone62|plusone62|plusone62|plusone62|plusone62|plusone62
           ·exact FQ.f1 frk1 24 ⟨plusaug23,plusone62,trivial⟩
           ·exact FQ.f20 frk14 12 ⟨Q,rowX63,a3,a4,a9,b0,b4,b7,bad62,c,d2,e1,e9,j8,l9,n3,p,plusaug31,plusaug89,plusone62,trivial⟩
           ·exact FQ.f24 frk23 3 ⟨F,N,U,rowX63,a3,b0,b1,b7,b9,bad62,c,c9,d6,e1,m4,n3,p,plusaug23,plusaug31,plusone62,plusrootb157,r,s3,trivial⟩
           ·exact FQ.f10 frk9 8 ⟨a9,b4,b8,c,plusaug20,plusaug89,plusone62,plusrootb157,w,trivial⟩
           ·exact FQ.f23 frk19 29 ⟨F,N,U,rowX63,a3,b0,b7,bad62,c,c9,d6,e1,m4,n3,p,plusaug31,plusaug89,plusone62,plusrootb157,r,s3,score62,trivial⟩
           ·exact FQ.f3 frk3 24 ⟨Q,d4,plusaug20,plusone62,trivial⟩
           ·exact FQ.f4 frk4 6 ⟨b0,c,plusaug89,plusone62,plusrootb157,trivial⟩
          ·exact FQ.f23 frk19 30 ⟨B,C,Q,U,rowX63,a9,b4,b7,bad62,c,c8,d6,j8,l9,n,n3,plusaug23,plusaug31,plusaug89,plusrootb157,r9,s3,score62,w,trivial⟩
        ·exact FQ.f22 frk17 16 ⟨F,N,rowX63,a3,a4,b1,b4,b7,b9,bad62,c,c9,e1,j8,m4,n3,p,plusaug23,plusaug31,plusrootb157,r,w,trivial⟩
       ·exact FQ.f21 frk15 20 ⟨B,C,F,M,N,rowX63,a3,a4,b4,b8,bad62,c,c8,d7,e1,j,l9,plusaug31,plusrootb157,q4,r9,score61,trivial⟩
    ·rcases c with c|c|c
     ·exact FQ.f22 frk17 17 ⟨B,C,F,M,Q,a3,a4,b0,b4,b7,b8,bad62,c,c8,e1,e9,j,n3,p,q4,r7,r9,score62,trivial⟩
     ·rcases d6 with d6|d6
      ·exact FQ.f25 frk24 30 ⟨F,N,Q,U,a1,a3,a4,b0,b1,b7,b9,bad62,c,c9,d6,e1,m4,n3,p,r,r7,r9,s3,score62,trivial⟩
      ·exact FQ.f26 frk25 16 ⟨B,C,F,N,Q,U,a1,a3,a4,b1,b4,b8,b9,bad62,c,c8,c9,d6,e9,m4,p,q4,r7,r9,s3,score62,w,trivial⟩
     ·exact FQ.f23 frk19 31 ⟨B,C,F,N,Q,a3,a4,b0,b1,b4,b8,b9,bad62,c,c9,e1,e9,m4,p,plusaug23,plusrootb157,q4,r9,score62,trivial⟩
   ·rcases c with c|c|c
    ·exact FQ.f21 frk15 21 ⟨F,M,Q,rowX63,a0,b0,b7,b8,bad62,c,c9,d4,e1,j,m4,n3,r,r7,score62,w,trivial⟩
    ·rcases d6 with d6|d6
     ·exact FQ.f25 frk24 31 ⟨F,M,N,Q,U,a1,a4,b0,b1,b7,b8,b9,bad62,c,c9,d6,m4,n3,plusaug23,r,r7,s3,w,x,trivial⟩
     ·exact FQ.f23 frk19 32 ⟨F,M,Q,U,rowX63,a1,a4,b0,b8,bad62,c,c9,d6,j,m4,plusaug23,r,r7,s3,w,trivial⟩
    ·exact FQ.f22 frk17 18 ⟨B,C,F,M,N,Q,a4,b4,b8,bad62,c,c8,c9,d7,j,m4,p,plusaug23,plusrootb157,q2,q4,r7,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part13 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases q2 with q2|q2
 ·exact tree67NrFlat_part12 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f22 frk17 19 ⟨B,C,F,M,Q,a0,a4,a9,b3,b8,bad62,c,c9,d4,d7,j,m4,p,plusaug23,q2,q4,r,x,trivial⟩
  ·exact FQ.f22 frk17 20 ⟨F,N,Q,a1,a4,a9,b1,b3,b8,b9,bad62,c,c9,d4,m4,p,plusaug20,plusaug23,q2,r,w,x,trivial⟩
  ·exact FQ.f22 frk17 21 ⟨B,C,F,Q,rowX63,a4,a9,b3,b8,bad62,c,c9,e9,j,m4,p,plusaug20,plusaug23,plusrootb157,q2,q4,r,x,trivial⟩

set_option maxHeartbeats 14000000 in
theorem tree67NrFlat_part14 {k l s a d o z i b yy R H T v g e m π₀ xr yr zz y g₁ zd P rA rB:ℤ}
 (M:0≤ i)
 (j4:0≤ b)
 (U:0≤ -i+e)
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
 (x:0≤ -d+P)
 (rowX63:0≤ d+P)
 (p:0≤ k+3*i+T)
 (s3:0≤ 1+4*R-e+π₀)
 (L:0≤ 1+4*T+π₀)
 (d6:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (a3:0≤ -2*l+4*i+3*m)
 (b8:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (b4:0≤ a+d-o+R-g+2*g₁)
 (b7:0≤ k-2*a-4*R+4*H-2*xr)
 (b2:0≤ l+2*a-o+4*R-2*g+2*yr)
 (B:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (c8:0≤ a-o-yy+R-g+zz)
 (r:0≤ -a+o+yy-R+g-zz)
 (n3:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-zz)
 (q:0≤ 1+yy+v-g)
 (c0:0≤ 1+yy+v-g+xr-yr+zz)
 (F:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d7:0≤ 1-rA)
 (d2:0≤ yy+v-g+rA)
 (c9:0≤ yy+v-g+zz+rB)
 (e1:0≤ -1-d∨0≤ d)
 (j8:0≤ -g∨0≤ -1+g)
 (n9:0≤ -H∨0≤ -1+H)
 (e9:0≤ yy+g-rA)
 (q2:0≤ g-g₁∨0≤ -1-g+g₁)
 (r9:0≤ -d+2*g₁-P∨0≤ -2+d-2*g₁+P)
 (l9:0≤ -k+a-z-2*i∨0≤ -2+k-a+z+2*i)
 (q4:0≤ -4-k-2*o+2*yy-2*R+2*g+2*rA)
 (r7:0≤ -k-2*o-2*T-4*g₁∨0≤ -4+k+2*o+2*T+4*g₁)
 (m4:0≤ -a-o-T-4*g₁-rB)
 (score61:0≤ 4*k-l-5*s+a+d+2*o-z+16*i-4*b+P-R+2*(v+2*yy))
 (score62:0≤ 83*k-15*l-93*s+22*a+27*d+13*o-22*z+299*i-48*b+48*yy+5*P-8*R+T+24*v)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug31:0≤ k+2*i-2∨0≤ -m)
 (plusaug42:0≤ -e∨0≤ g₁-1∨0≤ -o+2*d)
 (plusaug89:0≤ -(s)+(0)∨0≤ (s)-(1))
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (plusparA2:0≤ 1-a∨0≤ a-3∨0≤ -z)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (plusrootb157:0≤ 0-(R-T)∨0≤ (R-T)-(4))
 (bad62:25*k-5*l-28*s+6*a+12*d-6*z+87*i-9*b+8*yy+4*P-2*R+21*H+4*v<0) : False:=by
 rcases plusrootb157 with plusrootb157|plusrootb157
 ·exact tree67NrFlat_part13 M j4 U a4 a0 j N d4 a9 Q w e2 b9 b0 b1 b3 a1 n x rowX63 p s3 L d6 a3 b8 c b4 b7 b2 B c8 r n3 C F d7 d2 c9 e1 j8 n9 e9 q2 r9 l9 q4 r7 m4 score61 score62 plusaug20 plusaug23 plusaug31 plusaug42 plusaug89 pluscross67 plusone62 plusparA2 pluspolar62 plusrootb157 bad62
 ·rcases c with c|c|c
  ·exact FQ.f22 frk17 22 ⟨B,C,F,M,Q,rowX63,a0,a4,b1,b7,b9,bad62,c,c0,c8,d4,d7,j,n,p,plusaug23,plusrootb157,q4,trivial⟩
  ·exact FQ.f21 frk15 22 ⟨B,C,F,N,Q,rowX63,a1,a4,a9,b1,b8,b9,bad62,c,c8,j,n,p,plusaug20,plusrootb157,q,score61,trivial⟩
  ·rcases r9 with r9|r9
   ·rcases d6 with d6|d6
    ·exact FQ.f24 frk23 4 ⟨B,C,L,N,Q,rowX63,a4,b1,b7,b9,bad62,c,c0,c8,d6,e2,e9,j,n,p,plusaug20,plusaug23,plusrootb157,q4,r9,trivial⟩
    ·rcases pluspolar62 with pluspolar62|pluspolar62
     ·exact FQ.f25 frk24 32 ⟨B,C,L,N,U,rowX63,a4,b0,b1,b4,b7,b9,bad62,c,c0,c8,d6,d7,j,n,p,plusaug23,pluspolar62,plusrootb157,q4,w,trivial⟩
     ·exact FQ.f24 frk23 5 ⟨B,C,L,N,U,rowX63,a4,a9,b1,b4,b9,bad62,c,c8,d6,d7,e2,n,p,plusaug23,pluspolar62.1,plusrootb157,q4,score61,x,trivial⟩
   ·exact FQ.f22 frk17 23 ⟨B,C,N,a4,a9,b0,b1,b4,b8,b9,bad62,c,c8,e9,p,plusaug20,plusaug23,plusrootb157,q4,r9,score61,score62,w,trivial⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
