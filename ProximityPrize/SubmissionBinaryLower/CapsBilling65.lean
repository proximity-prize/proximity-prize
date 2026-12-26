import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.v 0) (.v 1)) (.sub (.v 2) (.v 3))
private noncomputable def _fqr1:FQ.R:=.le (.sub (.sub (.add (.v 4) (.mul 2 (.v 2))) (.v 5)) (.v 0)) (.v 6)
private noncomputable def _fqr2:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 3)
private noncomputable def _fqr3:FQ.R:=.le (.add (.sub (.v 5) (.v 2)) (.v 7)) (.v 1)
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr5:FQ.R:=.le (.sub (.add (.v 2) (.v 4)) (.v 5)) (.v 6)
private noncomputable def _fqr6:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 0) (.v 1))
private noncomputable def _fqr7:FQ.R:=.le (.v 7) (.v 5)
private noncomputable def _fqr8:FQ.R:=.le (.v 4) (.sub (.v 5) (.v 6))
private noncomputable def _fqr9:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 3)
private noncomputable def _fqr10:FQ.R:=.eq (.v 4) (.v 2)
private noncomputable def _fqr11:FQ.R:=.le (.mul 2 (.v 7)) (.add (.v 0) (.v 1))
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr13:FQ.R:=.lt (.mul 8 (.v 0)) (.neg (.v 1))
private noncomputable def _fqr14:FQ.R:=.le (.mul 8 (.v 2)) (.v 1)
private noncomputable def _fqr15:FQ.R:=.le (.mulr (.v 2) (-1)) (.v 0)
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 11472 (.v 0)) (.mul 0 (.neg (.v 1)))) (.mul 11038 (.neg (.v 2)))) (.mul 4829 (.v 3))) (.mul 4204 (.v 4))) (.mul 3354 (.neg (.v 5)))) (.mul 5454 (.neg (.v 6)))) (.mul 967 (.mul 2 (.v 7)))) (.mul 1875 (.v 8))) (.mul 4038 (.v 9))))
private noncomputable def _fqr17:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def _fqr18:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 10))))
private noncomputable def _fqr22:FQ.R:=.le (.k 0) (.mul 2 (.v 7))
private noncomputable def _fqr23:FQ.R:=.le (.k 0) (.sub (.v 4) (.v 5))
private noncomputable def _fqr24:FQ.R:=.le (.k 0) (.sub (.add (.v 4) (.v 0)) (.v 6))
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr26:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr27:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 4 (.v 2))) (.mul 3 (.v 0))) (.v 1))
private noncomputable def _fqr28:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def _fqr29:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def _fqr30:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr32:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def _fqr34:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def _fqr35:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def _fqr36:FQ.R:=.le (.k 0) (.sub (.v 11) (.v 2))
private noncomputable def _fqr37:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 10)))
private noncomputable def _fqr38:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 11)) (.mul 2 (.v 7)))
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 2))
private noncomputable def _fqr40:FQ.R:=.lt (.v 0) (.k 11)
private noncomputable def _fqr41:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 2) (.mul 2 (.v 3))) (.v 1)) (.v 0))
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 0)) (.v 4)) (.mul 4 (.v 5))) (.v 2))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 16))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 4)) (.v 5))
private noncomputable def _fqr46:FQ.R:=.lt (.v 0) (.k 6)
private noncomputable def _fqr47:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def _fqr48:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 0))))
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 5) (.v 3)) (.v 6)) (.mul 8 (.v 1))))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 8))) (.v 2)) (.v 3))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 16))
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 10)) (.v 9))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 4 (.v 9))) (.mul 3 (.v 10))) (.v 7))
private noncomputable def _fqr55:FQ.R:=.le (.k 11) (.v 0)
private noncomputable def _fqr56:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def _fqr57:FQ.R:=.lt (.v 2) (.k 14)
private noncomputable def _fqr58:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 5)) (.mul 2 (.v 1))))
private noncomputable def _fqr60:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 0)) (.v 6)) (.mul 8 (.v 3)))
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 0))) (.mul 2 (.v 5))) (.mul 5 (.v 4))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def _fqr62:FQ.R:=.le (.k 0) (.neg (.sub (.v 7) (.k 16)))
private noncomputable def _fqr63:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr64:FQ.R:=.lt (.v 3) (.k 13)
private noncomputable def _fqr65:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr66:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 0)) (.v 5)) (.mul 8 (.v 2)))
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 0))) (.mul 2 (.v 4))) (.mul 5 (.v 7))) (.k 2)) (.mul 5 (.v 5)))
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.neg (.sub (.v 6) (.k 16)))
private noncomputable def _fqr69:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 7)) (.v 8))
private noncomputable def _fqr70:FQ.R:=.le (.k 11) (.v 4)
private noncomputable def _fqr71:FQ.R:=.lt (.v 10) (.k 4)
private noncomputable def _fqr72:FQ.R:=.lt (.v 11) (.k 6)
private noncomputable def _fqr73:FQ.R:=.le (.k 13) (.v 3)
private noncomputable def _fqr74:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 11))))
private noncomputable def _fqr75:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 12)) (.mul 2 (.v 7)))
private noncomputable def _fqr76:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 5))
private noncomputable def _fqr77:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 13))) (.v 12)) (.v 4)))
private noncomputable def _fqr78:FQ.R:=.le (.k 0) (.neg (.sub (.v 13) (.k 16)))
private noncomputable def _fqr79:FQ.R:=.le (.k 14) (.v 3)
private noncomputable def _fqr80:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 2))
private noncomputable def _fqr81:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 13))) (.v 12)) (.v 4))
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 16))
private noncomputable def _fqr83:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def _fqr84:FQ.R:=.lt (.v 1) (.k 13)
private noncomputable def _fqr85:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 1)) (.v 4)) (.mul 8 (.v 0))))
private noncomputable def _fqr86:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.mul 2 (.v 6))) (.v 2)) (.v 1))
private noncomputable def _fqr87:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 16))
private noncomputable def _fqr88:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 8)) (.v 7))
private noncomputable def _fqr89:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.mul 4 (.v 7))) (.mul 3 (.v 8))) (.v 5))
private noncomputable def _fqr90:FQ.R:=.lt (.v 1) (.k 14)
private noncomputable def _fqr91:FQ.R:=.lt (.v 2) (.k 10)
private noncomputable def _fqr92:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr93:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 6))) (.v 3)) (.v 1))
private noncomputable def _fqr94:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 2)) (.v 5)) (.mul 4 (.v 7))) (.mul 3 (.v 0))) (.v 4))
private noncomputable def _fqr95:FQ.R:=.lt (.v 3) (.k 9)
private noncomputable def _fqr96:FQ.R:=.le (.k 13) (.v 4)
private noncomputable def _fqr97:FQ.R:=.lt (.v 10) (.k 7)
private noncomputable def _fqr98:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 10))))
private noncomputable def _fqr99:FQ.R:=.le (.k 9) (.v 3)
private noncomputable def _fqr100:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def _fqr101:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 12))) (.v 11)) (.v 4)))
private noncomputable def _fqr102:FQ.R:=.le (.k 0) (.neg (.sub (.v 12) (.k 16)))
private noncomputable def _fqr103:FQ.R:=.lt (.v 10) (.k 3)
private noncomputable def _fqr104:FQ.R:=.lt (.v 4) (.k 14)
private noncomputable def _fqr105:FQ.R:=.lt (.v 11) (.k 7)
private noncomputable def _fqr106:FQ.R:=.le (.k 10) (.v 3)
private noncomputable def _fqr107:FQ.R:=.lt (.v 0) (.k 14)
private noncomputable def _fqr108:FQ.R:=.le (.k 7) (.v 1)
private noncomputable def _fqr109:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 2)) (.mul 2 (.v 1)))
private noncomputable def _fqr110:FQ.R:=.le (.k 14) (.v 4)
private noncomputable def _fqr111:FQ.R:=.le (.k 6) (.v 0)
private noncomputable def _fqr112:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def _fqr113:FQ.R:=.lt (.v 2) (.k 15)
private noncomputable def _fqr114:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 0)))
private noncomputable def _fqr115:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 4)) (.v 6)) (.mul 8 (.v 3)))
private noncomputable def _fqr116:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 7)) (.mul 2 (.v 1)))
private noncomputable def _fqr117:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 8))) (.v 7)) (.v 4)))
private noncomputable def _fqr118:FQ.R:=.le (.k 0) (.neg (.sub (.v 8) (.k 16)))
private noncomputable def _fqr119:FQ.R:=.le (.k 15) (.v 3)
private noncomputable def _fqr120:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2))) (.v 6))
private noncomputable def _fqr121:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 2)) (.v 4)) (.mul 8 (.v 1))))
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.sub (.v 5) (.mul 2 (.v 0)))
private noncomputable def _fqr123:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr124:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 4) (.mul 2 (.v 7))) (.v 5)) (.v 2))
private noncomputable def _fqr125:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 16))
private noncomputable def _fqr126:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 9)) (.v 8))
private noncomputable def _fqr127:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.mul 4 (.v 8))) (.mul 3 (.v 9))) (.v 6))
private noncomputable def _fqr128:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def _fqr129:FQ.R:=.lt (.v 1) (.k 23)
private noncomputable def _fqr130:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 4)) (.v 1)) (.mul 8 (.v 3)))
private noncomputable def _fqr131:FQ.R:=.le (.k 6) (.v 10)
private noncomputable def _fqr132:FQ.R:=.lt (.v 6) (.k 23)
private noncomputable def _fqr133:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def _fqr134:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 10)))
private noncomputable def _fqr135:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def _fqr136:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def _fqr137:FQ.R:=.le (.k 23) (.v 0)
private noncomputable def _fqr138:FQ.R:=.lt (.v 2) (.k 13)
private noncomputable def _fqr139:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 3)) (.mul 4 (.v 2))) (.mul 2 (.v 4))) (.mul 5 (.v 1))) (.k 2)) (.mul 5 (.v 0)))
private noncomputable def _fqr140:FQ.R:=.le (.k 0) (.neg (.sub (.v 3) (.k 16)))
private noncomputable def _fqr141:FQ.R:=.le (.k 13) (.v 1)
private noncomputable def _fqr142:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def _fqr143:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 3)) (.mul 2 (.v 2)))
private noncomputable def _fqr144:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 0) (.mul 2 (.v 4))) (.v 3)) (.v 1)))
private noncomputable def _fqr145:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.k 16)))
private noncomputable def _fqr146:FQ.R:=.le (.k 23) (.v 1)
private noncomputable def _fqr147:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def _fqr148:FQ.R:=.lt (.v 3) (.k 7)
private noncomputable def _fqr149:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 3))))
private noncomputable def _fqr150:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 6) (.v 4)) (.v 1)) (.mul 8 (.v 0))))
private noncomputable def _fqr151:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 6)) (.v 1)) (.mul 4 (.v 8))) (.mul 3 (.v 2))) (.v 7))
private noncomputable def _fqr152:FQ.R:=.le (.k 3) (.v 10)
private noncomputable def _fqr153:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def _fqr154:FQ.R:=.lt (.v 6) (.k 24)
private noncomputable def _fqr155:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr156:FQ.R:=.lt (.v 1) (.k 7)
private noncomputable def _fqr157:FQ.R:=.le (.k 24) (.v 2)
private noncomputable def _fqr158:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr159:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 2)))
private noncomputable def _fqr160:FQ.R:=.le (.k 0) (.neg (.sub (.v 5) (.k 16)))
private noncomputable def _fqr161:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def _fqr162:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 4) (.v 5)) (.v 1)) (.mul 8 (.v 0))))
private noncomputable def _fqr163:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 6)) (.mul 2 (.v 3)))
private noncomputable def _fqr164:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 1) (.mul 2 (.v 8))) (.v 6)) (.v 5)))
private noncomputable def _fqr165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 1)) (.mul 4 (.v 9))) (.mul 3 (.v 2))) (.v 7))
private noncomputable def _fqr166:FQ.R:=.le (.k 7) (.v 11)
private noncomputable def _fqr167:FQ.R:=.lt (.v 7) (.k 3)
private noncomputable def _fqr168:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 11)))
private noncomputable def _fqr169:FQ.R:=.le (.k 23) (.v 6)
private noncomputable def _fqr170:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def _fqr171:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def _fqr172:FQ.R:=.le (.k 7) (.v 3)
private noncomputable def _fqr173:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def _fqr174:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 4)) (.v 6)) (.mul 8 (.v 1)))
private noncomputable def _fqr175:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 2))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def _fqr176:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def _fqr177:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 0)))
private noncomputable def _fqr178:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.v 3)) (.v 5)) (.mul 8 (.v 2)))
private noncomputable def _fqr179:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 7))) (.k 2)) (.mul 5 (.v 5)))
private noncomputable def _fqr180:FQ.R:=.le (.k 4) (.v 10)
private noncomputable def _fqr181:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def _fqr182:FQ.R:=.lt (.mul 3 (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1)))) (.sub (.sub (.add (.mul 5 (.v 2)) (.mul 2 (.v 3))) (.mul 5 (.v 4))) (.k 2))
private noncomputable def _fqr183:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 1)) (.v 2)) (.v 0))
private noncomputable def _fqr184:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 1)) (.mul 4 (.v 0))) (.mul 2 (.v 3))) (.mul 5 (.v 4))) (.k 2))
private noncomputable def _fqr185:FQ.R:=.lt (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1))) (.add (.sub (.v 2) (.v 3)) (.mul 4 (.v 4)))
private noncomputable def _fqr186:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 0)) (.v 3)) (.mul 4 (.v 4)))
private noncomputable def _fqr187:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 14487 (.v 0)) (.mul (-12435) (.v 1))) (.mul (-5802) (.sub (.v 1) (.mul 2 (.v 2))))) (.mul 4104 (.v 3))) (.mul 25371 (.v 4))) (.mul 14487 (.v 5))) (.mul (-8280) (.v 6))) (.mul 14487 (.v 7))))
private noncomputable def _fqr188:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def _fqr189:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 4)) (.mul 4 (.v 6)))
private noncomputable def _fqr190:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 3)) (.mul 2 (.v 8))))
private noncomputable def _fqr191:FQ.R:=.le (.k 0) (.mul 2 (.v 2))
private noncomputable def _fqr192:FQ.R:=.le (.k 1) (.v 8)
private noncomputable def _fqr193:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 3))) (.mul 5 (.v 4))) (.k 2))
private noncomputable def _fqr194:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 3)) (.mul 2 (.v 8)))
private noncomputable def _fqr195:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr196:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 4829 (.v 0)) (.mul 4204 (.v 1))) (.mul 5454 (.v 2))) (.mul 3354 (.v 3))) (.mul 967 (.sub (.v 4) (.v 5)))) (.mul 1875 (.v 6))) (.mul 4038 (.v 3))) (.sub (.sub (.mul 11038 (.v 7)) (.mul 11472 (.v 8))) (.mul 0 (.v 9)))
private noncomputable def _fqr197:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 10)) (.v 4)) (.v 1))
private noncomputable def _fqr198:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.sub (.mul 14487 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 10)))) (.mul 12435 (.v 4))) (.mul 5802 (.v 5))) (.mul 4104 (.v 3))) (.mul 25371 (.v 8))) (.mul 14487 (.v 9))) (.mul 8280 (.v 7))) (.mul 14487 (.sub (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.mul 3 (.v 8))) (.v 9)) (.mul 4 (.v 7)))))
private noncomputable def _fqr199:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 6))
private noncomputable def _fqr200:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 365 (.v 0)) (.mul (-70) (.neg (.v 1)))) (.mul 410 (.neg (.v 2)))) (.mul 176 (.v 3))) (.mul 163 (.v 4))) (.mul 287 (.neg (.v 5)))) (.mul 189 (.neg (.v 6)))) (.mul 13 (.mul 2 (.v 7)))) (.mul 39 (.v 8))) (.mul 0 (.v 9))))
private noncomputable def _fqr201:FQ.R:=.lt (.v 10) (.k 0)
private noncomputable def _fqr202:FQ.R:=.le (.k 0) (.add (.v 3) (.v 0))
private noncomputable def _fqr203:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.v 0)) (.v 4)) (.mul 8 (.v 3)))
private noncomputable def _fqr204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 4)) (.mul 4 (.v 6))) (.mul 3 (.v 2))) (.v 5))
private noncomputable def _fqr205:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def _fqr206:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.v 0)) (.v 3)) (.mul 8 (.v 2)))
private noncomputable def _fqr207:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 6)) (.v 5))
private noncomputable def _fqr208:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 3)) (.mul 4 (.v 5))) (.mul 3 (.v 6))) (.v 4))
private noncomputable def _fqr209:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def _fqr210:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def _fqr211:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def _fqr212:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def _fqr213:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def _fqr214:FQ.R:=.lt (.v 6) (.k 19)
private noncomputable def _fqr215:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr216:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 2))
private noncomputable def _fqr217:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 11))) (.v 10)) (.v 4))
private noncomputable def _fqr218:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 16))
private noncomputable def _fqr219:FQ.R:=.lt (.v 0) (.k 21)
private noncomputable def _fqr220:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 0) (.mul 2 (.v 5))) (.v 2)) (.v 3))
private noncomputable def _fqr221:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 16))
private noncomputable def _fqr222:FQ.R:=.le (.k 19) (.v 6)
private noncomputable def _fqr223:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def _fqr224:FQ.R:=.le (.k 19) (.v 0)
private noncomputable def _fqr225:FQ.R:=.lt (.v 1) (.k 10)
private noncomputable def _fqr226:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 1)) (.v 0)) (.mul 4 (.v 4))) (.mul 3 (.v 2))) (.v 3))
private noncomputable def _fqr227:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def _fqr228:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 11)))
private noncomputable def _fqr229:FQ.R:=.lt (.v 6) (.k 21)
private noncomputable def _fqr230:FQ.R:=.lt (.v 11) (.k 3)
private noncomputable def _fqr231:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 11))))
private noncomputable def _fqr232:FQ.R:=.le (.k 3) (.v 11)
private noncomputable def _fqr233:FQ.R:=.le (.k 7) (.v 10)
private noncomputable def _fqr234:FQ.R:=.le (.k 21) (.v 6)
private noncomputable def _fqr235:FQ.R:=.lt (.v 6) (.k 22)
private noncomputable def _fqr236:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 12))) (.v 11)) (.v 4))
private noncomputable def _fqr237:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 16))
private noncomputable def _fqr238:FQ.R:=.le (.k 22) (.v 0)
private noncomputable def _fqr239:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 2))) (.k 2)) (.mul 5 (.v 0)))
private noncomputable def _fqr240:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 0))))
private noncomputable def _fqr241:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 5))) (.k 2)) (.mul 5 (.v 1)))
private noncomputable def _fqr242:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 6))
private noncomputable def _fqr243:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def _fqr244:FQ.R:=.le (.k 6) (.v 1)
private noncomputable def _fqr245:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr246:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 5)) (.mul 2 (.v 2)))
private noncomputable def _fqr247:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 0) (.mul 2 (.v 6))) (.v 5)) (.v 3)))
private noncomputable def _fqr248:FQ.R:=.le (.k 6) (.v 11)
private noncomputable def _fqr249:FQ.R:=.lt (.v 12) (.k 3)
private noncomputable def _fqr250:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def _fqr251:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 0) (.mul 2 (.v 4))) (.v 3)) (.v 2))
private noncomputable def _fqr252:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 2))) (.mul 2 (.v 5))) (.mul 5 (.v 1))) (.k 2)) (.mul 5 (.v 0)))
private noncomputable def _fqr253:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 1)) (.v 4)) (.mul 8 (.v 3)))
private noncomputable def _fqr254:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 1))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 4)))
private noncomputable def _fqr255:FQ.R:=.le (.k 24) (.v 1)
private noncomputable def _fqr256:FQ.R:=.lt (.v 2) (.k 7)
private noncomputable def _fqr257:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 2))))
private noncomputable def _fqr258:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 1)))
private noncomputable def _fqr259:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def _fqr260:FQ.R:=.lt (.v 0) (.k 13)
private noncomputable def _fqr261:FQ.R:=.le (.k 6) (.v 2)
private noncomputable def _fqr262:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def _fqr263:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 3)) (.v 5)) (.mul 8 (.v 1)))
private noncomputable def _fqr264:FQ.R:=.lt (.v 6) (.k 25)
private noncomputable def _fqr265:FQ.R:=.le (.k 25) (.v 6)
private noncomputable def _fqr266:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 10)) (.mul 2 (.v 7)))
private noncomputable def _fqr267:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 11))) (.v 10)) (.v 4)))
private noncomputable def _fqr268:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def _fqr269:FQ.R:=.le (.k 0) (.neg (.sub (.v 11) (.k 16)))
private noncomputable def _fqr270:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def _fqr271:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 528 (.v 0)) (.mul (-528) (.v 1))) (.mul (-78) (.sub (.v 1) (.mul 2 (.v 2))))) (.mul (-1722) (.v 3))) (.mul 606 (.v 4))) (.mul 948 (.v 5))) (.mul (-348) (.v 6))) (.mul 528 (.v 7))))
private noncomputable def _fqr272:FQ.R:=.lt (.v 8) (.neg (.k 1))
private noncomputable def _fqr273:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 7)) (.mul 9 (.v 1))) (.mul 5 (.v 0))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 8))))
private noncomputable def _fqr274:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 4)) (.v 6))
private noncomputable def _fqr275:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def _fqr276:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 2)) (.mul 9 (.v 3))) (.mul 5 (.v 0))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 1))))
private noncomputable def _fqr277:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 4) (.v 5)) (.v 6)) (.mul 4 (.v 7)))
private noncomputable def _fqr278:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 8)) (.mul 2 (.v 1))))
private noncomputable def _fqr279:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 2)) (.mul 9 (.v 5))) (.mul 5 (.v 4))) (.mul 9 (.v 6))) (.mul 3 (.v 3))) (.mul 12 (.v 7))) (.mul 16 (.v 0)))
private noncomputable def _fqr280:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def _fqr281:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 4))
private noncomputable def _fqr282:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.v 6)) (.v 3)) (.mul 4 (.v 7)))
private noncomputable def _fqr283:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 5) (.v 8)) (.mul 2 (.v 1))))
private noncomputable def _fqr284:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 2)) (.mul 9 (.v 6))) (.mul 5 (.v 5))) (.mul 9 (.v 3))) (.mul 3 (.v 4))) (.mul 12 (.v 7))) (.mul 16 (.v 0)))
private noncomputable def _fqr285:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 3)) (.v 7))
private noncomputable def _fqr286:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def _fqr287:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def _fqr288:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 0))))
private noncomputable def _fqr289:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 2)) (.mul 9 (.v 6))) (.mul 5 (.v 4))) (.mul 9 (.v 7))) (.mul 3 (.v 1))) (.mul 12 (.v 8))) (.mul 16 (.v 3))))
private noncomputable def _fqr290:FQ.R:=.lt (.v 8) (.k 0)
private noncomputable def _fqr291:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def _fqr292:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def _fqr293:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 7)) (.mul 9 (.v 1))) (.mul 5 (.v 0))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 9)))
private noncomputable def _fqr294:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr295:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 1)) (.mul 9 (.v 5))) (.mul 5 (.v 3))) (.mul 9 (.v 6))) (.mul 3 (.v 7))) (.mul 12 (.v 8))) (.mul 16 (.v 2))))
private noncomputable def _fqr296:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 6)) (.v 8))
private noncomputable def _fqr297:FQ.R:=.lt (.v 4) (.k 2)
private noncomputable def _fqr298:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 6))
private noncomputable def _fqr299:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 7))
private noncomputable def _fqr300:FQ.R:=.le (.k 0) (.sub (.sub (.v 8) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr301:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 4)) (.mul 9 (.v 3))) (.mul 5 (.v 8))) (.mul 9 (.v 5))) (.mul 3 (.v 6))) (.mul 12 (.v 7))) (.mul 16 (.v 0)))
private noncomputable def _fqr302:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 1)) (.mul 9 (.v 4))) (.mul 5 (.v 0))) (.mul 9 (.v 2))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 3))))
private noncomputable def _fqr303:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 7)) (.mul 9 (.v 1))) (.mul 5 (.v 0))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 8)))
private noncomputable def _fqr304:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 6))
private noncomputable def _fqr305:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 3)) (.mul 2 (.v 9)))
private noncomputable def _fqr306:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 0)) (.mul 5 (.v 2))) (.mul 2 (.v 1))) (.mul 5 (.v 3))) (.k 2))
private noncomputable def _fqr307:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def _fqr308:FQ.R:=.lt (.v 6) (.k 2)
private noncomputable def _fqr309:FQ.R:=.le (.k 0) (.sub (.sub (.v 7) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr310:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 6)) (.mul 9 (.v 5))) (.mul 5 (.v 7))) (.mul 9 (.v 4))) (.mul 3 (.v 0))) (.mul 12 (.v 8))) (.mul 16 (.v 1)))
private noncomputable def _fqr311:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 4)) (.v 8))
private noncomputable def _fqr312:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr313:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def _fqr314:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 3)) (.mul 9 (.v 2))) (.mul 5 (.v 0))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 1))))
private noncomputable def _fqr315:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def _fqr316:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 3)) (.v 4))
private noncomputable def _fqr317:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 2)) (.mul 2 (.v 1))))
private noncomputable def _fqr318:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def _fqr319:FQ.R:=.lt (.v 1) (.k 4)
private noncomputable def _fqr320:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def _fqr321:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 3)) (.mul 9 (.v 4))) (.mul 5 (.v 1))) (.mul 9 (.v 0))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 2))))
private noncomputable def _fqr322:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def _fqr323:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 2))
private noncomputable def _fqr324:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.v 3)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr325:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def _fqr326:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 0))) (.mul 5 (.v 1))) (.k 2))
private noncomputable def _fqr327:FQ.R:=.le (.k 4) (.v 0)
private noncomputable def _fqr328:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def _fqr329:FQ.R:=.lt (.v 9) (.k 0)
private noncomputable def _fqr330:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 7)) (.mul 9 (.v 1))) (.mul 5 (.v 0))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 9))))
private noncomputable def _fqr331:FQ.R:=.le (.k 0) (.neg (.v 6))
private noncomputable def _fqr332:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 4)) (.mul 9 (.v 3))) (.mul 5 (.v 0))) (.mul 9 (.v 2))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 1))))
private noncomputable def _fqr333:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def _fqr334:FQ.R:=.lt (.v 2) (.k 8)
private noncomputable def _fqr335:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 4)) (.mul 9 (.v 5))) (.mul 5 (.v 2))) (.mul 9 (.v 3))) (.mul 3 (.v 6))) (.mul 12 (.v 7))) (.mul 16 (.v 1))))
private noncomputable def _fqr336:FQ.R:=.le (.k 8) (.v 0)
private noncomputable def _fqr337:FQ.R:=.le (.neg (.k 1)) (.v 8)
private noncomputable def _fqr338:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 3)) (.mul 9 (.v 0))) (.mul 5 (.v 2))) (.mul 9 (.v 4))) (.mul 3 (.v 5))) (.mul 12 (.v 6))) (.mul 16 (.v 1))))
private noncomputable def _fqr339:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 2)) (.mul 5 (.v 1))) (.mul 2 (.v 0))) (.mul 5 (.v 3))) (.k 2))
private noncomputable def _fqr340:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr341:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 3)) (.mul 9 (.v 4))) (.mul 5 (.v 1))) (.mul 9 (.v 5))) (.mul 3 (.v 6))) (.mul 12 (.v 7))) (.mul 16 (.v 2))))
private noncomputable def _fqr342:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 2 (.v 0)))
private noncomputable def _fqr343:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 5)) (.v 7))
private noncomputable def _fqr344:FQ.R:=.lt (.v 1) (.k 5)
private noncomputable def _fqr345:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def _fqr346:FQ.R:=.le (.k 5) (.v 1)
private noncomputable def _fqr347:FQ.R:=.lt (.add (.add (.add (.sub (.sub (.add (.mul 176 (.v 0)) (.mul 163 (.v 1))) (.mul 189 (.v 2))) (.mul 287 (.v 3))) (.mul 13 (.sub (.v 4) (.v 5)))) (.mul 39 (.v 6))) (.mul 0 (.v 3))) (.sub (.sub (.mul 410 (.v 7)) (.mul 365 (.v 8))) (.mul 70 (.v 9)))
private noncomputable def _fqr348:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.sub (.sub (.sub (.mul 528 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 10)))) (.mul 528 (.v 4))) (.mul 78 (.v 5))) (.mul 1722 (.v 3))) (.mul 606 (.v 8))) (.mul 948 (.v 9))) (.mul 348 (.v 7))) (.mul 528 (.sub (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.mul 3 (.v 8))) (.v 9)) (.mul 4 (.v 7)))))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr176,_fqr270],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr32,_fqr135,_fqr136],[2,1,1]⟩,⟨[_fqr155,_fqr135,_fqr136],[2,1,1]⟩,⟨[_fqr176,_fqr135,_fqr136],[2,1,1]⟩,⟨[_fqr32,_fqr136,_fqr135],[2,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr13,_fqr14,_fqr15],[1,1,8]⟩,⟨[_fqr107,_fqr108,_fqr109,_fqr31],[1,2,1,1]⟩,⟨[_fqr275,_fqr287,_fqr109,_fqr31],[1,2,1,1]⟩,⟨[_fqr155,_fqr112,_fqr317,_fqr318],[1,2,1,1]⟩,⟨[_fqr327,_fqr313,_fqr317,_fqr318],[1,2,1,1]⟩,⟨[_fqr111,_fqr47,_fqr317,_fqr318],[1,2,1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr275,_fqr287,_fqr209,_fqr29,_fqr306],[3,2,5,5,1]⟩,⟨[_fqr30,_fqr319,_fqr209,_fqr323,_fqr324],[1,1,5,1,1]⟩,⟨[_fqr32,_fqr112,_fqr325,_fqr211,_fqr326],[2,5,3,5,1]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr137,_fqr112,_fqr138,_fqr139,_fqr140,_fqr4],[5,5,4,1,4,2]⟩,⟨[_fqr137,_fqr141,_fqr142,_fqr143,_fqr144,_fqr145],[1,1,2,1,1,2]⟩,⟨[_fqr224,_fqr225,_fqr147,_fqr92,_fqr4,_fqr226],[1,2,3,1,4,1]⟩,⟨[_fqr275,_fqr287,_fqr315,_fqr306,_fqr4,_fqr316],[3,2,5,1,5,5]⟩,⟨[_fqr32,_fqr171,_fqr325,_fqr339,_fqr4,_fqr316],[2,5,3,1,5,5]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr40,_fqr25,_fqr41,_fqr42,_fqr43,_fqr44,_fqr45],[3,1,1,1,2,5,1]⟩,⟨[_fqr111,_fqr129,_fqr57,_fqr58,_fqr114,_fqr130,_fqr44],[2,1,1,8,1,1,1]⟩,⟨[_fqr30,_fqr156,_fqr157,_fqr158,_fqr159,_fqr160,_fqr53],[5,8,5,4,1,4,2]⟩,⟨[_fqr182,_fqr183,_fqr184],[1,(-5),1]⟩,⟨[_fqr185,_fqr183,_fqr186],[1,(-1),1]⟩,⟨[_fqr219,_fqr56,_fqr31,_fqr158,_fqr220,_fqr221,_fqr53],[1,2,1,1,1,2,1]⟩,⟨[_fqr238,_fqr56,_fqr147,_fqr158,_fqr239,_fqr160,_fqr53],[5,8,5,4,1,4,2]⟩,⟨[_fqr137,_fqr112,_fqr138,_fqr58,_fqr251,_fqr252,_fqr44],[3,5,6,2,2,1,2]⟩,⟨[_fqr30,_fqr255,_fqr256,_fqr257,_fqr258,_fqr160,_fqr53],[5,5,8,4,1,4,2]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr32,_fqr112,_fqr147,_fqr92,_fqr203,_fqr44,_fqr123,_fqr204],[1,3,3,8,1,1,4,1]⟩,⟨[_fqr32,_fqr205,_fqr31,_fqr206,_fqr4,_fqr44,_fqr207,_fqr208],[1,3,8,1,1,7,3,1]⟩,⟨[_fqr46,_fqr146,_fqr240,_fqr241,_fqr145,_fqr123,_fqr242,_fqr243],[8,5,4,1,4,5,5,2]⟩,⟨[_fqr238,_fqr244,_fqr147,_fqr245,_fqr246,_fqr247,_fqr68,_fqr4],[1,2,2,1,1,1,2,1]⟩,⟨[_fqr30,_fqr141,_fqr57,_fqr58,_fqr253,_fqr254,_fqr160,_fqr123],[5,1,5,40,5,1,4,2]⟩,⟨[_fqr275,_fqr205,_fqr276,_fqr44,_fqr123,_fqr274,_fqr31,_fqr92],[5,16,1,3,21,9,3,9]⟩,⟨[_fqr275,_fqr294,_fqr147,_fqr29,_fqr302,_fqr44,_fqr123,_fqr4],[5,3,9,16,1,3,12,9]⟩,⟨[_fqr275,_fqr112,_fqr209,_fqr211,_fqr314,_fqr44,_fqr123,_fqr274],[5,16,9,3,1,3,21,9]⟩,⟨[_fqr30,_fqr319,_fqr320,_fqr321,_fqr44,_fqr123,_fqr92,_fqr4],[9,5,16,1,3,12,3,9]⟩,⟨[_fqr46,_fqr112,_fqr147,_fqr58,_fqr332,_fqr44,_fqr123,_fqr4],[5,16,9,9,1,3,12,3]⟩,⟨[_fqr32,_fqr205,_fqr325,_fqr338,_fqr44,_fqr123,_fqr274,_fqr92],[9,16,5,1,3,21,9,3]⟩,⟨[_fqr345,_fqr112,_fqr334,_fqr338,_fqr44,_fqr123,_fqr274,_fqr92],[9,16,5,1,3,21,9,3]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4],[1,1,1,1,1]⟩,⟨[_fqr0,_fqr5,_fqr2,_fqr6,_fqr4,_fqr7],[1,1,1,1,1,1]⟩,⟨[_fqr0,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12],[1,1,1,(-1),1,2]⟩,⟨[_fqr55,_fqr56,_fqr57,_fqr58,_fqr18,_fqr59,_fqr60,_fqr61,_fqr62],[3,4,5,40,5,2,5,1,4]⟩,⟨[_fqr30,_fqr90,_fqr91,_fqr92,_fqr4,_fqr93,_fqr87,_fqr12,_fqr94],[3,1,2,1,1,1,2,4,1]⟩,⟨[_fqr107,_fqr171,_fqr147,_fqr172,_fqr173,_fqr174,_fqr175,_fqr62,_fqr44],[5,40,5,2,1,5,1,4,3]⟩,⟨[_fqr271,_fqr155,_fqr29,_fqr4,_fqr193,_fqr189,_fqr195,_fqr44,_fqr12],[5,882,7728,390,441,435,390,4740,2640]⟩,⟨[_fqr155,_fqr112,_fqr334,_fqr29,_fqr335,_fqr122,_fqr123,_fqr12,_fqr4],[18,16,5,9,1,9,3,12,3]⟩,⟨[_fqr155,_fqr56,_fqr147,_fqr341,_fqr342,_fqr123,_fqr12,_fqr343,_fqr92],[18,5,16,1,9,3,21,9,3]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr55,_fqr56,_fqr63,_fqr64,_fqr65,_fqr66,_fqr67,_fqr68,_fqr20,_fqr69],[3,4,40,5,2,5,1,4,5,5]⟩,⟨[_fqr83,_fqr84,_fqr31,_fqr85,_fqr44,_fqr86,_fqr87,_fqr12,_fqr88,_fqr89],[16,5,3,2,1,3,6,7,3,1]⟩,⟨[_fqr111,_fqr112,_fqr113,_fqr58,_fqr114,_fqr115,_fqr116,_fqr117,_fqr118,_fqr44],[4,2,1,8,2,1,1,1,2,2]⟩,⟨[_fqr83,_fqr146,_fqr147,_fqr148,_fqr149,_fqr150,_fqr12,_fqr20,_fqr33,_fqr151],[16,3,3,4,2,2,1,4,2,1]⟩,⟨[_fqr111,_fqr84,_fqr63,_fqr177,_fqr178,_fqr179,_fqr68,_fqr20,_fqr69,_fqr4],[2,5,40,1,5,1,4,5,5,3]⟩,⟨[_fqr187,_fqr188,_fqr4,_fqr189,_fqr190,_fqr191,_fqr44,_fqr123,_fqr92,_fqr12],[1,7500,7134,18237,3750,5802,14487,64668,354,14487]⟩,⟨[_fqr187,_fqr192,_fqr4,_fqr193,_fqr189,_fqr194,_fqr195,_fqr44,_fqr92,_fqr12],[1,12396,12936,2073,2070,6198,5802,14487,14448,14487]⟩,⟨[_fqr260,_fqr171,_fqr261,_fqr262,_fqr263,_fqr179,_fqr68,_fqr20,_fqr69,_fqr4],[5,40,2,1,5,1,4,5,5,3]⟩,⟨[_fqr271,_fqr272,_fqr273,_fqr191,_fqr44,_fqr123,_fqr274,_fqr243,_fqr12,_fqr25],[5,8448,528,390,6324,6318,1722,8610,4224,1722]⟩,⟨[_fqr271,_fqr188,_fqr29,_fqr189,_fqr190,_fqr191,_fqr44,_fqr123,_fqr12],[1,156,1800,606,78,78,948,2076,528]⟩,⟨[_fqr19,_fqr205,_fqr142,_fqr29,_fqr277,_fqr278,_fqr279,_fqr12,_fqr280],[16,8,3,3,9,4,1,24,4]⟩,⟨[_fqr19,_fqr205,_fqr147,_fqr281,_fqr282,_fqr283,_fqr284,_fqr12,_fqr285,_fqr280],[16,8,3,3,9,4,1,27,3,4]⟩,⟨[_fqr286,_fqr287,_fqr209,_fqr29,_fqr288,_fqr289,_fqr20,_fqr69,_fqr33,_fqr123],[10,3,3,16,5,1,21,9,5,9]⟩,⟨[_fqr286,_fqr294,_fqr147,_fqr48,_fqr295,_fqr12,_fqr20,_fqr296,_fqr53,_fqr44],[10,3,16,5,1,3,21,9,5,9]⟩,⟨[_fqr19,_fqr287,_fqr31,_fqr29,_fqr297,_fqr44,_fqr298,_fqr299,_fqr300,_fqr301],[16,5,10,21,3,6,3,12,5,1]⟩,⟨[_fqr271,_fqr112,_fqr192,_fqr4,_fqr193,_fqr189,_fqr303,_fqr191,_fqr44,_fqr243],[3,760,8448,760,793,1845,528,234,1260,3580]⟩,⟨[_fqr30,_fqr25,_fqr209,_fqr92,_fqr28,_fqr307,_fqr308,_fqr309,_fqr310,_fqr311],[3,16,5,10,21,9,3,5,1,12]⟩,⟨[_fqr271,_fqr192,_fqr28,_fqr313,_fqr193,_fqr189,_fqr303,_fqr195,_fqr44,_fqr243],[3,8448,760,526,793,1845,528,234,1260,3580]⟩,⟨[_fqr271,_fqr46,_fqr192,_fqr4,_fqr193,_fqr189,_fqr303,_fqr195,_fqr44,_fqr243],[5,526,14080,390,1497,3075,880,390,2100,5616]⟩,⟨[_fqr271,_fqr315,_fqr188,_fqr336,_fqr273,_fqr44,_fqr123,_fqr243,_fqr12],[3,468,3232,574,202,3450,1380,5166,2190]⟩,⟨[_fqr271,_fqr28,_fqr290,_fqr327,_fqr273,_fqr195,_fqr44,_fqr123,_fqr243,_fqr12],[3,234,2816,704,176,234,3372,1068,5166,2112]⟩,⟨[_fqr271,_fqr188,_fqr336,_fqr28,_fqr273,_fqr195,_fqr44,_fqr123,_fqr243,_fqr12],[3,2816,704,234,176,234,3372,1068,5166,2112]⟩,⟨[_fqr271,_fqr346,_fqr192,_fqr28,_fqr193,_fqr303,_fqr195,_fqr44,_fqr274,_fqr243],[3,704,8448,6910,1408,528,234,1260,7380,2350]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr16,_fqr28,_fqr29,_fqr30,_fqr20,_fqr22,_fqr23,_fqr25,_fqr26,_fqr31,_fqr27],[1,850,6079,4890,1875,967,3354,5454,4038,10778,5454]⟩,⟨[_fqr32,_fqr47,_fqr57,_fqr121,_fqr122,_fqr123,_fqr124,_fqr125,_fqr20,_fqr126,_fqr127],[6,16,5,2,3,1,3,6,7,3,1]⟩,⟨[_fqr83,_fqr146,_fqr147,_fqr161,_fqr162,_fqr163,_fqr12,_fqr164,_fqr118,_fqr26,_fqr165],[16,5,3,4,2,2,1,2,4,4,1]⟩,⟨[_fqr200,_fqr209,_fqr210,_fqr20,_fqr22,_fqr23,_fqr25,_fqr39,_fqr33,_fqr27],[1,548,202,39,13,163,259,202,124,189]⟩,⟨[_fqr200,_fqr96,_fqr153,_fqr79,_fqr154,_fqr19,_fqr20,_fqr133,_fqr25,_fqr33],[1,163,26,176,189,365,39,410,70,287]⟩,⟨[_fqr271,_fqr290,_fqr291,_fqr292,_fqr23,_fqr193,_fqr189,_fqr190,_fqr293,_fqr195,_fqr274],[14,38868,39840,251904,33960,21771,40233,19434,15744,1092,32868]⟩,⟨[_fqr271,_fqr290,_fqr292,_fqr193,_fqr189,_fqr190,_fqr293,_fqr191,_fqr44,_fqr243],[1,304,2816,315,615,152,176,78,420,1244]⟩,⟨[_fqr271,_fqr20,_fqr26,_fqr112,_fqr28,_fqr304,_fqr305,_fqr303,_fqr191,_fqr44,_fqr243],[1,2816,2816,4650,2190,2460,1408,176,78,420,314]⟩,⟨[_fqr271,_fqr312,_fqr20,_fqr26,_fqr28,_fqr313,_fqr305,_fqr303,_fqr195,_fqr274,_fqr243],[1,420,2816,2816,4650,2112,1408,176,78,2460,314]⟩,⟨[_fqr271,_fqr192,_fqr26,_fqr313,_fqr322,_fqr4,_fqr194,_fqr293,_fqr195,_fqr44,_fqr243],[1,2816,2816,2112,2460,2190,1408,176,78,420,314]⟩,⟨[_fqr271,_fqr328,_fqr329,_fqr4,_fqr194,_fqr330,_fqr195,_fqr44,_fqr123,_fqr243,_fqr12],[3,1408,2816,234,704,176,234,3372,1068,4462,2112]⟩,⟨[_fqr271,_fqr328,_fqr26,_fqr147,_fqr4,_fqr189,_fqr194,_fqr293,_fqr195,_fqr44,_fqr243],[1,1586,2816,2994,1575,615,793,176,1575,420,929]⟩,⟨[_fqr271,_fqr328,_fqr26,_fqr209,_fqr47,_fqr4,_fqr194,_fqr293,_fqr44,_fqr243,_fqr331],[1,2816,2816,156,2190,2190,1408,176,420,314,2460]⟩,⟨[_fqr271,_fqr333,_fqr142,_fqr26,_fqr4,_fqr194,_fqr293,_fqr195,_fqr44,_fqr243,_fqr331],[1,2816,4224,2816,2190,1408,176,2190,420,314,2460]⟩,⟨[_fqr271,_fqr333,_fqr315,_fqr292,_fqr193,_fqr194,_fqr293,_fqr44,_fqr243,_fqr331],[1,188,156,2816,438,94,176,420,752,2460]⟩,⟨[_fqr271,_fqr337,_fqr292,_fqr28,_fqr112,_fqr304,_fqr305,_fqr303,_fqr191,_fqr44,_fqr243],[1,2816,2816,2190,4650,2460,1408,176,78,420,314]⟩,⟨[_fqr271,_fqr192,_fqr28,_fqr26,_fqr47,_fqr194,_fqr293,_fqr195,_fqr44,_fqr274,_fqr243],[1,2816,4650,2816,2112,1408,176,78,420,2460,314]⟩,⟨[_fqr271,_fqr142,_fqr28,_fqr20,_fqr340,_fqr305,_fqr303,_fqr195,_fqr44,_fqr274,_fqr243],[1,4224,4650,2816,2816,1408,176,2190,420,2460,314]⟩,⟨[_fqr271,_fqr315,_fqr192,_fqr28,_fqr340,_fqr193,_fqr305,_fqr303,_fqr44,_fqr274,_fqr243],[1,156,2816,2460,188,438,94,176,420,2460,752]⟩,⟨[_fqr271,_fqr315,_fqr333,_fqr344,_fqr28,_fqr26,_fqr194,_fqr293,_fqr44,_fqr274,_fqr243],[1,156,2816,2190,4650,2816,1408,176,420,2460,314]⟩]
private theorem _fqk9:FQ.allOk 10 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr26,_fqr27],[2,11040,3689,2378,3750,1380,1934,6708,4009,5519,8076,5519]⟩,⟨[_fqr16,_fqr17,_fqr32,_fqr20,_fqr21,_fqr22,_fqr23,_fqr25,_fqr26,_fqr31,_fqr33,_fqr27],[3,48632,3567,5625,6079,2901,6533,10283,12114,8018,3529,10283]⟩,⟨[_fqr16,_fqr17,_fqr34,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr25,_fqr26,_fqr33,_fqr27],[2,43112,4009,6387,3750,5389,1934,3019,5519,8076,3689,5519]⟩,⟨[_fqr46,_fqr47,_fqr31,_fqr48,_fqr49,_fqr12,_fqr50,_fqr51,_fqr26,_fqr52,_fqr53,_fqr54],[10,16,3,5,2,1,3,6,7,3,5,1]⟩,⟨[_fqr16,_fqr95,_fqr96,_fqr97,_fqr20,_fqr98,_fqr22,_fqr76,_fqr25,_fqr31,_fqr39,_fqr27],[1,6079,4888,1368,1875,684,967,4038,5454,15668,4890,5454]⟩,⟨[_fqr16,_fqr128,_fqr103,_fqr110,_fqr19,_fqr20,_fqr21,_fqr76,_fqr25,_fqr31,_fqr44,_fqr27],[3,5802,48632,6533,3567,5625,6079,12114,10283,8018,2052,10283]⟩,⟨[_fqr16,_fqr131,_fqr128,_fqr132,_fqr79,_fqr19,_fqr20,_fqr133,_fqr134,_fqr76,_fqr44],[1,8408,1934,5454,4829,11472,1875,11038,4204,4038,4888]⟩,⟨[_fqr16,_fqr103,_fqr169,_fqr30,_fqr170,_fqr20,_fqr21,_fqr76,_fqr25,_fqr31,_fqr44,_fqr27],[2,67264,6533,4155,3868,3750,8408,8076,9033,14056,1368,9033]⟩,⟨[_fqr196,_fqr197,_fqr198,_fqr199],[6,18237,1,3750]⟩,⟨[_fqr200,_fqr17,_fqr18,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr27],[2,464,421,78,58,26,574,115,345,205]⟩,⟨[_fqr200,_fqr201,_fqr20,_fqr21,_fqr22,_fqr23,_fqr25,_fqr33,_fqr202,_fqr27],[2,1384,78,173,26,153,345,421,115,205]⟩,⟨[_fqr200,_fqr32,_fqr201,_fqr20,_fqr21,_fqr22,_fqr25,_fqr39,_fqr33,_fqr202,_fqr27],[1,306,1304,39,163,13,96,306,287,287,26]⟩,⟨[_fqr200,_fqr17,_fqr32,_fqr92,_fqr20,_fqr21,_fqr22,_fqr25,_fqr39,_fqr33,_fqr27],[1,1304,593,287,39,163,13,96,306,287,26]⟩,⟨[_fqr200,_fqr17,_fqr34,_fqr147,_fqr19,_fqr20,_fqr21,_fqr22,_fqr25,_fqr33,_fqr27],[1,1304,287,306,287,39,163,13,96,287,26]⟩,⟨[_fqr200,_fqr222,_fqr223,_fqr20,_fqr21,_fqr22,_fqr25,_fqr31,_fqr39,_fqr33,_fqr27],[2,287,2608,78,326,26,479,823,287,574,339]⟩,⟨[_fqr200,_fqr229,_fqr131,_fqr32,_fqr99,_fqr20,_fqr134,_fqr22,_fqr25,_fqr39,_fqr33],[1,189,326,775,176,39,163,13,70,410,124]⟩,⟨[_fqr200,_fqr152,_fqr70,_fqr32,_fqr132,_fqr20,_fqr37,_fqr22,_fqr25,_fqr39,_fqr33],[1,1408,339,775,365,39,176,13,70,410,287]⟩,⟨[_fqr347,_fqr197,_fqr348,_fqr199],[6,606,1,78]⟩]
private theorem _fqk10:FQ.allOk 11 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr16,_fqr35,_fqr19,_fqr20,_fqr36,_fqr37,_fqr38,_fqr24,_fqr25,_fqr26,_fqr39,_fqr33,_fqr27],[1,18632,6260,1875,967,2329,967,6533,1250,4038,5071,3354,1250]⟩,⟨[_fqr16,_fqr152,_fqr96,_fqr153,_fqr105,_fqr154,_fqr19,_fqr20,_fqr133,_fqr74,_fqr37,_fqr76],[1,38632,9717,1934,1368,10283,11472,1875,11038,684,4829,4038]⟩,⟨[_fqr200,_fqr17,_fqr209,_fqr213,_fqr20,_fqr168,_fqr21,_fqr22,_fqr25,_fqr33,_fqr27],[3,1616,230,574,117,287,202,39,575,574,365]⟩,⟨[_fqr200,_fqr35,_fqr19,_fqr20,_fqr36,_fqr37,_fqr38,_fqr24,_fqr25,_fqr39,_fqr33,_fqr27],[1,992,293,39,13,124,13,287,96,293,287,26]⟩,⟨[_fqr200,_fqr214,_fqr19,_fqr215,_fqr20,_fqr216,_fqr22,_fqr25,_fqr217,_fqr218,_fqr33,_fqr27],[1,264,101,105,39,58,13,158,163,326,287,88]⟩,⟨[_fqr200,_fqr131,_fqr227,_fqr95,_fqr20,_fqr134,_fqr228,_fqr22,_fqr25,_fqr31,_fqr39,_fqr27],[1,574,992,574,39,287,124,13,383,1416,574,313]⟩,⟨[_fqr200,_fqr32,_fqr73,_fqr265,_fqr20,_fqr133,_fqr266,_fqr25,_fqr267,_fqr268,_fqr269,_fqr33],[1,145,176,44,39,410,13,70,13,44,202,199]⟩]
private theorem _fqk11:FQ.allOk 12 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr16,_fqr32,_fqr99,_fqr100,_fqr96,_fqr97,_fqr20,_fqr98,_fqr38,_fqr76,_fqr101,_fqr102,_fqr39],[1,22510,4829,8974,10342,1368,1875,684,5454,4038,5454,10908,11038]⟩,⟨[_fqr16,_fqr100,_fqr103,_fqr110,_fqr19,_fqr20,_fqr21,_fqr38,_fqr76,_fqr25,_fqr101,_fqr102,_fqr44,_fqr27],[2,4150,11040,11037,6387,3750,1380,4009,8076,5519,4009,8018,1368,5519]⟩,⟨[_fqr16,_fqr71,_fqr100,_fqr119,_fqr19,_fqr20,_fqr21,_fqr38,_fqr76,_fqr101,_fqr120,_fqr102,_fqr44],[4,22072,8302,22075,34850,7500,2759,8019,16152,8019,11038,16038,2736]⟩,⟨[_fqr16,_fqr71,_fqr79,_fqr170,_fqr19,_fqr20,_fqr133,_fqr21,_fqr38,_fqr76,_fqr101,_fqr102,_fqr44],[1,38632,9658,684,11472,1875,11038,4829,625,4038,625,1250,684]⟩,⟨[_fqr16,_fqr169,_fqr103,_fqr20,_fqr21,_fqr38,_fqr76,_fqr25,_fqr101,_fqr102,_fqr31,_fqr39,_fqr44,_fqr27],[1,5684,41368,1875,5171,967,4038,5000,967,1934,12490,3528,684,5000]⟩,⟨[_fqr16,_fqr71,_fqr128,_fqr32,_fqr73,_fqr20,_fqr21,_fqr38,_fqr76,_fqr101,_fqr102,_fqr39,_fqr44],[1,38632,684,22510,9658,1875,4829,625,4038,625,1250,11038,684]⟩,⟨[_fqr16,_fqr180,_fqr19,_fqr20,_fqr37,_fqr38,_fqr76,_fqr101,_fqr120,_fqr181,_fqr102,_fqr39,_fqr44],[3,115896,14110,5625,14487,2901,12114,2901,6368,4316,23066,7642,10684]⟩,⟨[_fqr200,_fqr17,_fqr211,_fqr212,_fqr19,_fqr20,_fqr80,_fqr74,_fqr21,_fqr75,_fqr25,_fqr39,_fqr33],[1,1512,365,52,762,39,13,26,189,13,70,397,313]⟩,⟨[_fqr200,_fqr229,_fqr131,_fqr232,_fqr19,_fqr20,_fqr80,_fqr134,_fqr228,_fqr75,_fqr25,_fqr120,_fqr39],[1,339,574,1408,632,39,13,287,176,13,70,26,293]⟩,⟨[_fqr200,_fqr229,_fqr233,_fqr19,_fqr20,_fqr134,_fqr38,_fqr25,_fqr101,_fqr102,_fqr39,_fqr33,_fqr27],[1,88,352,159,39,176,13,158,13,26,58,111,88]⟩,⟨[_fqr200,_fqr234,_fqr103,_fqr20,_fqr21,_fqr38,_fqr25,_fqr101,_fqr102,_fqr31,_fqr39,_fqr33,_fqr27],[1,176,1408,39,176,13,246,13,26,457,163,287,176]⟩,⟨[_fqr200,_fqr152,_fqr70,_fqr212,_fqr19,_fqr20,_fqr36,_fqr37,_fqr22,_fqr25,_fqr101,_fqr102,_fqr33],[1,1408,704,775,365,39,410,176,13,70,365,730,287]⟩,⟨[_fqr200,_fqr152,_fqr213,_fqr235,_fqr19,_fqr20,_fqr37,_fqr22,_fqr25,_fqr236,_fqr120,_fqr237,_fqr33],[2,2816,268,793,525,78,352,26,140,268,205,536,574]⟩,⟨[_fqr200,_fqr32,_fqr73,_fqr264,_fqr131,_fqr20,_fqr133,_fqr134,_fqr38,_fqr25,_fqr101,_fqr102,_fqr33],[1,365,176,176,352,39,410,176,13,70,13,26,111]⟩]
private theorem _fqk12:FQ.allOk 13 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr16,_fqr70,_fqr71,_fqr72,_fqr32,_fqr73,_fqr20,_fqr74,_fqr21,_fqr75,_fqr76,_fqr77,_fqr78,_fqr39],[1,1368,35896,1368,22510,9316,1875,684,4487,967,4038,967,1934,11038]⟩,⟨[_fqr16,_fqr71,_fqr72,_fqr79,_fqr19,_fqr20,_fqr80,_fqr74,_fqr21,_fqr22,_fqr76,_fqr81,_fqr82,_fqr33],[1,131936,46652,21321,11472,1875,11038,23326,16492,967,4038,11038,22076,22642]⟩,⟨[_fqr16,_fqr103,_fqr104,_fqr105,_fqr106,_fqr19,_fqr20,_fqr80,_fqr74,_fqr21,_fqr22,_fqr76,_fqr81,_fqr82],[1,131936,22642,1368,21321,11472,1875,11038,684,16492,967,4038,11038,22076]⟩,⟨[_fqr16,_fqr152,_fqr166,_fqr167,_fqr19,_fqr20,_fqr133,_fqr168,_fqr37,_fqr75,_fqr76,_fqr77,_fqr78,_fqr44],[1,38632,38632,18632,11472,1875,11038,19316,4829,10283,4038,10283,20566,20000]⟩,⟨[_fqr200,_fqr106,_fqr97,_fqr230,_fqr19,_fqr20,_fqr80,_fqr98,_fqr231,_fqr22,_fqr25,_fqr81,_fqr82,_fqr33],[1,775,1692,4792,365,39,410,846,599,13,70,410,820,1133]⟩,⟨[_fqr200,_fqr152,_fqr248,_fqr128,_fqr249,_fqr19,_fqr20,_fqr168,_fqr37,_fqr25,_fqr77,_fqr120,_fqr78,_fqr44],[2,2816,1586,52,525,525,78,793,352,140,525,205,1050,219]⟩,⟨[_fqr200,_fqr132,_fqr152,_fqr248,_fqr128,_fqr250,_fqr19,_fqr20,_fqr133,_fqr168,_fqr37,_fqr25,_fqr81,_fqr82],[1,417,1408,574,26,52,365,39,410,287,176,70,52,104]⟩,⟨[_fqr200,_fqr233,_fqr232,_fqr19,_fqr20,_fqr133,_fqr134,_fqr228,_fqr75,_fqr25,_fqr77,_fqr259,_fqr78,_fqr33],[5,704,7040,65,195,2050,352,880,65,350,65,352,1538,379]⟩]
private theorem _fqk13:FQ.allOk 14 _fqc13=true:=by decide +kernel
end _FQCerts


set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
set_option maxRecDepth 8000
private noncomputable def fr0:FQ.R:=.ge (.v 7) (.k 1)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.mul 2 (.v 8))
private noncomputable def fr2:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 4)) (.v 5)) (.mul 4 (.v 1))) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10140 (.v 2)) (.mul (-1116) (.neg (.v 0)))) (.mul 10916 (.neg (.v 1)))) (.mul 4635 (.v 4))) (.mul 4046 (.v 7))) (.mul 2965 (.neg (.v 3)))) (.mul 5224 (.neg (.v 5)))) (.mul 747 (.mul 2 (.v 8)))) (.mul 1768 (.v 6))) (.mul 3281 (.v 9))))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 3))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr9:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def fr10:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def fr11:FQ.R:=.ge (.v 2) (.k 1)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 2)) (.v 1))
private noncomputable def fr13:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def fr14:FQ.R:=.ge (.v 5) (.k 2)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.mul 2 (.v 9))
private noncomputable def fr16:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 4) (.v 7)) (.v 5)) (.mul 8 (.v 8))))
private noncomputable def fr17:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def fr18:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10140 (.v 2)) (.mul (-1116) (.neg (.v 0)))) (.mul 10916 (.neg (.v 1)))) (.mul 4635 (.v 4))) (.mul 4046 (.v 7))) (.mul 2965 (.neg (.v 3)))) (.mul 5224 (.neg (.v 5)))) (.mul 747 (.mul 2 (.v 9)))) (.mul 1768 (.v 6))) (.mul 3281 (.v 10))))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr20:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 5))) (.v 4)) (.v 2))
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1))) (.v 3))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 1))
private noncomputable def fr24:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 16))
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr26:FQ.R:=.lt (.v 2) (.k 11)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 10))) (.v 7)) (.v 4))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 9))))
private noncomputable def fr29:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 8))))
private noncomputable def fr30:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 4 (.v 2))) (.mul 3 (.v 0))) (.v 1))
private noncomputable def fr31:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fr32:FQ.R:=.le (.k 0) (.sub (.sub (.k 1) (.v 0)) (.v 2))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.sub (.v 10) (.k 16))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr35:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr36:FQ.R:=.lt (.v 8) (.k 6)
private noncomputable def fr37:FQ.R:=.lt (.v 9) (.k 3)
private noncomputable def fr38:FQ.R:=.ge (.v 2) (.k 11)
private noncomputable def fr39:FQ.R:=.ge (.v 6) (.k 3)
private noncomputable def fr40:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 5))))
private noncomputable def fr41:FQ.R:=.le (.k 0) (.neg (.sub (.v 7) (.k 16)))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 4)))
private noncomputable def fr43:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.v 2)) (.v 4)) (.mul 8 (.v 6)))
private noncomputable def fr44:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def fr45:FQ.R:=.lt (.v 1) (.k 14)
private noncomputable def fr46:FQ.R:=.lt (.v 5) (.k 6)
private noncomputable def fr47:FQ.R:=.ge (.v 3) (.k 11)
private noncomputable def fr48:FQ.R:=.ge (.v 7) (.k 3)
private noncomputable def fr49:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 6))))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.neg (.sub (.v 8) (.k 16)))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 5)))
private noncomputable def fr52:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 3)) (.v 5)) (.mul 8 (.v 7)))
private noncomputable def fr53:FQ.R:=.lt (.v 2) (.k 13)
private noncomputable def fr54:FQ.R:=.lt (.v 6) (.k 6)
private noncomputable def fr55:FQ.R:=.ge (.v 0) (.k 1)
private noncomputable def fr56:FQ.R:=.ge (.v 3) (.k 13)
private noncomputable def fr57:FQ.R:=.ge (.v 4) (.k 11)
private noncomputable def fr58:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 10)) (.mul 2 (.v 7)))
private noncomputable def fr59:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 13))) (.v 10)) (.v 4)))
private noncomputable def fr60:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 12))))
private noncomputable def fr61:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 11))))
private noncomputable def fr62:FQ.R:=.le (.k 0) (.neg (.sub (.v 13) (.k 16)))
private noncomputable def fr63:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10140 (.v 0)) (.mul (-1116) (.neg (.v 1)))) (.mul 10916 (.neg (.v 2)))) (.mul 4635 (.v 3))) (.mul 4046 (.v 4))) (.mul 2965 (.neg (.v 5)))) (.mul 5224 (.neg (.v 6)))) (.mul 747 (.mul 2 (.v 7)))) (.mul 1768 (.v 8))) (.mul 3281 (.v 9))))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.sub (.v 9) (.v 5))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr66:FQ.R:=.lt (.v 11) (.k 6)
private noncomputable def fr67:FQ.R:=.lt (.v 12) (.k 4)
private noncomputable def fr68:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 8))) (.v 6)) (.v 4))
private noncomputable def fr69:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 5)) (.mul 8 (.v 7))))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.mul 4 (.v 2))) (.mul 3 (.v 0))) (.v 1))
private noncomputable def fr71:FQ.R:=.le (.k 0) (.sub (.v 8) (.k 16))
private noncomputable def fr72:FQ.R:=.lt (.v 4) (.k 13)
private noncomputable def fr73:FQ.R:=.lt (.v 7) (.k 3)
private noncomputable def fr74:FQ.R:=.ge (.v 4) (.k 19)
private noncomputable def fr75:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.mul 4 (.v 2))) (.mul 3 (.v 0))) (.v 1))
private noncomputable def fr76:FQ.R:=.lt (.v 3) (.k 10)
private noncomputable def fr77:FQ.R:=.ge (.v 6) (.k 19)
private noncomputable def fr78:FQ.R:=.le (.k 0) (.mul 2 (.v 7))
private noncomputable def fr79:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 11))))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 10))))
private noncomputable def fr81:FQ.R:=.lt (.v 10) (.k 7)
private noncomputable def fr82:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def fr83:FQ.R:=.ge (.v 12) (.k 2)
private noncomputable def fr84:FQ.R:=.ge (.v 4) (.k 13)
private noncomputable def fr85:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 12)))
private noncomputable def fr86:FQ.R:=.lt (.v 11) (.k 7)
private noncomputable def fr87:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def fr88:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 12))) (.v 10)) (.v 4))
private noncomputable def fr89:FQ.R:=.le (.k 0) (.sub (.v 10) (.v 2))
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.v 12) (.k 16))
private noncomputable def fr91:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr92:FQ.R:=.lt (.v 11) (.k 3)
private noncomputable def fr93:FQ.R:=.ge (.v 6) (.k 6)
private noncomputable def fr94:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 5)) (.mul 2 (.v 4)))
private noncomputable def fr95:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 8))) (.v 5)) (.v 1)))
private noncomputable def fr96:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 3)) (.mul 8 (.v 7)))
private noncomputable def fr97:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 6)))
private noncomputable def fr98:FQ.R:=.lt (.v 0) (.k 15)
private noncomputable def fr99:FQ.R:=.ge (.v 6) (.k 1)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 5) (.mul 2 (.v 9))) (.v 7)) (.v 4))
private noncomputable def fr101:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 5)) (.mul 8 (.v 8))))
private noncomputable def fr102:FQ.R:=.le (.k 0) (.sub (.v 7) (.mul 2 (.v 6)))
private noncomputable def fr103:FQ.R:=.le (.k 0) (.sub (.v 9) (.k 16))
private noncomputable def fr104:FQ.R:=.lt (.v 4) (.k 14)
private noncomputable def fr105:FQ.R:=.lt (.v 8) (.k 3)
private noncomputable def fr106:FQ.R:=.ge (.v 5) (.k 6)
private noncomputable def fr107:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 3) (.mul 2 (.v 7))) (.v 4)) (.v 1)))
private noncomputable def fr108:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 0) (.v 1)) (.v 3)) (.mul 8 (.v 6)))
private noncomputable def fr109:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def fr110:FQ.R:=.lt (.v 0) (.k 14)
private noncomputable def fr111:FQ.R:=.lt (.v 4) (.k 3)
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def fr113:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr114:FQ.R:=.ge (.v 4) (.k 3)
private noncomputable def fr115:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 3) (.mul 2 (.v 5))) (.v 4)) (.v 1))
private noncomputable def fr116:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr117:FQ.R:=.lt (.v 1) (.k 13)
private noncomputable def fr118:FQ.R:=.ge (.v 10) (.k 6)
private noncomputable def fr119:FQ.R:=.ge (.v 11) (.k 3)
private noncomputable def fr120:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 11)))
private noncomputable def fr121:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 10)))
private noncomputable def fr122:FQ.R:=.lt (.v 6) (.k 24)
private noncomputable def fr123:FQ.R:=.ge (.v 4) (.k 24)
private noncomputable def fr124:FQ.R:=.le (.k 0) (.neg (.sub (.v 5) (.k 16)))
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 4)))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr127:FQ.R:=.lt (.v 8) (.k 7)
private noncomputable def fr128:FQ.R:=.ge (.v 0) (.k 3)
private noncomputable def fr129:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def fr130:FQ.R:=.ge (.v 7) (.k 2)
private noncomputable def fr131:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 11))) (.v 8)) (.v 4))
private noncomputable def fr132:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 10))))
private noncomputable def fr133:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 9))))
private noncomputable def fr134:FQ.R:=.le (.k 0) (.sub (.v 11) (.k 16))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr136:FQ.R:=.lt (.v 10) (.k 3)
private noncomputable def fr137:FQ.R:=.lt (.v 9) (.k 7)
private noncomputable def fr138:FQ.R:=.ge (.v 2) (.k 13)
private noncomputable def fr139:FQ.R:=.lt (.v 5) (.k 7)
private noncomputable def fr140:FQ.R:=.lt (.v 6) (.k 25)
private noncomputable def fr141:FQ.R:=.ge (.v 4) (.k 25)
private noncomputable def fr142:FQ.R:=.le (.k 0) (.neg (.sub (.v 6) (.k 16)))
private noncomputable def fr143:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 4)))
private noncomputable def fr144:FQ.R:=.ge (.v 10) (.k 3)
private noncomputable def fr145:FQ.R:=.ge (.v 11) (.k 7)
private noncomputable def fr146:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 6) (.mul 2 (.v 13))) (.v 10)) (.v 4))
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 5)) (.mul 2 (.v 11)))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.sub (.v 13) (.k 16))
private noncomputable def fr149:FQ.R:=.lt (.v 12) (.k 3)
private noncomputable def fr150:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul 2 (.v 7)))
private noncomputable def fr151:FQ.R:=.ge (.v 5) (.k 7)
private noncomputable def fr152:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 3)) (.mul 2 (.v 5)))
private noncomputable def fr153:FQ.R:=.ge (.v 6) (.k 7)
private noncomputable def fr154:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 4)) (.mul 2 (.v 6)))
private noncomputable def fr155:FQ.R:=.le (.k 0) (.mul 2 (.v 4))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 5)) (.mul 9 (.v 7))) (.mul 5 (.v 6))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 8))))
private noncomputable def fr157:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 6) (.v 7)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr158:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 13905 (.v 6)) (.mul (-12957) (.v 7))) (.mul (-4482) (.sub (.v 7) (.mul 2 (.v 4))))) (.mul 1896 (.v 3))) (.mul 19125 (.v 0))) (.mul 20601 (.v 1))) (.mul (-9876) (.v 2))) (.mul 13905 (.v 5))))
private noncomputable def fr159:FQ.R:=.ge (.v 8) (.k 1)
private noncomputable def fr160:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 6)) (.mul 5 (.v 7))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr161:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def fr162:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 5)) (.mul 9 (.v 7))) (.mul 5 (.v 6))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 8)))
private noncomputable def fr163:FQ.R:=.ge (.v 5) (.k 1)
private noncomputable def fr164:FQ.R:=.ge (.v 6) (.k 0)
private noncomputable def fr165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.mul 4 (.v 1))) (.mul 3 (.v 2))) (.v 0))
private noncomputable def fr166:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 5)) (.v 4)) (.mul 8 (.v 6)))
private noncomputable def fr167:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def fr168:FQ.R:=.le (.k 0) (.add (.v 4) (.v 2))
private noncomputable def fr169:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10012 (.v 2)) (.mul (-2040) (.neg (.v 0)))) (.mul 11065 (.neg (.v 1)))) (.mul 4823 (.v 4))) (.mul 4468 (.v 7))) (.mul 7857 (.neg (.v 3)))) (.mul 5177 (.neg (.v 5)))) (.mul 359 (.mul 2 (.v 9)))) (.mul 1075 (.v 6))) (.mul 0 (.v 10))))
private noncomputable def fr170:FQ.R:=.lt (.v 8) (.k 0)
private noncomputable def fr171:FQ.R:=.lt (.v 3) (.k 0)
private noncomputable def fr172:FQ.R:=.ge (.v 4) (.k 0)
private noncomputable def fr173:FQ.R:=.ge (.v 1) (.k 1)
private noncomputable def fr174:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10012 (.v 2)) (.mul (-2040) (.neg (.v 0)))) (.mul 11065 (.neg (.v 1)))) (.mul 4823 (.v 4))) (.mul 4468 (.v 7))) (.mul 7857 (.neg (.v 3)))) (.mul 5177 (.neg (.v 5)))) (.mul 359 (.mul 2 (.v 8)))) (.mul 1075 (.v 6))) (.mul 0 (.v 9))))
private noncomputable def fr175:FQ.R:=.lt (.v 4) (.k 2)
private noncomputable def fr176:FQ.R:=.le (.k 0) (.add (.sub (.sub (.v 2) (.mul 2 (.v 5))) (.v 3)) (.v 0))
private noncomputable def fr177:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 4))))
private noncomputable def fr178:FQ.R:=.lt (.v 2) (.k 21)
private noncomputable def fr179:FQ.R:=.lt (.v 4) (.k 6)
private noncomputable def fr180:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10012 (.v 0)) (.mul (-2040) (.neg (.v 1)))) (.mul 11065 (.neg (.v 2)))) (.mul 4823 (.v 3))) (.mul 4468 (.v 4))) (.mul 7857 (.neg (.v 5)))) (.mul 5177 (.neg (.v 6)))) (.mul 359 (.mul 2 (.v 7)))) (.mul 1075 (.v 8))) (.mul 0 (.v 9))))
private noncomputable def fr181:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def fr182:FQ.R:=.ge (.v 11) (.k 2)
private noncomputable def fr183:FQ.R:=.lt (.v 3) (.k 9)
private noncomputable def fr184:FQ.R:=.ge (.v 3) (.k 9)
private noncomputable def fr185:FQ.R:=.lt (.v 6) (.k 21)
private noncomputable def fr186:FQ.R:=.ge (.v 6) (.k 21)
private noncomputable def fr187:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 12))) (.v 10)) (.v 4)))
private noncomputable def fr188:FQ.R:=.le (.k 0) (.neg (.sub (.v 12) (.k 16)))
private noncomputable def fr189:FQ.R:=.ge (.v 3) (.k 22)
private noncomputable def fr190:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr191:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 3) (.v 4)) (.v 6)) (.mul 8 (.v 10)))
private noncomputable def fr193:FQ.R:=.lt (.v 6) (.k 23)
private noncomputable def fr194:FQ.R:=.ge (.v 4) (.k 23)
private noncomputable def fr195:FQ.R:=.ge (.v 2) (.k 22)
private noncomputable def fr196:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 4)) (.mul 2 (.v 3)))
private noncomputable def fr197:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 2) (.mul 2 (.v 6))) (.v 4)) (.v 0)))
private noncomputable def fr198:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def fr199:FQ.R:=.ge (.v 3) (.k 23)
private noncomputable def fr200:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.k 16)))
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 4)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 3)))
private noncomputable def fr202:FQ.R:=.ge (.v 0) (.k 13)
private noncomputable def fr203:FQ.R:=.ge (.v 1) (.k 23)
private noncomputable def fr204:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 3)) (.mul 2 (.v 2)))
private noncomputable def fr205:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 1) (.mul 2 (.v 4))) (.v 3)) (.v 0)))
private noncomputable def fr206:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def fr207:FQ.R:=.ge (.v 5) (.k 3)
private noncomputable def fr208:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 1) (.v 2)) (.v 4)) (.mul 8 (.v 5)))
private noncomputable def fr209:FQ.R:=.ge (.v 3) (.k 24)
private noncomputable def fr210:FQ.R:=.lt (.v 4) (.k 7)
private noncomputable def fr211:FQ.R:=.ge (.v 11) (.k 6)
private noncomputable def fr212:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def fr213:FQ.R:=.ge (.v 6) (.k 25)
private noncomputable def fr214:FQ.R:=.le (.k 0) (.neg (.add (.sub (.sub (.v 6) (.mul 2 (.v 11))) (.v 10)) (.v 4)))
private noncomputable def fr215:FQ.R:=.le (.k 0) (.neg (.sub (.v 11) (.k 16)))
private noncomputable def fr216:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2)) (.mul 5 (.v 6)))
private noncomputable def fr217:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.add (.add (.add (.add (.add (.add (.mul 14467 (.v 6)) (.mul (-14439) (.v 7))) (.mul (-2154) (.sub (.v 7) (.mul 2 (.v 4))))) (.mul (-47142) (.v 3))) (.mul 16665 (.v 0))) (.mul 26709 (.v 1))) (.mul (-8514) (.v 2))) (.mul 14469 (.v 5))))
private noncomputable def fr218:FQ.R:=.lt (.v 8) (.neg (.k 1))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 3)) (.mul 9 (.v 5))) (.mul 5 (.v 4))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 6))))
private noncomputable def fr220:FQ.R:=.lt (.v 6) (.k 0)
private noncomputable def fr221:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 6) (.v 3)) (.mul 2 (.v 8))))
private noncomputable def fr222:FQ.R:=.ge (.v 8) (.k 0)
private noncomputable def fr223:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 5) (.v 3)) (.mul 2 (.v 7))))
private noncomputable def fr224:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 4)) (.mul 9 (.v 6))) (.mul 5 (.v 5))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 8)))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 5) (.v 6)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr226:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def fr227:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def fr228:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 3)) (.mul 9 (.v 5))) (.mul 5 (.v 4))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 6)))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 4) (.v 5)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr230:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 1))
private noncomputable def fr231:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def fr232:FQ.R:=.ge (.v 4) (.k 1)
private noncomputable def fr233:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 4)) (.mul 9 (.v 6))) (.mul 5 (.v 5))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 8))))
private noncomputable def fr234:FQ.R:=.ge (.v 9) (.k 1)
private noncomputable def fr235:FQ.R:=.le (.k 0) (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 5)) (.mul 9 (.v 7))) (.mul 5 (.v 6))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 9)))
private noncomputable def fr236:FQ.R:=.ge (.v 4) (.k 2)
private noncomputable def fr237:FQ.R:=.le (.k 0) (.sub (.v 7) (.v 2))
private noncomputable def fr238:FQ.R:=.ge (.v 3) (.k 1)
private noncomputable def fr239:FQ.R:=.ge (.v 7) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr241:FQ.R:=.le (.k 0) (.sub (.v 6) (.v 2))
private noncomputable def fr242:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def fr243:FQ.R:=.ge (.v 3) (.k 2)
private noncomputable def fr244:FQ.R:=.ge (.v 9) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.k 0) (.sub (.sub (.v 6) (.v 3)) (.mul 2 (.v 8)))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 1))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr247:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr248:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 3) (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr249:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def fr250:FQ.R:=.lt (.v 6) (.k 2)
private noncomputable def fr251:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def fr252:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def fr253:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 0)) (.mul 2 (.v 2)))
private noncomputable def fr254:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def fr255:FQ.R:=.ge (.v 1) (.k 2)
private noncomputable def fr256:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 1) (.v 0)) (.mul 2 (.v 2))))
private noncomputable def fr257:FQ.R:=.ge (.v 6) (.k 2)
private noncomputable def fr258:FQ.R:=.lt (.v 4) (.k 4)
private noncomputable def fr259:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.mul 3 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr260:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 2 (.v 2)))
private noncomputable def fr261:FQ.R:=.lt (.v 3) (.k 4)
private noncomputable def fr262:FQ.R:=.le (.k 0) (.sub (.add (.sub (.v 2) (.v 3)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr263:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 1))
private noncomputable def fr264:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def fr265:FQ.R:=.ge (.v 1) (.k 4)
private noncomputable def fr266:FQ.R:=.ge (.v 8) (.k 2)
private noncomputable def fr267:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr268:FQ.R:=.ge (.v 0) (.k 2)
private noncomputable def fr269:FQ.R:=.ge (.v 1) (.k 6)
private noncomputable def fr270:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def fr271:FQ.R:=.ge (.v 8) (.k 3)
private noncomputable def fr272:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 5)) (.mul 9 (.v 7))) (.mul 5 (.v 6))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 9))))
private noncomputable def fr273:FQ.R:=.le (.k 0) (.sub (.v 7) (.mul 2 (.v 4)))
private noncomputable def fr274:FQ.R:=.lt (.v 8) (.k 4)
private noncomputable def fr275:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def fr276:FQ.R:=.ge (.v 8) (.k 4)
private noncomputable def fr277:FQ.R:=.ge (.v 9) (.neg (.k 1))
private noncomputable def fr278:FQ.R:=.le (.k 0) (.neg (.sub (.add (.add (.sub (.sub (.add (.mul 3 (.v 4)) (.mul 9 (.v 6))) (.mul 5 (.v 5))) (.mul 9 (.v 0))) (.mul 3 (.v 1))) (.mul 12 (.v 2))) (.mul 16 (.v 7))))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.sub (.v 6) (.mul 2 (.v 3)))
private noncomputable def fr280:FQ.R:=.lt (.v 7) (.k 5)
private noncomputable def fr281:FQ.R:=.ge (.v 6) (.k 5)
private noncomputable def fr282:FQ.R:=.lt (.v 7) (.k 4)
private noncomputable def fr283:FQ.R:=.ge (.v 7) (.k 5)
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr128,fr129],[1,1]⟩,⟨[fr268,fr129],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr55,fr112,fr113],[2,1,1]⟩,⟨[fr128,fr112,fr113],[2,1,1]⟩,⟨[fr255,fr267,fr44],[1,1,2]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr11,fr253,fr5,fr254],[2,1,1,1]⟩,⟨[fr255,fr256,fr129,fr9],[1,1,1,2]⟩,⟨[fr265,fr256,fr129,fr206],[1,1,1,2]⟩,⟨[fr269,fr256,fr129,fr270],[1,1,1,2]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr173,fr238,fr246,fr44,fr206],[2,5,1,5,3]⟩,⟨[fr173,fr262,fr263,fr44,fr264],[5,1,1,1,1]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr74,fr75,fr6,fr34,fr44,fr76],[1,1,1,4,3,2]⟩,⟨[fr199,fr200,fr201,fr34,fr44,fr117],[5,4,1,2,5,4]⟩,⟨[fr202,fr203,fr204,fr205,fr200,fr206],[1,1,1,1,2,2]⟩,⟨[fr11,fr236,fr247,fr23,fr6,fr252],[2,5,1,5,5,3]⟩,⟨[fr173,fr11,fr259,fr260,fr44,fr261],[2,10,1,5,5,3]⟩,⟨[fr11,fr114,fr247,fr23,fr6,fr261],[2,5,1,5,5,3]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr21,fr22,fr23,fr24,fr6,fr25,fr26],[1,1,1,2,5,1,3]⟩,⟨[fr114,fr115,fr116,fr24,fr34,fr44,fr117],[5,5,1,6,2,5,9]⟩,⟨[fr123,fr124,fr125,fr23,fr6,fr126,fr53],[5,4,1,5,5,2,4]⟩,⟨[fr176,fr177,fr112,fr24,fr126,fr178,fr179],[1,1,1,2,1,1,2]⟩,⟨[fr189,fr190,fr124,fr116,fr191,fr44,fr179],[5,4,4,1,2,5,8]⟩,⟨[fr209,fr190,fr124,fr116,fr191,fr44,fr210],[5,4,4,1,2,5,8]⟩,⟨[fr232,fr247,fr248,fr191,fr23,fr6,fr249],[5,1,3,1,5,5,6]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc7000:List FQ.C:=[⟨[fr141,fr40,fr142,fr143,fr17,fr23,fr6,fr139],[5,4,4,1,2,5,5,8]⟩,⟨[fr163,fr164,fr165,fr166,fr5,fr6,fr9,fr167],[1,8,1,1,1,4,3,3]⟩,⟨[fr163,fr164,fr165,fr166,fr12,fr5,fr6,fr171],[1,8,1,1,3,1,7,3]⟩,⟨[fr194,fr40,fr142,fr143,fr17,fr23,fr6,fr46],[5,4,4,1,2,5,5,8]⟩,⟨[fr195,fr106,fr196,fr197,fr142,fr198,fr6,fr167],[1,2,1,1,2,1,1,2]⟩,⟨[fr138,fr207,fr142,fr143,fr208,fr126,fr44,fr45],[1,40,4,1,5,2,5,5]⟩,⟨[fr219,fr32,fr6,fr34,fr126,fr91,fr175,fr220],[1,9,3,21,3,9,5,16]⟩,⟨[fr173,fr164,fr228,fr229,fr230,fr34,fr167,fr231],[1,16,1,5,4,8,3,4]⟩,⟨[fr243,fr219,fr6,fr34,fr91,fr44,fr175,fr242],[3,1,3,12,9,9,5,16]⟩,⟨[fr243,fr163,fr219,fr32,fr6,fr34,fr175,fr242],[3,9,1,9,3,21,5,16]⟩,⟨[fr219,fr6,fr34,fr126,fr91,fr44,fr258,fr220],[1,3,12,3,9,9,5,16]⟩,⟨[fr207,fr219,fr6,fr34,fr126,fr44,fr179,fr242],[9,1,3,12,3,9,5,16]⟩,⟨[fr163,fr219,fr32,fr6,fr34,fr126,fr258,fr220],[9,1,9,3,21,3,5,16]⟩]
private theorem frk7000:FQ.allOk 7 frc7000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr38,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr46],[3,40,2,4,1,5,5,5,4]⟩,⟨[fr106,fr39,fr107,fr41,fr108,fr109,fr34,fr110,fr111],[4,8,1,2,1,2,2,1,1]⟩,⟨[fr138,fr39,fr40,fr41,fr42,fr43,fr44,fr45,fr139],[3,40,2,4,1,5,5,5,4]⟩,⟨[fr151,fr39,fr41,fr42,fr43,fr152,fr126,fr44,fr45],[2,40,4,1,5,1,3,5,5]⟩,⟨[fr243,fr278,fr32,fr279,fr6,fr34,fr25,fr46,fr87],[18,1,9,9,3,21,3,5,16]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr47,fr48,fr49,fr50,fr51,fr52,fr23,fr6,fr53,fr54],[3,40,2,4,1,5,5,5,5,4]⟩,⟨[fr68,fr69,fr70,fr32,fr71,fr6,fr34,fr7,fr72,fr73],[3,2,1,3,6,1,7,3,5,16]⟩,⟨[fr93,fr48,fr94,fr95,fr50,fr96,fr97,fr34,fr98,fr10],[4,8,1,1,2,1,2,2,1,2]⟩,⟨[fr39,fr68,fr69,fr70,fr32,fr71,fr6,fr34,fr72,fr73],[3,3,2,1,3,6,1,7,5,16]⟩,⟨[fr153,fr48,fr50,fr51,fr52,fr23,fr154,fr6,fr25,fr53],[2,40,4,1,5,5,1,5,3,5]⟩,⟨[fr93,fr48,fr50,fr51,fr52,fr23,fr154,fr6,fr25,fr53],[2,40,4,1,5,5,1,5,3,5]⟩,⟨[fr222,fr223,fr224,fr225,fr17,fr34,fr226,fr175,fr227],[16,4,1,9,4,24,3,3,8]⟩,⟨[fr173,fr232,fr233,fr223,fr17,fr32,fr34,fr7,fr227,fr20],[3,3,1,5,5,9,21,9,10,16]⟩,⟨[fr236,fr233,fr223,fr17,fr32,fr6,fr34,fr7,fr227,fr20],[3,1,5,5,9,3,21,9,10,16]⟩,⟨[fr238,fr239,fr222,fr224,fr240,fr230,fr241,fr5,fr175,fr242],[5,10,16,1,5,3,12,6,3,21]⟩,⟨[fr55,fr238,fr239,fr222,fr224,fr32,fr240,fr226,fr175,fr250],[21,5,10,16,1,12,5,3,3,9]⟩,⟨[fr281,fr233,fr223,fr17,fr32,fr6,fr34,fr25,fr282,fr20],[9,1,5,5,9,3,21,3,10,16]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc10000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10],[1081,747,5224,1,2965,6340,9980,1768,3281,5532,5813]⟩,⟨[fr11,fr0,fr1,fr2,fr3,fr12,fr4,fr5,fr7,fr8,fr13],[9667,2162,1494,4635,2,3292,5930,6867,3536,6562,5813]⟩,⟨[fr99,fr100,fr101,fr70,fr32,fr102,fr103,fr6,fr34,fr104,fr105],[6,3,2,1,3,3,6,1,7,5,16]⟩,⟨[fr173,fr1,fr2,fr17,fr174,fr12,fr4,fr5,fr7,fr175],[15162,359,5177,3389,1,5519,4468,7217,1075,5531]⟩,⟨[fr236,fr272,fr221,fr17,fr273,fr6,fr34,fr91,fr44,fr274,fr275],[18,1,5,5,9,3,12,3,9,10,16]⟩]
private theorem frk10000:FQ.allOk 10 frc10000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr14,fr15,fr16,fr2,fr17,fr18,fr12,fr5,fr6,fr19,fr7,fr20],[6325,1494,8092,8681,5930,2,5763,10913,18655,6562,3536,64736]⟩,⟨[fr27,fr28,fr29,fr30,fr31,fr32,fr33,fr6,fr34,fr35,fr36,fr37],[3,2,5,1,5,3,6,1,7,3,10,16]⟩,⟨[fr48,fr27,fr28,fr29,fr30,fr31,fr32,fr33,fr6,fr34,fr127,fr37],[3,3,2,5,1,5,3,6,1,7,10,16]⟩,⟨[fr155,fr156,fr157,fr158,fr5,fr6,fr34,fr126,fr91,fr20],[8964,1767,18975,2,3372,46503,77352,3792,33111,28272]⟩,⟨[fr159,fr160,fr161,fr162,fr157,fr158,fr5,fr6,fr126,fr91],[102864,11910,8964,6429,24225,2,12336,21915,27612,8523]⟩,⟨[fr11,fr168,fr15,fr16,fr2,fr17,fr169,fr12,fr5,fr7,fr170],[8241,7873,359,4468,709,7857,1,8229,2749,1075,35744]⟩,⟨[fr11,fr172,fr15,fr16,fr2,fr17,fr169,fr12,fr5,fr7,fr20],[16114,7873,359,4468,709,7857,1,8229,2749,1075,35744]⟩,⟨[fr77,fr78,fr132,fr30,fr31,fr180,fr32,fr6,fr34,fr65,fr181],[7873,718,8936,9291,15714,2,7849,13371,22883,2150,71488]⟩,⟨[fr55,fr118,fr184,fr78,fr31,fr180,fr32,fr121,fr6,fr65,fr185],[21077,8936,4823,359,3389,1,11065,4468,2040,1075,5177]⟩,⟨[fr55,fr144,fr57,fr78,fr192,fr31,fr180,fr32,fr6,fr65,fr193],[21077,38584,9291,359,4823,7857,1,11065,2040,1075,10000]⟩,⟨[fr155,fr156,fr17,fr217,fr32,fr6,fr34,fr91,fr35,fr218],[10770,14467,235710,5,46878,176946,177912,115746,47238,231472]⟩,⟨[fr155,fr221,fr157,fr217,fr5,fr6,fr34,fr91,fr167,fr20],[2154,2126,16593,1,72,26709,57858,14469,49268,4252]⟩,⟨[fr234,fr160,fr155,fr221,fr235,fr157,fr217,fr230,fr13,fr87,fr170],[6888416,373803,30156,87618,430526,1321377,14,917652,1089012,916644,175236]⟩,⟨[fr234,fr160,fr155,fr221,fr235,fr157,fr17,fr217,fr237,fr6,fr170],[154336,17397,4308,8186,9646,33159,67676,2,144,24480,16372]⟩,⟨[fr159,fr160,fr155,fr162,fr157,fr17,fr217,fr5,fr6,fr87],[463008,43969,12924,28938,99585,194914,6,41002,73440,40570]⟩,⟨[fr55,fr222,fr244,fr155,fr235,fr17,fr217,fr245,fr237,fr6,fr87],[60072,77164,77168,2154,4823,8560,1,38582,66390,12240,126390]⟩,⟨[fr55,fr173,fr222,fr244,fr161,fr235,fr17,fr217,fr32,fr245,fr251],[126462,12240,77164,77168,2154,4823,8560,1,66390,38582,57846]⟩,⟨[fr55,fr159,fr160,fr161,fr162,fr157,fr17,fr217,fr6,fr251],[41002,463008,43969,12924,28938,99585,194914,6,73440,27646]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr257,fr160,fr161,fr157,fr217,fr5,fr6,fr91,fr167],[49522,24621,21540,21285,10,22260,267090,144690,422178]⟩,⟨[fr159,fr244,fr161,fr235,fr17,fr217,fr245,fr5,fr6,fr9,fr10],[77164,77168,60000,4823,8560,1,38582,60072,12240,66390,115692]⟩,⟨[fr266,fr161,fr157,fr17,fr217,fr245,fr5,fr6,fr91,fr251],[49354,4308,4257,69607,2,24677,29073,53418,28938,24621]⟩,⟨[fr232,fr130,fr156,fr17,fr217,fr6,fr34,fr91,fr44,fr170],[21540,47238,14467,235710,5,176946,131034,115746,46878,231472]⟩,⟨[fr232,fr266,fr244,fr212,fr235,fr17,fr217,fr245,fr5,fr6,fr73],[4308,77164,77168,66390,4823,8560,1,38582,60072,12240,60000]⟩,⟨[fr159,fr160,fr161,fr162,fr157,fr17,fr217,fr5,fr6,fr54],[771680,82497,21540,48230,165975,306426,10,22260,122400,27646]⟩,⟨[fr271,fr244,fr161,fr212,fr235,fr17,fr217,fr245,fr5,fr6,fr175],[77164,77168,60000,66390,4823,8560,1,38582,60072,12240,115692]⟩,⟨[fr236,fr271,fr234,fr160,fr212,fr235,fr17,fr217,fr245,fr5,fr6],[4308,5164,77168,12000,66390,4823,20560,1,2582,72,12240]⟩,⟨[fr276,fr161,fr212,fr17,fr217,fr245,fr5,fr6,fr91,fr111],[28934,16593,8514,32675,1,14467,16665,26709,14469,28878]⟩,⟨[fr114,fr160,fr157,fr17,fr217,fr273,fr6,fr91,fr44],[99044,24677,12771,233498,6,36598,160254,86814,36166]⟩,⟨[fr55,fr159,fr277,fr155,fr235,fr17,fr217,fr245,fr237,fr6,fr87],[60072,77164,77168,2154,4823,8560,1,38582,66390,12240,126390]⟩,⟨[fr55,fr159,fr244,fr161,fr235,fr17,fr217,fr32,fr245,fr6,fr73],[126462,77164,77168,2154,4823,8560,1,66390,38582,12240,57846]⟩,⟨[fr55,fr266,fr161,fr17,fr217,fr32,fr245,fr6,fr91,fr73],[25179,28934,2154,32675,1,8514,14467,26709,14469,14439]⟩,⟨[fr48,fr161,fr156,fr17,fr217,fr32,fr6,fr34,fr91,fr170],[58008,10770,14467,235710,5,46878,176946,177912,115746,231472]⟩,⟨[fr55,fr266,fr244,fr161,fr235,fr17,fr217,fr32,fr245,fr6,fr175],[126462,77164,77168,60000,4823,8560,1,66390,38582,12240,115692]⟩,⟨[fr55,fr236,fr266,fr234,fr160,fr235,fr17,fr217,fr32,fr245,fr6],[66462,4308,5164,77168,12000,4823,20560,1,66390,2582,12240]⟩,⟨[fr55,fr236,fr271,fr244,fr235,fr17,fr217,fr32,fr245,fr6,fr280],[126462,4308,77164,77168,4823,8560,1,66390,38582,12240,60000]⟩,⟨[fr55,fr283,fr159,fr160,fr161,fr162,fr17,fr217,fr32,fr6],[186476,19372,231504,38582,6462,14469,64262,3,199170,36720]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc11002:List FQ.C:=[⟨[fr55,fr276,fr160,fr161,fr17,fr217,fr32,fr245,fr6,fr91],[53700,58036,14439,10770,177814,5,42570,29018,133545,72345]⟩]
private theorem frk11002:FQ.allOk 11 frc11002=true:=by decide +kernel
@[reducible] private noncomputable def frc12000:List FQ.C:=[⟨[fr77,fr78,fr79,fr80,fr30,fr63,fr32,fr64,fr6,fr34,fr65,fr81,fr82],[7273,1494,8724,632,8997,2,6711,6562,11229,20867,3536,1264,69792]⟩,⟨[fr55,fr118,fr119,fr0,fr120,fr63,fr32,fr121,fr64,fr6,fr91,fr65,fr122],[21056,17362,37080,1494,4635,1,10916,8681,3281,1116,8997,1768,9859]⟩,⟨[fr130,fr131,fr132,fr133,fr30,fr31,fr32,fr134,fr135,fr6,fr34,fr136,fr137],[6,3,2,5,1,5,3,6,3,1,7,16,10]⟩,⟨[fr55,fr119,fr84,fr130,fr80,fr120,fr63,fr32,fr64,fr6,fr65,fr81,fr140],[21056,37080,8997,1494,316,4635,1,10916,3281,1116,1768,632,9859]⟩,⟨[fr118,fr182,fr78,fr30,fr120,fr180,fr32,fr121,fr6,fr34,fr65,fr183],[15714,27112,359,8566,3389,1,15686,7857,10606,38885,1075,15698]⟩,⟨[fr55,fr56,fr213,fr58,fr214,fr215,fr212,fr216,fr31,fr180,fr6,fr65],[15913,19292,4863,1436,1436,22180,44260,4827,21774,4,8160,4300]⟩]
private theorem frk12000:FQ.allOk 12 frc12000=true:=by decide +kernel
@[reducible] private noncomputable def frc13000:List FQ.C:=[⟨[fr11,fr88,fr78,fr79,fr30,fr63,fr32,fr89,fr90,fr64,fr6,fr91,fr65,fr92],[6165,1265,747,2781,3708,1,984,1265,2530,3281,4824,316,1768,22248]⟩,⟨[fr48,fr88,fr79,fr30,fr63,fr32,fr150,fr90,fr64,fr6,fr34,fr91,fr65,fr92],[4024,1265,2781,3708,1,984,1265,2530,3281,4824,4900,316,1768,22248]⟩,⟨[fr186,fr58,fr187,fr79,fr188,fr30,fr31,fr180,fr32,fr6,fr34,fr65,fr92],[4834,359,359,4827,718,4825,7857,1,4463,6865,12698,1075,38616]⟩,⟨[fr55,fr211,fr56,fr58,fr187,fr188,fr212,fr31,fr180,fr147,fr6,fr65,fr140],[10012,9654,4823,359,359,718,11065,3030,1,4827,2040,1075,4818]⟩]
private theorem frk13000:FQ.allOk 13 frc13000=true:=by decide +kernel
@[reducible] private noncomputable def frc14000:List FQ.C:=[⟨[fr55,fr56,fr57,fr58,fr59,fr60,fr61,fr62,fr63,fr32,fr64,fr6,fr65,fr66,fr67],[21056,9112,632,747,747,4477,316,1494,1,10916,3281,1116,1768,632,35816]⟩,⟨[fr55,fr83,fr84,fr58,fr59,fr61,fr62,fr85,fr63,fr64,fr6,fr65,fr86,fr9,fr87],[10140,37080,18856,9859,9859,316,19718,4635,1,3281,1116,1768,632,10916,18224]⟩,⟨[fr144,fr145,fr0,fr146,fr60,fr30,fr63,fr147,fr148,fr64,fr6,fr34,fr91,fr65,fr149],[281,3280,1494,281,2125,3380,1,1640,562,3281,4496,2604,1956,1768,17000]⟩,⟨[fr55,fr145,fr56,fr58,fr59,fr60,fr62,fr63,fr32,fr147,fr64,fr6,fr91,fr65,fr67],[21056,632,9112,747,747,4477,1494,1,10916,316,3281,1116,632,1768,35816]⟩]
private theorem frk14000:FQ.allOk 14 frc14000=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower


section UnitFits60
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
/- At level sixteen keep a second valuation inequality before discarding the motion. -/
def ledgerF65 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 0≤600496274*(nLow-nOne)+300248277*nOne-281846351*nThree+100000200*(degK/2)+132931248*degU-232930848*degY-48721459*(524288+zDen-degR)+31234555*(zDen+degY/4)+160425736*degY-89588448*(524288+zDen)+16708008*zDen+9382748*(-16)+1735250*(6*(4*zDen+degY)+2*max 0 (8*zDen+2*degK-4*degU-4*degR))
def ledgerA65 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (31000≤degY ∧ 0≤264288188*(nLow-nOne)+233669929*nOne-220202540*nThree+100000200*(degK/2)+81986003*degU-181985603*degY-26772174*(524288+zDen-degR)+24906545*(zDen+degY/4)+50*degY-75309354*(524288+zDen)+13036010*zDen+7302174*(-16)+4503587*(2*zDen+degY/4)+2172663*(8*zDen+5*degY/2)) ∨
 (degY≤11215 ∧ 0≤513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*degY-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2)) ∨
 (11215≤degY ∧ degY≤31000 ∧ 0≤513600360*(nLow-nOne)+256800350*nOne-241999900*nThree+100000200*(degK/2)+100000350*degU-199999950*degY-23985714*(524288+zDen-degR)+53046925*(zDen+degY/4)+143200050*((2097152+133*degY)/320)-95756200*(524288+zDen)+25462532*zDen+8025000*(-16)+4243750*(8*zDen+5*degY/2))
def ledgerP65 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop:=
 0≤560588055*(nLow-nOne)+280249196*nOne-263977135*nThree+100000200*(degK/2)+118268338*degU-218267938*degY-71822490*(524288+zDen-degR)+5514864*a65+17966444*(zDen+degY/4)+160792812*degY-57733685*(524288+zDen)+15812170*zDen+5450237*(-16)+3166738*(2*zDen+degY/4)+4405429*(4*zDen+5*degY/2+max 0 (8*zDen+2*degK-4*degU-4*degR))
inductive Prows45 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
 | p16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow)
   (credit65:ledgerF65 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
 | p16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow)
   (credit65:ledgerF65 degR zDen degK degU degY nLow nOne nThree):Prows45 degR zDen degK degU degY nLow nOne nThree
end
section
inductive Erows45 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerA65 degR zDen degK degU degY nLow nOne nThree):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m1 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:46446755904+34714*zDen+147437*degY+190922*nThree≤44073*degK+70646*degU+29438*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | upper16m0 (b0:4*zDen+32≤degY) (tall:31000≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:46446755904+68538*zDen+147437*degY+190922*nThree≤35617*degK+87558*degU+46350*degR+200000*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:1970069770240+1078848*zDen+1186859*degY+7626240*nThree≤1826304*degK+2691072*degU+1353984*degR+7680000*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | lower16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:1970069770240+2519616*zDen+1186859*degY+7626240*nThree≤1466112*degK+3411456*degU+2074368*degR+7680000*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m1 (b0:4*zDen+32≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
   (row:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | flat16m0 (b0:4*zDen+32≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
   (row:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow)
   (credit65:ledgerP65 degR zDen degK degU degY nLow nOne nThree a65):Erows45 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):Erows45 degR zDen degK degU degY nLow nOne nThree a65
inductive DirectCaps67 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerA65 degR zDen degK degU degY nLow nOne nThree):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
section
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
def Predicate0 (x:ℕ → ℚ):Prop:=((x 4)≥(0:ℚ))
def Predicate1 (x:ℕ → ℚ):Prop:=((x 5)≥(0:ℚ))
def Predicate2 (x:ℕ → ℚ):Prop:=((x 6)≥(0:ℚ))
def Predicate3 (x:ℕ → ℚ):Prop:=((x 7)≥(0:ℚ))
def Predicate4 (x:ℕ → ℚ):Prop:=(((x 7)+((3:ℚ)*(x 6)))≤(75001:ℚ))
def Predicate5 (x:ℕ → ℚ):Prop:=((x 2)=((x 1)+(5242874:ℚ)))
def Predicate6 (x:ℕ → ℚ):Prop:=((x 3)=((x 4)+(x 5)))
def Predicate7 (x:ℕ → ℚ):Prop:=(((x 1)+((2:ℚ)*(x 3)))<(423870:ℚ))
def Predicate8 (x:ℕ → ℚ):Prop:=((x 12)≥(0:ℚ))
def Predicate9 (x:ℕ → ℚ):Prop:=((x 8)≤(x 1))
def Predicate10 (x:ℕ → ℚ):Prop:=(((x 9)+(2:ℚ))≤(x 1))
def Predicate11 (x:ℕ → ℚ):Prop:=(((x 10)+(x 12)+(5:ℚ))≤((2:ℚ)*(x 1)))
def Predicate12 (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 13))+(x 12)+(3:ℚ))≤((2:ℚ)*(x 1)))
def Predicate13 (x:ℕ → ℚ):Prop:=((x 13)=((x 15)+((2:ℚ)*(x 16))))
def Predicate14 (x:ℕ → ℚ):Prop:=((x 19)≤(x 18))
def Predicate15 (x:ℕ → ℚ):Prop:=((((2:ℚ)*(x 17))+(x 15)+(1:ℚ))≤((x 8)+(x 9)))
def Predicate16 (x:ℕ → ℚ):Prop:=((x 11)=(((2:ℚ)*(x 15))+((2:ℚ)*(x 16))+(x 17)+(-(x 18))+((2:ℚ)*(x 14))))
def Predicate17 (x:ℕ → ℚ):Prop:=(((x 8)+((x 15)-((2:ℚ)*(x 19)))+((4:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+(2097176:ℚ))≤((9:ℚ)*(x 1)))
def Predicate18 (x:ℕ → ℚ):Prop:=(((24:ℚ)*(((1048576:ℚ)+(x 13))-(x 11)-(x 10)))≤(((20:ℚ)*((x 17)+(x 19)))+((3:ℚ)*((x 15)-((2:ℚ)*(x 19))))+((16:ℚ)*(((x 10)+(x 14))-((524288:ℚ)+(((x 18)-(x 19))/(2:ℚ)))))+((184:ℚ)*(x 4))+((144:ℚ)*(x 5))+((-24:ℚ)*(x 7))+((-208:ℚ)*(x 6))))
def Predicate20 (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((x 1)/(2:ℚ))+(-2:ℚ)))
def Predicate24 (x:ℕ → ℚ):Prop:=(((x 17)+(x 14))≤((x 16)+((((x 9)+(x 1))-(x 13))/(2:ℚ))+(-((x 12)/(4:ℚ)))+(-((7:ℚ)/(4:ℚ)))))
def Predicate30 (x:ℕ → ℚ):Prop:=(((25165824:ℚ)+((-(134:ℚ))*(x 4))+((-(96:ℚ))*(x 5))+((126:ℚ)*(x 6))+((-(24:ℚ))*(x 10))+((-(24:ℚ))*(x 11))+((24:ℚ)*(x 13))+((-(9:ℚ))*(x 15))+((-(19:ℚ))*(x 17))+((-(1:ℚ))*(x 19)))≤(0:ℚ))
def Predicate31 (x:ℕ → ℚ):Prop:=((x 16)≥(0:ℚ))
structure NativeRows (x:ℕ → ℚ):Prop where
 row0:Predicate0 x
 row1:Predicate1 x
 row2:Predicate2 x
 row3:Predicate3 x
 row4:Predicate4 x
 row5:Predicate5 x
 row6:Predicate6 x
 row7:Predicate7 x
 row8:Predicate8 x
 row9:Predicate9 x
 row10:Predicate10 x
 row11:Predicate11 x
 row12:Predicate12 x
 row13:Predicate13 x
 row14:Predicate14 x
 row15:Predicate15 x
 row16:Predicate16 x
 row17:Predicate17 x
 row18:Predicate18 x
 row30:Predicate30 x
 row31:Predicate31 x
def FirstPlaneUpper (x:ℕ → ℚ):Prop:=Predicate20 x∨Predicate24 x
def Predicate32 (x:ℕ→ℚ):=x 11≤ x 13+x 1-4
def Predicate33 (x:ℕ→ℚ):=x 11≤2*x 13+2*x 12-2
def ShiftedUpper (x:ℕ→ℚ):=Predicate32 x∨Predicate33 x
def Predicate34 (x:ℕ→ℚ):Prop:=x 11≤ x 10
def Predicate35 (x:ℕ→ℚ):Prop:=x 11≤2*x 8+4*x 14
def PolarUpper (x:ℕ→ℚ):Prop:=Predicate34 x∨Predicate35 x
end ProximityPrize.SubmissionBinaryLower.BetaKernel.Table.terminalSmall
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
def leadingObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000
def directObjective (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000
def evenObjective47 (x:ℕ → ℚ) (z:ℚ):ℚ :=
 (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000
def terminalPrices (x:ℕ → ℚ) (z:ℚ):Prop :=
 294802≤directObjective x z∨297056≤leadingObjective x z∨289564≤evenObjective47 x z
def qDegree (x:ℕ → ℚ):ℚ:=524288+(x 18-x 19)/2
def uDegree (x:ℕ → ℚ):ℚ:=x 17+x 15-x 19
def yDegree (x:ℕ → ℚ):ℚ:=x 15-2*x 19
def sRow (x:ℕ → ℚ):Prop :=
 4*x 6-2*x 5-3*x 4≤x 10+x 14-qDegree x
def smallRow (x:ℕ → ℚ):Prop :=
 8*(1048576+x 13-x 11-x 10)+(x 15-2*x 19) ≤
  2*(2*x 17+x 15+20*(x 4+x 5)-4*x 5-20*x 6)+2*(x 18-x 19)
def wall1RowI (x:ℕ → ℚ):Prop :=
 4*(111*524288-57*x 14+66*(qDegree x-524288)-52*x 10-95*uDegree x-
  260*(x 4+x 5)+260*x 6)+127*yDegree x≤0
def wall1Correction (x:ℕ → ℚ):Prop :=
 qDegree x+2*yDegree x≤x 10/2+uDegree x+x 14+2*x 6+2*(x 4+x 5)
def wall1RowIII (x:ℕ → ℚ):Prop :=
 80*524288-80*x 14+60*(qDegree x-524288)-40*x 10-60*uDegree x+
  15*yDegree x-200*(x 4+x 5)+176*x 6+16*x 5≤0
def lossEven72 (x:ℕ → ℚ):Prop :=
 40*524288-40*x 14+28*(qDegree x-524288)-12*x 10-50*uDegree x+
  15*yDegree x-72*(x 4+x 5)+120*x 6≤0
def lossE (x:ℕ → ℚ):Prop :=
 44*(524288-x 14)+16*x 18-22*x 19 ≤
  12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4)
structure DegreeRows (x:ℕ → ℚ):Prop where
 n0:terminalSmall.Predicate0 x
 n1:terminalSmall.Predicate1 x
 n3:terminalSmall.Predicate2 x
 p8:terminalSmall.Predicate8 x
 p9:terminalSmall.Predicate9 x
 p10:terminalSmall.Predicate10 x
 p11:terminalSmall.Predicate11 x
 p12:terminalSmall.Predicate12 x
 p13:terminalSmall.Predicate13 x
 p14:terminalSmall.Predicate14 x
 p15:terminalSmall.Predicate15 x
 p16:terminalSmall.Predicate16 x
 p17:terminalSmall.Predicate17 x
 odd:2*x 18+1≤x 15
 first:terminalSmall.FirstPlaneUpper x
 shifted:terminalSmall.ShiftedUpper x
 polar:terminalSmall.PolarUpper x
 s:sRow x
theorem cut_disjunction {x:ℕ → ℚ} (row:DegreeRows x) :
  x 11-x 13-x 1+7/2-x 12/2≤0 ∨
   (terminalSmall.Predicate33 x∧terminalSmall.Predicate35 x ∧
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0):=by
 have p8:=row.p8
 have p11:=row.p11
 have p12:=row.p12
 have p10:=row.p10
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 rcases row.shifted with c | c
 ·unfold terminalSmall.Predicate32 at c
  exact Or.inl (by linarith only[p8,c])
 ·rcases row.polar with p | p
  ·unfold terminalSmall.Predicate33 at c
   unfold terminalSmall.Predicate34 at p
   exact Or.inl (by linarith only[c,p,p11])
  ·refine Or.inr ⟨c,p, ?_⟩
   rcases row.first with f | f
   ·unfold terminalSmall.Predicate20 at f
    linarith only[p12,f]
   ·unfold terminalSmall.Predicate24 at f
    linarith only[p10,f]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
-- site data common to all G. i = lowAllowance, b = orderOneCredit.
namespace AstraLog6430
open ProximityPrize.SubmissionBinaryLower
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
structure Site (i b v K r e w:ℤ):Prop where
 ii:0 ≤ i
 bi:b ≤ i
 bn:0≤b
 vn:0≤v
 iv:i+v≤1
 en:0≤e
 eu:e≤1
 er:(r-e)%2=0
 rn:0 ≤ r
 k : -i≤K
 so:4*v-3*i+b≤2*K-w
structure EvenSite47 (P i b v kd r e w a G c:ℤ):Prop extends Site i b v kd r e w where
 an:0≤a
 av:v=1→a=1
 cn:0≤c
 gap:P∣2*(kd-r+w)
 gdiv:P∣G
 cases:w≤ r+i∨(w=2*G+a-r∧w≤2*r+i-4*v∧5*w≤4*G+4*r-2*e+5*i+2 ∧
  (G=P∨(2*P≤ G∧2*G≤3*c)))
def gain (side:Bool) (j l:ℕ) (i b v K r e w G L a:ℤ):ℤ :=
 if l=0 then 64*K+110*r-37*w-46*e-64*G+64*L-208*v+250*i-23*b
 else if j=3 then (if side then 8*K+2*r+2*e-4*w-2*G+2*L+(G-G%16)+20*i-12*v+(a-a%2)
  else 11*K+4*r-e-5*w-4*G+4*L+(G-G%16)+32*i-15*b-14*v+(a-a%2))
 else 50*K+50*r-22*e-10*w-49*G+50*L-120*v+125*i
variable {i b v K r e w G L a:ℤ} {j l:ℕ} {side:Bool}
def Depth (l:ℕ) (G L t:ℤ):Prop :=
 (l=1 → -2≤ L∧(L<0 → t%4=2)) ∧
 (2≤ l → 32∣G∧t%4=0∧(0< G → -G≤8*L))
theorem pow_two_mod_three (j:ℕ):((2:ℤ)^j) % 3≠0:=by
 induction j with
 | zero => decide
 | succ j ih =>
  rw[pow_succ,Int.mul_emod]
  have small:(2:ℤ)^j % 3=1∨(2:ℤ)^j % 3=2:=by omega
  rcases small with h | h<;>rw[h]<;>decide
theorem bad_log_of_powers (j l:ℕ) (G h u d:ℤ)
  (j3:3≤j) (hl:l+3≤j∨(j=3∧l=1))
  (he:h=(2:ℤ)^l) (hg:(2:ℤ)^j∣G) (g8:8≤G)
  (dl : -(u % 2)≤d) (bad:24*(h*d) < -G) :
  (8*(h*d) = -G∧G%3≠0∧(8*(h*u)≤9*G∨11*G≤8*(h*u))) ∨
   (16*(h*d) = -G∧G%3≠0∧(16*(h*u)≤21*G∨23*G≤16*(h*u))) ∨
   (h*d = -2∧(G=8∨G=16∨G=24∨G=32∨G=40)∧(h*u)%4=2):=by
 have hp:0<h:=by rw[he]; positivity
 have dn:d<0:=by
  by_contra! d0
  have pp:=mul_nonneg hp.le d0
  omega
 have de:d = -1:=by omega
 have odd:u % 2=1:=by omega
 rw[de,mul_neg_one] at bad ⊢
 rcases hl with hl | ⟨rfl,rfl⟩
 ·obtain ⟨q,hq⟩:=hg
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hl
  have size:(2:ℤ)^(l+3+k)=8*h*((2:ℤ)^k):=by
   rw[he,pow_add,pow_add]
   norm_num
   <;> ring
  rw[size] at hq
  have qeq:(2:ℤ)^k*q=1∨(2:ℤ)^k*q=2:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   have lo:1≤(2:ℤ)^k*q:=by
    by_contra! hn
    rw[eq] at g8
    have hh:=mul_nonpos_of_nonneg_of_nonpos (show 0≤8*h by positivity) (show (2:ℤ)^k*q≤0 by omega)
    omega
   have hi:(2:ℤ)^k*q<3:=by
    by_contra! hn
    have hh:=mul_le_mul_of_nonneg_left hn (show 0≤8*h by positivity)
    omega
   omega
  have branches:G=8*h∨G=16*h:=by
   have eq:G=(8*h)*((2:ℤ)^k*q):=by rw[hq]; ring
   rcases qeq with hx|hx<;>rw[hx] at eq<;>omega
  rcases branches with gEq|gEq
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (8:ℤ)=2^3 by decide,← pow_add]
    exact pow_two_mod_three _
   refine Or.inl ⟨by omega,gmod, ?_⟩
   rw[gEq]
   have hu:u≤9∨11≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
  ·have gmod:G % 3≠0:=by
    rw[gEq,he,show (16:ℤ)=2^4 by decide,← pow_add]
    exact pow_two_mod_three _
   refine Or.inr (Or.inl ⟨by omega,gmod, ?_⟩)
   rw[gEq]
   have hu:u≤21∨23≤u:=by omega
   rcases hu with hu | hu
   ·left; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
   ·right; nlinarith only[mul_le_mul_of_nonneg_left hu hp.le]
 ·norm_num at he hg
  subst h
  exact Or.inr (Or.inr (by omega))
theorem near_log_bound {h t C G a w r i d1 L:ℤ}
  (hp:0<h) (gdiv:2*h∣G) (hc:2*C ≤ r+i)
  (cn:0≤C) (d1n:0≤d1) (an:0≤a) (hw:w-G+h ≤ i)
  (log:h*(t-t%2)≤L)
  (order:min (a+2*G-w-r) (G+d1-C)≤h*t) :
  G-L ≤ r+i:=by
 have loss:=mul_le_mul_of_nonneg_left (show t%2≤1 by omega) hp.le
 rw[mul_sub] at log
 rw[mul_one] at loss
 have ht:h*t-h≤L:=by linarith only[log,loss]
 rcases min_cases (a+2*G-w-r) (G+d1-C) with ⟨hmin,_⟩ | ⟨hmin,_⟩
 ·rw[hmin] at order
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 ζ order ht hw an)
 ·rw[hmin] at order
  by_cases ch:h≤C
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 ζ order ht hc d1n ch)
  ·obtain ⟨k,ke⟩:=gdiv
   have te:2*k≤t:=by
    by_contra! lt
    have hh:=mul_le_mul_of_nonneg_left (show t≤2*k-1 by omega) hp.le
    rw[mul_sub,mul_one] at hh
    have ee:h*(2*k)=G:=by rw[ke]; ring
    omega
   have te':2*k≤t-t%2:=by omega
   have hh:=mul_le_mul_of_nonneg_left te' hp.le
   rw[mul_sub] at hh
   have ee:h*(2*k)=G:=by rw[ke]; ring
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 ζ hh log ee hc cn)
theorem depth_of_log (j l:ℕ) (G h u d z t:ℤ)
  (hl:l+3≤j∨(j=3∧l=1)) (he:h=(2:ℤ)^l)
  (gd:(2:ℤ)^j∣G) (zd:(2:ℤ)^j∣z) (ord:h*u=z+t)
  (lo : -(u%2)≤ d):Depth l G (h*d) t:=by
 constructor
 ·intro l1
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  rw[l1] at he
  norm_num at he
  subst h
  omega
 ·intro l2
  have jl:l+3≤ j:=by omega
  have d32:(32:ℤ)∣G :=
   dvd_trans (show (2:ℤ)^5∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) gd
  have d4:(4:ℤ)∣z :=
   dvd_trans (show (2:ℤ)^2∣(2:ℤ)^j from pow_dvd_pow _ (by omega)) zd
  have d4':(4:ℤ)∣h*u:=dvd_mul_of_dvd_left
   (show (4:ℤ)∣h by rw[he]; exact pow_dvd_pow 2 l2) _
  refine ⟨d32,by omega,?_⟩
  intro gp
  have div:8*h∣G:=by
   rw[he,show (8:ℤ)=2^3 by decide,←pow_add,add_comm]
   exact dvd_trans (pow_dvd_pow _ jl) gd
  have large:=Int.le_of_dvd gp div
  have dp : -1≤d:=by omega
  have hp:0<h:=by rw[he]; positivity
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 ζ large (mul_le_mul_of_nonneg_left dp hp.le))
theorem away_log_bound {h z u y d:ℤ} (hp:0<h) (zd:2*h∣z)
  (ordEq:h*u=z+y) (log : -(u%2)≤d) :
  -y≤h*d∨y≤h*d:=by
 obtain ⟨k,ke⟩:=zd
 have dy:y=h*(u-2*k):=by rw[mul_sub,← mul_assoc,show h*2=2*h by ring,← ke]; omega
 have hn : -h≤h*d:=by
  have d1 : -1≤d:=by omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left d1 hp.le
 by_cases even:u%2=0
 ·have d0:0≤d:=by omega
  have hh:=mul_nonneg hp.le d0
  omega
 ·by_cases low:u-2*k ≤ -1
  ·right
   have hh:=mul_le_mul_of_nonneg_left low hp.le
   rw[mul_neg_one,← dy] at hh
   omega
  ·left
   have high:1≤u-2*k:=by omega
   have hh:=mul_le_mul_of_nonneg_left high hp.le
   rw[mul_one,← dy] at hh
   omega
end AstraLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
section
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
def eighthGuard64 (x:ℕ→ℚ) (z:ℚ):Prop:=
 1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z+146691*x 20<288639000000
 ∧ 1000000*x 1+2370798*x 4+1185232*x 5-1062815*x 6-72994*z+179412*x 20<293354000000
 ∧ (x 20+x 5≤32000 → (0≤-78993322-x 1+7296*x 20-748*x 4-748*x 5+5488*x 6 → 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258650*x 20+182000*x 22<314028000000) ∧
    (0≤860547082-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6 → 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156193*x 20<287243000000))
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
section
open B6430Wall1R BetaKernel.Table
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
structure Core48 (x:ℕ→ℚ) (z:ℚ):Prop where
 row:DegreeRows x
 hz:z≤x 8
 short39:1000*x 1+1302*(2*x 4+x 5)≤314720000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤317739000+1145*x 6
 cor:wall1Correction x
 op1:evenObjective47 x z<289564
 op2:leadingObjective x z<297056
 op3:directObjective x z<294802
end
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
structure Plain53 (x:ℕ→ℚ) (z:ℚ):Prop where
 hz:z≤x 8
 n0:0≤x 4
 n1:0≤x 5
 n3:0≤x 6
 p8:0≤x 12
 p9:x 8≤x 1
 p10:x 9+2≤x 1
 p11:x 10+x 12+5≤2*x 1
 p12:2*x 13+x 12+3≤2*x 1
 p13:x 13=x 15+2*x 16
 p14:x 19≤x 18
 p15:2*x 17+x 15+1≤x 8+x 9
 p16:x 11=2*x 15+2*x 16+x 17-x 18+2*x 14
 p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 odd:2*x 18+1≤x 15
 s:4*x 6-2*x 5-3*x 4≤x 10+x 14-(524288+(x 18-x 19)/2)
 short39:1000*x 1+1302*(2*x 4+x 5)≤314720000+1197*x 6
 tight42:1000*x 1+1317*(x 4+x 5)≤317739000+1145*x 6
 cor:524288+(x 18-x 19)/2+2*(x 15-2*x 19)≤x 10/2+(x 17+x 15-x 19)+x 14+2*x 6+2*(x 4+x 5)
 op3:(1000000*x 1+2436490*x 4+1218181*x 5-1087331*x 6-67688*z)/1000000<294802
 op2:(1000000*x 1+2490636*x 4+1245221*x 5-1108016*x 6-63613*z)/1000000<297056
 op1:(1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<289564
 r0:52+8*x 11+16*x 17≤17*x 1+7*x 8+4*x 12+16*x 16
 r1:70+16*x 11+9*x 17+3*x 18≤22*x 1+3*x 8+15*x 12+13*x 13+6*x 16
 r2:9+2*x 11+x 17+x 18≤3*x 1+x 12+2*x 13
 r3:108+2*x 8+8*x 10+14*x 11+4*x 14+7*x 17+7*x 18≤39*x 1+14*x 13
theorem Core48.plain53 {x:ℕ→ℚ} {z:ℚ} (base:Core48 x z):Plain53 x z:=by
 obtain ⟨row,hz,short39,tight42,cor,op1,op2,op3⟩:=base
 unfold evenObjective47 at op1
 unfold leadingObjective at op2
 unfold directObjective at op3
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 unfold wall1Correction qDegree uDegree yDegree at cor
 refine ⟨hz,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,by linarith only[p16],p17,odd,s,short39,tight42,cor,op3,op2,op1,?_,?_,?_,?_⟩
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p13,p15,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p9,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p8,p9,p10,p13,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,c1,c2,c3]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p15,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,c1,c3,c2]
 ·rcases disj with cc|⟨c1,c2,c3⟩
  ·linarith only[p9,p10,p11,p13,p15,p16,odd,cc]
  unfold terminalSmall.Predicate33 at c1
  unfold terminalSmall.Predicate35 at c2
  linarith only[p12,p13,p16,p17,c1,c3,c2]
structure Density53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:11*x 10≤5533079+29*x 5+100*x 6
  more:(20320≤x 4+x 5)∨(15911≤x 6)∨(22832≤x 4+x 5+x 6)
structure Residual53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:20*z≤4736092+21*x 5+100*x 6
  more:(z≤236330)∨(244140000+250*z≤1000*x 1+1538*(x 4+x 5))
structure Geometric53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9697*z+28232*x 17+100000*x 19≤2959729721+8121*x 1+14851*x 5+85201*x 6+15698*x 8+9411*x 12+7149*x 14+30224*x 15+11320*x 18
  more:(4194303+8*x 6≤3*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+13*(x 1+x 4+x 5))∨(80231≤2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5)∨(-1≤2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5))
structure Weighted53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:695135*x 5+78708*x 9+289753*x 10+86408*x 12≤196896974148+1000000*x 6
  q1:1191*z+24*x 8+852*x 10+568*x 11≤968312522+10000*x 6+568*x 13
  more:Density53 x z∨Residual53 x z
structure Exposure53 (x:ℕ→ℚ) (z:ℚ):Prop where
  q0:9566*z+11810*x 5+2141*x 10+27117*x 17+60657*x 19≤11653410685+100000*x 6+4520*x 12+11715*x 15+10110*x 18
  q1:1203*x 1+100000*x 4+60458*x 5+14811*x 10+8995*x 11+1507*x 12+18725*x 17+22470*x 19≤17513145128+88945*x 6+8995*x 13+3745*x 18
  q2:119128*z+48927*x 10+214656*x 17+693400*x 19≤96821645994+1000000*x 6+82963*x 8+28741*x 12+196968*x 15+84808*x 18
  more:Weighted53 x z∨Geometric53 x z
end
end
section
structure Tight71 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19000
 den:205200≤z
 area:x 4+x 5+x 6≤22832
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤96800+z
 width:2*x 1+4*(x 4+x 5)<3*z+2400
 range:x 1+3*(x 4+x 5)≤342400
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4304000+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤134500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
structure Fits60 (x:ℕ→ℚ) (z:ℚ):Prop where
 low:x 4+x 5≤19000
 high:x 6≤19800
 den:202750≤z
 area:x 4+x 5+x 6≤23300
 size:4*x 1+5*(x 4+x 5)≤1048577+z
 gap:x 1+(x 4+x 5)≤99500+z
 width:2*x 1+4*(x 4+x 5)<3*z+3750
 range:x 1+3*(x 4+x 5)≤343800
 spread:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4319500+8*x 6
 volume:2*x 14+3*(x 15-2*x 19)+2*x 4+2*x 5≤134500
 variation:2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<4*x 6+x 6/2
 close67:4*(x 8-z)+6*(x 15-2*x 19)+8*x 14+8*(x 4+x 5)+12*(x 1+x 4+x 5)≤4194303+8*x 6 ∨
  8*(x 1+x 4+x 5)+6*(x 8-z)+6*(x 4+x 5)+6*x 14+8*(x 15-2*x 19)≤3145727+6*x 6
theorem Tight71.relax {x:ℕ→ℚ} {z:ℚ} (p:Tight71 x z) (h:0≤x 6) : Fits60 x z :=
 ⟨p.low,p.high.trans (by norm_num),le_trans (by norm_num) p.den,p.area.trans (by norm_num),p.size,p.gap.trans (by linarith only),p.width.trans_le (by linarith only),p.range.trans (by norm_num),p.spread.trans (by linarith only),
  p.volume,p.variation.trans_le (le_add_of_nonneg_right (by positivity)),p.close67⟩
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitFits60

section UnitStableGuard63
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
structure StableGuard63 (x:ℕ→ℚ) (z:ℚ):Prop where
 short41b:1000*x 1+1280*(2*x 4+x 5)≤313926000+1210*x 6
 short63:1000*x 1+1268*(2*x 4+x 5)≤314308000+1186*x 6
 cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<280606000000
 cross13:1000000*x 1+2409906*x 4+1204858*x 5-1123419*x 6-78860*z<289957000000
 cross15:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<287229000000
 cross18:1000000*x 1+2378381*x 4+1189100*x 5-1098466*x 6-78933*z<289865000000
 crossCubic:620832000<2388*(x 4+x 5)+2796*z ∨
  1000000*x 1+2221727*x 4+1110712*x 5-1106960*x 6-110208*z<280277000000
 crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<283732000000
 cross22:1000000*x 1+2355321*x 4+1177491*x 5-1093916*x 6-82106*z<288639000000
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStableGuard63



section UnitEvenSmall1663
set_option maxHeartbeats 14500000
set_option maxRecDepth 5400
namespace AstraLog6430
open ProximityPrize.SubmissionBinaryLower
variable {P i b v kd r e w a G c:ℤ}

theorem evenLow16_70 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  11038*v-11472*i-0*b≤4829*kd+4204*r-5454*w-3354*e+967*(a-a%2)+1875*c+4038*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  have u20 : 0≤ (if 0<G then e else 0) := by clear * - en;split <;>omega
  by_contra! bad64
  have bad : 0≤ -1-((11472)*i+(0)*(-b)+(11038)*(-v)+(4829)*kd+(4204)*r+(3354)*(-e)+(5454)*(-w)+(967)*(2*(a/2))+(1875)*c+(4038)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 0 bad hh0 hh1 u0 u11 u15.2 u17 u18 u19 u2 u20 u9
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 bad hh1 hh2 hh3 u11 u17 u18 u2 u20 u3 u9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 1 bad hh0 hh3 u11 u15.2 u17 u18 u2 u20 u3 u6 u9
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 2 bad hh0 hh2 u0 u11 u15.2 u17 u18 u2 u20 u6 u9
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 0 bad hh0 u0 u11 u13 u15.1 u16.2 u19 u2 u20 u4 u6 u9
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u19 : 0≤ (if 0<G then e else 0)-e ∧ 0≤ -((if 0<G then e else 0)-e) := by clear * - ge en;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((11472)*i+(0)*(-b)+(11038)*(-v)+(4829)*kd+(4204)*r+(3354)*(-e)+(5454)*(-w)+(967)*(2*(a/2))+(1875)*c+(4038)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge r (11) with hh0|hh0
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 hh0 u10 u20.1 u21 u23.1 u3 u4
  ·rcases lt_or_ge ((kd-r+w)/8) (4) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·rcases lt_or_ge kd (14) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh4|hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 3 hh2 hh4 u10 u14.2 u15.2 u2 u20.1 u23.1 u3 u4 u6 u9
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 3 hh0 hh2 hh3 hh4 hh5 u14.2 u15.1 u22 u23.2
       ·rcases lt_or_ge kd (13) with hh6|hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 hh0 hh2 hh4 hh6 u14.2 u15.1 u22 u23.2 u3 u4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 0 bad hh0 hh1 hh2 hh5 hh6 u11 u14.2 u15.2 u16.2 u19.1 u20.2 u23.2 u4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 1 bad hh1 hh2 hh3 u0 u11 u13 u14.2 u15.2 u17 u19.1 u20.1 u23.1 u6
    ·rcases lt_or_ge (a/2) (1) with hh3|hh3
     ·rcases lt_or_ge kd (15) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh5|hh5
       ·rcases lt_or_ge r (14) with hh6|hh6
        ·rcases lt_or_ge r (13) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 hh5 hh7 u10 u15.2 u2 u20.1 u23.1 u3 u4 u9
         ·rcases lt_or_ge ((r-e)/2) (7) with hh8|hh8
          ·rcases lt_or_ge kd (10) with hh9|hh9
           ·rcases lt_or_ge i (1) with hh10|hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 4 hh10 hh6 hh9 u10 u2 u20.1 u23.1 u3 u9
            ·rcases lt_or_ge kd (9) with hh11|hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 4 bad hh11 hh7 hh8 u11 u14.2 u17 u19.1 u2 u3 u4 u9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 0 bad hh10 hh11 hh3 hh7 hh8 u11 u14.2 u16.2 u19.1 u20.2 u23.2 u4
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 2 bad hh5 hh6 hh8 hh9 u0 u11 u13 u14.2 u15.2 u17 u19.1 u20.1 u23.1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 hh6 hh8 u14.1 u5
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 1 bad hh3 hh5 hh6 u0 u11 u15.2 u16.2 u19.1 u2 u20.2 u23.2 u5 u9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 hh2 hh3 hh4 hh5 u14.1 u15.1 u16.2 u20.2 u23.2 u5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 2 bad hh1 hh3 hh4 u0 u11 u15.2 u16.2 u19.1 u20.2 u21 u23.2 u5
     ·rcases lt_or_ge w (23) with hh4|hh4
      ·rcases lt_or_ge kd (14) with hh5|hh5
       ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh6|hh6
        ·rcases lt_or_ge r (14) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 1 hh3 hh6 hh7 u15.2 u16.1 u2 u20.1 u23.1 u3 u4 u9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 5 bad hh3 hh6 hh7 u0 u11 u15.2 u19.1 u2 u3 u5 u9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 hh2 hh4 hh5 hh6 u14.1 u15.1 u5
       ·rcases u12 with u12|u12
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 6 bad hh2 hh3 hh4 hh5 u0 u11 u12 u14.1 u19.1 u5
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 hh3 u12.2 u16.1
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·rcases lt_or_ge r (13) with hh6|hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 hh4 hh5 hh6 u22 u23.2 u5
        ·rcases lt_or_ge (a/2) (2) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 hh4 hh6 hh7 u16.2 u20.2 u23.2
         ·rcases lt_or_ge ((r-e)/2) (7) with hh8|hh8
          ·rcases lt_or_ge w (24) with hh9|hh9
           ·rcases u12 with u12|u12
            ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh11|hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 3 hh11 hh4 hh5 hh8 u14.2 u15.2 u2 u3 u6 u9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 1 bad hh11 hh6 hh7 hh8 hh9 u0 u11 u12 u14.2 u15.1 u19.1
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hh7 u12.2 u16.1
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 hh5 hh8 hh9 u14.2 u22 u23.2 u6
          ·rcases lt_or_ge (a/2) (3) with hh9|hh9
           ·rcases u12 with u12|u12
            ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh11|hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 2 hh11 hh4 hh5 hh9 u15.2 u16.2 u2 u20.2 u23.2 u3 u9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 3 bad hh11 hh8 hh9 u0 u11 u12 u14.1 u15.1 u16.2 u19.1 u20.2 u23.2 u5
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 hh7 u12.2 u16.1
           ·rcases lt_or_ge kd (14) with hh10|hh10
            ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh11|hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 7 bad hh11 hh4 hh5 hh9 u11 u15.2 u19.1 u2 u3 u5 u9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 5 hh10 hh11 hh5 hh8 u14.1 u15.1 u22 u23.2 u5
            ·rcases u12 with u12|u12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 3 bad hh1 hh10 hh9 u0 u11 u12 u15.2 u16.2 u19.1 u20.2 u23.2 u5
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 hh9 u12.2 u16.1
       ·rcases lt_or_ge kd (13) with hh6|hh6
        ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 4 bad hh4 hh7 u11 u15.2 u16.2 u19.1 u2 u20.2 u23.2 u3 u4 u5 u9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 4 hh2 hh6 hh7 u14.1 u15.1 u22 u23.2 u3 u4 u5
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 5 bad hh1 hh3 hh5 hh6 u11 u15.2 u16.2 u19.1 u20.2 u23.2 u4 u5
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 6 bad hh1 u0 u11 u15.1 u16.2 u19.1 u20.2 u21 u22 u23.2 u4 u5
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 ζ we wp)
 have hy':y≥a-i+4*v:=by unfold y;exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 ζ we wu)
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤14487*y-12435*a-5802*(a%2)+4104*e+25371*i+14487*b-8280*v+14487*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u13 : 0≤ y-e-2*((y-e)/2) ∧ 0≤ -(y-e-2*((y-e)/2)) := by clear * - py;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((14487)*y+(-12435)*a+(-5802)*(a-2*(a/2))+(4104)*e+(25371)*i+(14487)*b+(-8280)*v+(14487)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((y-e)/2) (1) with hh0|hh0
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 5 bad hh0 u0 u12 u13.2 u16 u2 u3 u5 u7
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 6 bad hh0 u0 u11 u12 u13.1 u15.2 u2 u5 u7
 unfold y d at pos
 exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 8 ζ we pos gc)

theorem evenHigh16_70 (p:P=16) (s:EvenSite47 P i b v kd r e w a G c):
  410*v-365*i-70*b≤176*kd+163*r-189*w-287*e+13*(a-a%2)+39*c+0*(if 0<G then e else 0):=by
 subst P
 rcases s with ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,hw|⟨we,wu,wp,gr⟩⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u8 : 0≤ kd+i := by clear * - kn;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u18 : 0≤ r-e := by clear * - en eu rn er;omega
  have u19 : 0≤ r+i-w := by clear * - hw;omega
  by_contra! bad64
  have bad : 0≤ -1-((365)*i+(-70)*(-b)+(410)*(-v)+(176)*kd+(163)*r+(287)*(-e)+(189)*(-w)+(13)*(2*(a/2))+(39)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge ((kd-r+w)/8) (1) with hh0|hh0
  ·rcases lt_or_ge r (1) with hh1|hh1
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 9 bad hh0 hh1 u11 u15.2 u17 u18 u19 u2 u9
   ·rcases lt_or_ge kd (1) with hh2|hh2
    ·rcases lt_or_ge i (1) with hh3|hh3
     ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh4|hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 10 bad hh4 u11 u15.2 u17 u18 u2 u6 u8 u9
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 hh1 hh2 hh3 hh4 u15.1 u2 u3 u9
     ·rcases lt_or_ge kd (0) with hh4|hh4
      ·rcases lt_or_ge ((kd-r+w)/8) (0) with hh5|hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 11 bad hh3 hh5 u11 u15.2 u17 u2 u4 u6 u8 u9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 hh1 hh4 hh5 u15.1 u2 u3 u4 u9
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 12 bad hh0 hh3 hh4 u11 u15.2 u17 u2 u4 u6 u9
    ·rcases lt_or_ge v (1) with hh3|hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 13 bad hh0 hh2 hh3 u0 u11 u15.2 u17 u2 u6 u9
     ·rcases lt_or_ge kd (2) with hh4|hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 3 bad hh3 hh4 u11 u17 u18 u2 u4 u6 u9
      ·rcases lt_or_ge ((r-e)/2) (1) with hh5|hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 7 bad hh0 hh4 hh5 u0 u11 u13 u14.2 u15.2 u16.2 u2 u4 u6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 2 bad hh0 hh3 hh5 u11 u14.1 u15.2 u17 u2 u6 u9
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 3 bad hh0 u0 u11 u13 u15.1 u16.2 u19 u2 u4 u6 u9
 rcases gr with ge|⟨gg,gc⟩
 ·have u0 : 0≤ i := by clear * - ii;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u9 : 0≤ 2*kd-w-4*v+3*i-b := by clear * - so;omega
  have u10 : 0≤ a := by clear * - an;omega
  have u11 : 0≤ c := by clear * - cn;omega
  have u12 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - av iv ii;omega
  have u13 : 0≤ a-v := by clear * - av iv ii an;omega
  have u14 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have u15 : 0≤ kd-r+w-8*((kd-r+w)/8) ∧ 0≤ -(kd-r+w-8*((kd-r+w)/8)) := by clear * - hm;omega
  have u16 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u17 : 0≤ 2*(a/2) := by clear * - an;omega
  have u20 : 0≤ w-2*G-a+r ∧ 0≤ -(w-2*G-a+r) := by clear * - we;omega
  have u21 : 0≤ 2*r+i-4*v-w := by clear * - wu;omega
  have u22 : 0≤ 4*G+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  have u23 : 0≤ G-16 ∧ 0≤ -(G-16) := by clear * - ge;omega
  by_contra! bad64
  have bad : 0≤ -1-((365)*i+(-70)*(-b)+(410)*(-v)+(176)*kd+(163)*r+(287)*(-e)+(189)*(-w)+(13)*(2*(a/2))+(39)*c+(0)*(if 0<G then e else 0)) := by clear * - bad64;omega
  rcases lt_or_ge w (19) with hh0|hh0
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 4 bad hh0 u0 u10 u11 u13 u17 u2 u20.1 u23.1 u6 u9
  ·rcases lt_or_ge w (21) with hh1|hh1
   ·rcases lt_or_ge ((r-e)/2) (6) with hh2|hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 hh1 hh2 u10 u14.2 u20.1 u23.1 u6
    ·rcases lt_or_ge ((kd-r+w)/8) (2) with hh3|hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 14 bad hh0 hh3 u11 u15.2 u17 u2 u3 u4 u6 u9
     ·rcases lt_or_ge kd (10) with hh4|hh4
      ·rcases lt_or_ge i (1) with hh5|hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 hh0 hh4 hh5 u2 u3 u9
       ·rcases lt_or_ge kd (9) with hh6|hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 5 bad hh2 hh3 hh6 u11 u14.1 u15.1 u17 u2 u3 u4 u9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 15 bad hh1 hh2 hh5 hh6 u11 u14.1 u17 u2 u4 u6
      ·rcases lt_or_ge ((r-e)/2) (7) with hh5|hh5
       ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh6|hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 4 bad hh4 hh5 hh6 u0 u11 u13 u14.2 u15.2 u17 u2 u20.1 u23.1 u6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 8 bad hh1 hh2 hh6 u0 u11 u13 u14.1 u15.1 u16.2 u2 u21 u4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 9 bad hh1 hh5 u0 u11 u14.1 u16.2 u2 u20.2 u23.2 u4 u6 u9
   ·rcases lt_or_ge ((kd-r+w)/8) (3) with hh2|hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 10 bad hh1 hh2 u11 u15.2 u16.2 u2 u20.2 u23.2 u3 u4 u6 u9
    ·rcases lt_or_ge r (11) with hh3|hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 hh3 u10 u20.1 u21 u23.1 u3 u4
     ·rcases lt_or_ge a (1) with hh4|hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 11 bad hh2 hh3 hh4 u0 u11 u13 u15.1 u17 u2 u20.2 u23.2 u6
      ·rcases lt_or_ge w (22) with hh5|hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 12 bad hh2 hh4 hh5 u0 u11 u15.1 u17 u2 u20.1 u21 u23.1 u6
       ·rcases lt_or_ge ((r-e)/2) (6) with hh6|hh6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 hh5 hh6 hh7 u14.2 u22 u23.2 u6
         ·rcases lt_or_ge w (23) with hh8|hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 16 bad hh2 hh3 hh7 hh8 u11 u15.1 u17 u2 u4 u6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 2 hh6 hh8 u14.2 u22 u23.2 u3 u4 u6
        ·rcases lt_or_ge (a/2) (1) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 3 hh5 hh6 hh7 u14.1 u16.2 u20.2 u23.2 u5
         ·rcases lt_or_ge a (3) with hh8|hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 5 bad hh2 hh6 hh7 hh8 u0 u11 u14.1 u15.1 u2 u20.2 u21 u23.2 u5
          ·rcases u12 with u12|u12
           ·rcases lt_or_ge w (23) with hh10|hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 6 bad hh10 hh2 hh6 hh7 hh8 u0 u11 u12 u14.1 u15.1 u2 u20.1 u23.1
            ·rcases lt_or_ge i (1) with hh11|hh11
             ·rcases lt_or_ge r (13) with hh12|hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 7 hh10 hh11 hh12 hh8 u20.1 u22 u5
              ·rcases lt_or_ge (a/2) (2) with hh13|hh13
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 hh10 hh12 hh13 u16.2 u20.2 u23.2
               ·rcases lt_or_ge kd (14) with hh14|hh14
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 4 hh11 hh12 hh14 hh2 u15.1 u22 u23.2 u5
                ·rcases lt_or_ge w (24) with hh15|hh15
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 4 bad hh12 hh13 hh14 hh15 u0 u11 u12 u2 u6
                 ·rcases lt_or_ge ((r-e)/2) (7) with hh16|hh16
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 8 hh11 hh15 hh16 u14.2 u22 u23.2 u6
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk13 7 bad hh16 hh2 u0 u11 u12 u14.1 u15.1 u16.2 u2 u20.2 u22 u23.2 u6
             ·rcases lt_or_ge kd (13) with hh12|hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 7 hh12 hh2 hh6 u14.1 u15.1 u22 u23.2 u3 u4 u5
              ·rcases lt_or_ge w (25) with hh13|hh13
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk12 13 bad hh11 hh12 hh13 hh6 u11 u12 u14.1 u16.2 u2 u20.2 u23.2 u6
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk11 6 bad hh11 hh12 hh13 u11 u12 u16.2 u2 u20.2 u22 u23.2 u6
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 hh8 u12.2
 rw[if_pos (show 0<G by omega)]
 let y:=3*r-2*G
 let d:=2*kd-w+3*i-b-4*v
 have hy:3*y≥5*a+2*e-5*i-2:=by unfold y;exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 ζ we wp)
 have hy':y≥a-i+4*v:=by unfold y;exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 ζ we wu)
 have py:(y-e)%2=0:=by unfold y;omega
 have dn:0≤d:=by unfold d;omega
 have side:y= -1→i=1→e=1→a=0→b=0→1≤d:=by
  intro ey hi he ha hb
  have ww:w=2*r+1:=by unfold y at ey;linarith only[ey,we,ha]
  have kd0:kd-r+1≠0:=by clear * - ww hm er he;omega
  unfold d at dn ⊢
  clear * - ww kd0 dn iv vn hi hb
  omega
 have rel:(3*d+9*a-5*y-9*i+3*b+12*v)%16=0:=by
  unfold d y
  have id:3*(2*kd-w+3*i-b-4*v)+9*a-5*(3*r-2*G)-9*i+3*b+12*v=
     6*(kd-r+w)-8*G:=by linarith only[we]
  rw[id]
  clear * - hm hg
  omega
 have pos:0≤528*y-528*a-78*(a%2)-1722*e+606*i+948*b-348*v+528*d:=by
  clear * - hy hy' py rel dn side ii bi bn eu en an av v iv vn
  clear_value y d
  have u0 : 0≤ i := by clear * - ii;omega
  have u1 : 0≤ i-b := by clear * - bi;omega
  have u2 : 0≤ b := by clear * - bn;omega
  have u3 : 0≤ v := by clear * - vn;omega
  have u4 : 0≤ 1-i-v := by clear * - iv;omega
  have u5 : 0≤ e := by clear * - en;omega
  have u6 : 0≤ 1-e := by clear * - eu;omega
  have u7 : 0≤ d := by clear * - dn;omega
  have u8 : 0≤ a := by clear * - an;omega
  have u9 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - iv ii av;omega
  have u10 : 0≤ a-v := by clear * - an iv ii av;omega
  have u11 : 0≤ 3*y-5*a-2*e+5*i+2 := by clear * - hy;omega
  have u12 : 0≤ y-a+i-4*v := by clear * - hy';omega
  have u13 : 0≤ y-e-2*((y-e)/2) ∧ 0≤ -(y-e-2*((y-e)/2)) := by clear * - py;omega
  have u14 : 0≤ 3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16) ∧ 0≤ -(3*d+9*a-5*y-9*i+3*b+12*v-16*((3*d+9*a-5*y-9*i+3*b+12*v)/16)) := by clear * - rel;omega
  have u15 : 0≤ a-2*(a/2) ∧ 0≤ 1-a+2*(a/2) := by omega
  have u16 : 0≤ 2*(a/2) := by clear * - an;omega
  by_contra! bad64
  have bad : 0≤ -1-((528)*y+(-528)*a+(-78)*(a-2*(a/2))+(-1722)*e+(606)*i+(948)*b+(-348)*v+(528)*d) := by clear * - bad64;omega
  rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (-1) with hh0|hh0
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 8 bad hh0 u14.2 u16 u2 u3 u4 u6 u7 u8
  ·rcases lt_or_ge y (2) with hh1|hh1
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh3|hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 5 hh1 hh3 u14.2 u2 u3 u4 u7 u8
     ·rcases lt_or_ge e (1) with hh4|hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 9 bad hh2 hh4 u12 u13.2 u16 u2 u3 u7
      ·rcases lt_or_ge ((y-e)/2) (0) with hh5|hh5
       ·rcases lt_or_ge d (2) with hh6|hh6
        ·rcases lt_or_ge b (1) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 10 hh3 hh5 hh6 hh7 u12 u13.2 u14.1 u3 u6
         ·rcases lt_or_ge d (1) with hh8|hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 11 hh3 hh5 hh8 u1 u12 u13.2 u14.1 u3 u4 u6
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh9|hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 12 hh5 hh7 hh8 hh9 u13.2 u14.2 u3 u4 u6 u8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 5 bad hh5 hh6 hh9 u1 u11 u12 u13.2 u14.1 u15.2 u4
        ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 13 hh5 hh6 hh7 u13.2 u14.2 u2 u3 u4 u6 u8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 6 bad hh5 hh7 u11 u12 u13.2 u14.1 u16 u2 u6
       ·rcases lt_or_ge a (1) with hh6|hh6
        ·rcases lt_or_ge d (2) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 14 hh3 hh4 hh5 hh6 hh7 u0 u1 u10 u13.1 u14.1
         ·rcases lt_or_ge i (1) with hh8|hh8
          ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh9|hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 6 hh1 hh7 hh8 hh9 u14.2 u2 u3 u8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 15 bad hh6 hh9 u0 u11 u12 u14.1 u16 u2 u6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 7 bad hh3 hh5 hh6 hh8 u10 u13.1 u14.1 u16 u2 u6
        ·rcases lt_or_ge i (1) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 hh1 hh4 hh6 hh7 u11
         ·rcases lt_or_ge a (2) with hh8|hh8
          ·rcases lt_or_ge d (2) with hh9|hh9
           ·rcases lt_or_ge b (1) with hh10|hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 16 hh10 hh3 hh4 hh5 hh7 hh8 hh9 u13.1 u14.1 u4
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 8 bad hh10 hh3 hh5 hh7 hh8 u13.1 u14.1 u15.2 u4 u6
           ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh10|hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 7 hh1 hh10 hh6 hh9 u14.2 u2 u3 u4
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 17 bad hh10 hh7 hh8 u11 u12 u14.1 u15.2 u2 u6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 hh1 hh4 hh8 u11 u3 u4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 hh1 hh2 u13.1 u5
   ·rcases lt_or_ge ((y-e)/2) (1) with hh2|hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 hh1 hh2 u13.2 u6
    ·rcases lt_or_ge e (1) with hh3|hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 6 bad hh1 hh3 u0 u11 u12 u15.2 u2 u7
     ·rcases lt_or_ge i (1) with hh4|hh4
      ·rcases lt_or_ge y (4) with hh5|hh5
       ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh6|hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 8 hh4 hh5 hh6 u14.2 u2 u3 u7 u8
        ·rcases lt_or_ge a (2) with hh7|hh7
         ·rcases lt_or_ge v (1) with hh8|hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 9 bad hh2 hh6 hh7 hh8 u0 u13.1 u14.1 u15.2 u2 u6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 1 hh4 hh5 hh8 u10 u12
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 hh3 hh4 hh5 hh7 u11
       ·rcases lt_or_ge ((y-e)/2) (2) with hh6|hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 hh5 hh6 u13.2 u6
        ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 10 bad hh6 hh7 u0 u13.1 u14.2 u15.2 u2 u3 u6 u7
         ·rcases lt_or_ge (a/2) (1) with hh8|hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 11 bad hh6 hh7 hh8 u0 u12 u13.1 u14.1 u15.2 u2 u6
          ·rcases lt_or_ge a (3) with hh9|hh9
           ·rcases u9 with u9|u9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 12 bad hh6 hh7 hh8 hh9 u0 u13.1 u14.1 u2 u6 u9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 hh8 u15.1 u9.2
           ·rcases lt_or_ge y (6) with hh11|hh11
            ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 9 hh11 hh12 hh4 hh9 u14.2 u2 u3 u7
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 18 bad hh11 hh12 u0 u11 u12 u14.1 u15.2 u2 u6
            ·rcases u9 with u9|u9
             ·rcases lt_or_ge ((y-e)/2) (3) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 hh11 hh13 u13.2 u6
              ·rcases lt_or_ge (a/2) (2) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 13 bad hh13 hh14 hh7 u0 u13.1 u14.1 u15.2 u2 u6 u9
               ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh15|hh15
                ·rcases lt_or_ge y (8) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 7 hh14 hh15 hh16 hh4 u14.2 u15.1 u2 u3 u7
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 19 bad hh14 hh15 hh16 u14.2 u2 u3 u6 u7
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 14 bad hh13 hh14 hh15 u11 u13.1 u14.1 u2 u6 u9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 hh9 u9.2
      ·rcases lt_or_ge a (1) with hh5|hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 15 bad hh0 hh2 hh4 hh5 u10 u13.1 u14.1 u16 u2 u6
       ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (0) with hh6|hh6
        ·rcases lt_or_ge y (4) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 10 hh5 hh6 hh7 u14.2 u2 u3 u4 u7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 20 bad hh4 hh6 hh7 u14.2 u15.2 u2 u3 u6 u7
        ·rcases lt_or_ge a (3) with hh7|hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 16 bad hh2 hh4 hh6 hh7 u13.1 u14.1 u15.2 u2 u4 u6
         ·rcases lt_or_ge y (4) with hh8|hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 4 hh3 hh7 hh8 u11 u3 u4
          ·rcases lt_or_ge ((y-e)/2) (2) with hh9|hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 hh8 hh9 u13.2 u6
           ·rcases lt_or_ge (a/2) (2) with hh10|hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 17 bad hh10 hh4 hh6 hh9 u13.1 u14.1 u15.2 u2 u4 u6
            ·rcases lt_or_ge y (6) with hh11|hh11
             ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh12|hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 8 hh10 hh11 hh12 u14.2 u15.1 u2 u3 u4 u7
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 18 bad hh10 hh12 hh4 hh9 u11 u13.1 u14.1 u2 u4 u6
             ·rcases lt_or_ge ((y-e)/2) (3) with hh12|hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 hh11 hh12 u13.2 u6
              ·rcases lt_or_ge a (5) with hh13|hh13
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 19 bad hh10 hh12 hh13 hh4 hh6 u13.1 u14.1 u2 u4 u6
               ·rcases lt_or_ge ((3*d+9*a-5*y-9*i+3*b+12*v)/16) (1) with hh14|hh14
                ·rcases lt_or_ge y (8) with hh15|hh15
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 11 hh13 hh14 hh15 u14.2 u2 u3 u4 u7
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 21 bad hh14 hh15 hh4 u14.2 u15.2 u2 u3 u6 u7
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 22 bad hh13 hh14 hh4 u11 u14.1 u15.2 u2 u4 u6
 unfold y d at pos
 exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 17 ζ we pos gc)


end AstraLog6430
end UnitEvenSmall1663
