import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 2 (.v 1))))
private noncomputable def _fqr3:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 4 (.v 2))))
private noncomputable def _fqr6:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def _fqr7:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 4 (.v 1)))
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 12))
private noncomputable def _fqr10:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 0))) (.k 16))
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))) (.v 5)) (.mul 4 (.v 6))))
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 0)) (.v 4)) (.v 3))
private noncomputable def _fqr14:FQ.R:=.lt (.v 6) (.neg (.k 1))
private noncomputable def _fqr15:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def _fqr17:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 4 (.v 3))))
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 4) (.v 1)) (.v 5)) (.mul 2 (.v 2))) (.v 6)) (.mul 4 (.v 7))))
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr22:FQ.R:=.lt (.v 7) (.neg (.k 1))
private noncomputable def _fqr23:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def _fqr24:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.sub (.k 7) (.v 0))
private noncomputable def _fqr26:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr27:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def _fqr28:FQ.R:=.lt (.v 1) (.k 5)
private noncomputable def _fqr29:FQ.R:=.le (.k 5) (.v 1)
private noncomputable def _fqr30:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def _fqr31:FQ.R:=.lt (.v 6) (.neg (.k 4))
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 6494277)))
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.add (.v 3) (.k 1))
private noncomputable def _fqr35:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 2)) (.k 4))
private noncomputable def _fqr36:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def _fqr37:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 4 (.v 9))))
private noncomputable def _fqr38:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 8))
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr40:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr41:FQ.R:=.lt (.v 9) (.k 4)
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 16))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 4 (.v 9)))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr46:FQ.R:=.le (.k 4) (.v 9)
private noncomputable def _fqr47:FQ.R:=.lt (.v 1) (.k 6)
private noncomputable def _fqr48:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def _fqr49:FQ.R:=.le (.k 6) (.v 1)
private noncomputable def _fqr50:FQ.R:=.lt (.v 2) (.k 17)
private noncomputable def _fqr51:FQ.R:=.le (.k 17) (.v 2)
private noncomputable def _fqr52:FQ.R:=.lt (.v 1) (.k 7)
private noncomputable def _fqr53:FQ.R:=.le (.k 7) (.v 1)
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 11)))
private noncomputable def _fqr55:FQ.R:=.le (.k 3) (.v 9)
private noncomputable def _fqr56:FQ.R:=.le (.neg (.k 4)) (.v 11)
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 2))
private noncomputable def _fqr58:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr60:FQ.R:=.le (.k 0) (.neg (.sub (.v 10) (.mul 2 (.v 11))))
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 12)))
private noncomputable def _fqr62:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def _fqr63:FQ.R:=.le (.neg (.k 1)) (.v 12)
private noncomputable def _fqr64:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def _fqr65:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def _fqr66:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 13))
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 20))
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 9)))
private noncomputable def _fqr69:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 4 (.v 10)))
private noncomputable def _fqr70:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def _fqr71:FQ.R:=.lt (.v 9) (.k 0)
private noncomputable def _fqr72:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def _fqr73:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 9))))
private noncomputable def _fqr74:FQ.R:=.lt (.v 9) (.neg (.k 2))
private noncomputable def _fqr75:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 10))))
private noncomputable def _fqr76:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr77:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def _fqr78:FQ.R:=.lt (.v 10) (.neg (.k 2))
private noncomputable def _fqr79:FQ.R:=.lt (.v 9) (.k 2)
private noncomputable def _fqr80:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.mul 4 (.v 1))))
private noncomputable def _fqr81:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr83:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr84:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def _fqr85:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 6))))
private noncomputable def _fqr86:FQ.R:=.le (.neg (.k 2)) (.v 4)
private noncomputable def _fqr87:FQ.R:=.lt (.v 6) (.k 0)
private noncomputable def _fqr88:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def _fqr89:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr90:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 9)))
private noncomputable def _fqr91:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul 2 (.v 11)))
private noncomputable def _fqr92:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr93:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def _fqr94:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def _fqr95:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 13))
private noncomputable def _fqr96:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def _fqr97:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 0))) (.mul 8 (.v 3))) (.k 12))
private noncomputable def _fqr98:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 0))) (.mul 8 (.v 3))) (.mul 4 (.v 5))) (.mul 4 (.v 2))) (.k 16))
private noncomputable def _fqr99:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 2) (.v 4)) (.v 0)) (.mul 2 (.v 3))) (.v 6)) (.mul 4 (.v 7))))
private noncomputable def _fqr100:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 2)) (.v 5)) (.v 4))
private noncomputable def _fqr101:FQ.R:=.le (.k 0) (.add (.v 2) (.k 1))
private noncomputable def _fqr102:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 4 (.v 4)))
private noncomputable def _fqr103:FQ.R:=.le (.k 0) (.neg (.sub (.v 5) (.mul 2 (.v 6))))
private noncomputable def _fqr104:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 7) (.v 8)) (.v 0)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 9)))
private noncomputable def _fqr105:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 7)) (.v 2)) (.v 8))
private noncomputable def _fqr106:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def _fqr107:FQ.R:=.le (.neg (.k 1)) (.v 9)
private noncomputable def _fqr108:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def _fqr109:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul 2 (.v 12)))
private noncomputable def _fqr110:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def _fqr111:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.k 4))
private noncomputable def _fqr112:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 4 (.v 2)))
private noncomputable def _fqr113:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def _fqr114:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def _fqr115:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.neg (.k 4))
private noncomputable def _fqr116:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def _fqr117:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def _fqr118:FQ.R:=.le (.neg (.k 1)) (.v 11)
private noncomputable def _fqr119:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 5))) (.v 0)) (.mul 4 (.v 6))))
private noncomputable def _fqr120:FQ.R:=.le (.neg (.k 4)) (.sub (.add (.add (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 5)))
private noncomputable def _fqr121:FQ.R:=.le (.neg (.k 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 4 (.v 10))))
private noncomputable def _fqr123:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 4))))
private noncomputable def _fqr124:FQ.R:=.lt (.v 4) (.neg (.k 9))
private noncomputable def _fqr125:FQ.R:=.lt (.v 2) (.k 13)
private noncomputable def _fqr126:FQ.R:=.le (.k 13) (.v 0)
private noncomputable def _fqr127:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def _fqr128:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 10)))
private noncomputable def _fqr129:FQ.R:=.le (.k 0) (.neg (.sub (.v 11) (.mul 2 (.v 12))))
private noncomputable def _fqr130:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr131:FQ.R:=.le (.neg (.k 9)) (.v 10)
private noncomputable def _fqr132:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def _fqr133:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def _fqr134:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr135:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr136:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr137:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def _fqr138:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 7))
private noncomputable def _fqr139:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.neg (.k 1))
private noncomputable def _fqr140:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def _fqr141:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 3136755)))
private noncomputable def _fqr142:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 9)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr143:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 4 (.v 3)))
private noncomputable def _fqr144:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 5)) (.v 0)) (.v 1))
private noncomputable def _fqr145:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def _fqr146:FQ.R:=.lt (.v 6) (.k 2)
private noncomputable def _fqr147:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 5)) (.mul 5 (.v 6))) (.mul 2 (.v 2)))
private noncomputable def _fqr148:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def _fqr149:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 5))))
private noncomputable def _fqr150:FQ.R:=.lt (.v 3) (.k 6)
private noncomputable def _fqr151:FQ.R:=.lt (.v 5) (.neg (.k 1))
private noncomputable def _fqr152:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def _fqr153:FQ.R:=.le (.k 6) (.v 0)
private noncomputable def _fqr154:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def _fqr155:FQ.R:=.lt (.v 6) (.k 5)
private noncomputable def _fqr156:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def _fqr157:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))) (.v 5)) (.mul 4 (.v 6))))
private noncomputable def _fqr158:FQ.R:=.le (.k 5) (.v 4)
private noncomputable def _fqr159:FQ.R:=.le (.k 4) (.v 3)
private noncomputable def _fqr160:FQ.R:=.lt (.v 6) (.k 7)
private noncomputable def _fqr161:FQ.R:=.lt (.v 9) (.k 5)
private noncomputable def _fqr162:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr163:FQ.R:=.le (.k 5) (.v 9)
private noncomputable def _fqr164:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr165:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))))
private noncomputable def _fqr166:FQ.R:=.lt (.v 4) (.neg (.k 2))
private noncomputable def _fqr167:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def _fqr168:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3)))
private noncomputable def _fqr169:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 3)))
private noncomputable def _fqr170:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 4) (.v 1)) (.v 5)) (.mul 2 (.v 0))) (.v 2)) (.mul 4 (.v 6))))
private noncomputable def _fqr171:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.v 7)) (.v 1)))
private noncomputable def _fqr172:FQ.R:=.lt (.v 7) (.k 3)
private noncomputable def _fqr173:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 4)) (.mul 5 (.v 5))) (.mul 2 (.v 0)))
private noncomputable def _fqr174:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 9)))
private noncomputable def _fqr175:FQ.R:=.le (.k 0) (.sub (.v 9) (.mul 2 (.v 10)))
private noncomputable def _fqr176:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.mul 4 (.v 11)))
private noncomputable def _fqr177:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr178:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def _fqr179:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 2 (.v 3))))
private noncomputable def _fqr180:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr181:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr182:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def _fqr183:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.k 3)
private noncomputable def _fqr184:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))))
private noncomputable def _fqr185:FQ.R:=.le (.k 3) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr186:FQ.R:=.lt (.v 4) (.k 2)
private noncomputable def _fqr187:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def _fqr188:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 10)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 11))
private noncomputable def _fqr189:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr190:FQ.R:=.lt (.v 10) (.k 4)
private noncomputable def _fqr191:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.mul 2 (.v 9)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 10)))
private noncomputable def _fqr192:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 11))
private noncomputable def _fqr193:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 0)
private noncomputable def _fqr194:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 4))) (.mul 2 (.v 3)))
private noncomputable def _fqr195:FQ.R:=.lt (.v 4) (.neg (.k 3))
private noncomputable def _fqr196:FQ.R:=.lt (.v 2) (.k 5)
private noncomputable def _fqr197:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr198:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr199:FQ.R:=.lt (.v 5) (.k 5)
private noncomputable def _fqr200:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def _fqr201:FQ.R:=.le (.k 3) (.v 10)
private noncomputable def _fqr202:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 1)
private noncomputable def _fqr203:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.mul 4 (.v 11))))
private noncomputable def _fqr204:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr205:FQ.R:=.lt (.v 11) (.k 4)
private noncomputable def _fqr206:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def _fqr207:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 1))) (.v 2)) (.k 11))
private noncomputable def _fqr208:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 2 (.v 4))))
private noncomputable def _fqr209:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.v 5)) (.mul 4 (.v 6)))
private noncomputable def _fqr210:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 2)) (.v 7)) (.v 0)))
private noncomputable def _fqr211:FQ.R:=.le (.k 4) (.v 6)
private noncomputable def _fqr212:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def _fqr213:FQ.R:=.lt (.v 4) (.k 5)
private noncomputable def _fqr214:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.v 1)) (.k 11))
private noncomputable def _fqr215:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def _fqr216:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.k 2)
private noncomputable def _fqr217:FQ.R:=.lt (.v 1) (.neg (.k 7))
private noncomputable def _fqr218:FQ.R:=.le (.k 2) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr219:FQ.R:=.le (.neg (.k 7)) (.v 1)
private noncomputable def _fqr220:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr221:FQ.R:=.le (.neg (.k 3)) (.v 1)
private noncomputable def _fqr222:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 12))
private noncomputable def _fqr223:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr224:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.mul 4 (.v 4))) (.mul 4 (.v 1))) (.k 12))
private noncomputable def _fqr225:FQ.R:=.lt (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.neg (.k 3))
private noncomputable def _fqr226:FQ.R:=.le (.k 0) (.neg (.sub (.v 1) (.mul 4 (.v 2))))
private noncomputable def _fqr227:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 2 (.v 4)))
private noncomputable def _fqr228:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 5)) (.v 0)) (.v 6)))
private noncomputable def _fqr229:FQ.R:=.lt (.sub (.add (.add (.v 5) (.v 6)) (.v 7)) (.mul 2 (.v 1))) (.neg (.k 3))
private noncomputable def _fqr230:FQ.R:=.le (.k 1) (.v 7)
private noncomputable def _fqr231:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def _fqr232:FQ.R:=.lt (.v 1) (.k 4)
private noncomputable def _fqr233:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 9))))
private noncomputable def _fqr234:FQ.R:=.le (.k 4) (.v 1)
private noncomputable def _fqr235:FQ.R:=.le (.k 4) (.v 10)
private noncomputable def _fqr236:FQ.R:=.le (.neg (.k 3)) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr237:FQ.R:=.lt (.v 4) (.neg (.k 1))
private noncomputable def _fqr238:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 9)))
private noncomputable def _fqr239:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 11)))
private noncomputable def _fqr240:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul 2 (.v 13)))
private noncomputable def _fqr241:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr242:FQ.R:=.le (.k 1) (.v 13)
private noncomputable def _fqr243:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 12)) (.mul 4 (.v 13))))
private noncomputable def _fqr244:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr245:FQ.R:=.lt (.v 13) (.k 1)
private noncomputable def _fqr246:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 0))
private noncomputable def _fqr247:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 0)))
private noncomputable def _fqr248:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 5) (.v 2)) (.v 6)) (.mul 2 (.v 0))) (.v 3)) (.mul 4 (.v 7))))
private noncomputable def _fqr249:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def _fqr250:FQ.R:=.le (.k 0) (.sub (.v 6) (.k 1))
private noncomputable def _fqr251:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.mul 4 (.v 12)))
private noncomputable def _fqr252:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def _fqr253:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def _fqr254:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 5))) (.mul 2 (.v 3)))
private noncomputable def _fqr255:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 2)))
private noncomputable def _fqr256:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 3) (.v 0)) (.v 4)) (.mul 2 (.v 5))) (.v 1)) (.mul 4 (.v 6))))
private noncomputable def _fqr257:FQ.R:=.lt (.v 5) (.k 6)
private noncomputable def _fqr258:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def _fqr259:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def _fqr260:FQ.R:=.lt (.v 5) (.k 4)
private noncomputable def _fqr261:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def _fqr262:FQ.R:=.le (.k 6) (.v 2)
private noncomputable def _fqr263:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 1))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.k 12))
private noncomputable def _fqr264:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 6) (.v 3)) (.mul 2 (.v 7))))
private noncomputable def _fqr265:FQ.R:=.le (.k 0) (.sub (.v 8) (.mul 2 (.v 9)))
private noncomputable def _fqr266:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))) (.v 8)) (.mul 4 (.v 10))))
private noncomputable def _fqr267:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 8)) (.v 3)) (.v 5)) (.v 2))
private noncomputable def _fqr268:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def _fqr269:FQ.R:=.lt (.v 10) (.k 0)
private noncomputable def _fqr270:FQ.R:=.lt (.v 11) (.k 3)
private noncomputable def _fqr271:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 2 (.v 9))))
private noncomputable def _fqr272:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 10)))
private noncomputable def _fqr273:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 11))))
private noncomputable def _fqr274:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def _fqr275:FQ.R:=.lt (.v 9) (.k 3)
private noncomputable def _fqr276:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr277:FQ.R:=.le (.k 0) (.add (.sub (.v 2) (.v 0)) (.k 4))
private noncomputable def _fqr278:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr279:FQ.R:=.le (.k 5) (.v 2)
private noncomputable def _fqr280:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 11))
private noncomputable def _fqr281:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 15))
private noncomputable def _fqr282:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.k 1))
private noncomputable def _fqr283:FQ.R:=.le (.k 0) (.neg (.sub (.v 3) (.mul 2 (.v 4))))
private noncomputable def _fqr284:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0))
private noncomputable def _fqr285:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 8))
private noncomputable def _fqr286:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 2 (.v 5)))
private noncomputable def _fqr287:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))) (.v 4)) (.mul 4 (.v 6))))
private noncomputable def _fqr288:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr289:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 0)) (.k 1))
private noncomputable def _fqr290:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.mul 2 (.v 10)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 11)))
private noncomputable def _fqr291:FQ.R:=.le (.k 0) (.add (.v 11) (.v 10))
private noncomputable def _fqr292:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 11)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 9))
private noncomputable def _fqr293:FQ.R:=.le (.k 0) (.sub (.sub (.mul 4 (.v 12)) (.v 9)) (.v 11))
private noncomputable def _fqr294:FQ.R:=.lt (.v 12) (.neg (.k 1))
private noncomputable def _fqr295:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.v 10)) (.mul 4 (.v 12)))
private noncomputable def _fqr296:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.mul 4 (.v 5)))
private noncomputable def _fqr297:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 6)) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))) (.v 4))
private noncomputable def _fqr298:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 5))
private noncomputable def _fqr299:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 4))
private noncomputable def _fqr300:FQ.R:=.le (.k 0) (.sub (.k 2) (.v 0))
private noncomputable def _fqr301:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 1))
private noncomputable def _fqr302:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 5))
private noncomputable def _fqr303:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 3))
private noncomputable def _fqr304:FQ.R:=.le (.k 0) (.sub (.v 7) (.k 1))
private noncomputable def _fqr305:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.mul 218210 (.v 9))) (.k 0)))
private noncomputable def _fqr306:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr307:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def _fqr308:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr309:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 10)))
private noncomputable def _fqr310:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 0))
private noncomputable def _fqr311:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def _fqr312:FQ.R:=.lt (.v 10) (.neg (.k 1))
private noncomputable def _fqr313:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 12))))
private noncomputable def _fqr314:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def _fqr315:FQ.R:=.le (.neg (.k 1)) (.v 10)
private noncomputable def _fqr316:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def _fqr317:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 0))) (.neg (.k 4)))
private noncomputable def _fqr318:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.neg (.k 4)))
private noncomputable def _fqr319:FQ.R:=.lt (.v 12) (.neg (.k 4))
private noncomputable def _fqr320:FQ.R:=.le (.neg (.k 4)) (.v 12)
private noncomputable def _fqr321:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 3))
private noncomputable def _fqr322:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 5))
private noncomputable def _fqr323:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 16))
private noncomputable def _fqr324:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.k 1)))
private noncomputable def _fqr325:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 4145881)))
private noncomputable def _fqr326:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 1) (.v 0)) (.v 6)) (.mul 2 (.v 2))) (.v 4)) (.mul 4 (.v 7))))
private noncomputable def _fqr327:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def _fqr328:FQ.R:=.lt (.v 9) (.neg (.k 8))
private noncomputable def _fqr329:FQ.R:=.le (.neg (.k 8)) (.v 10)
private noncomputable def _fqr330:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr331:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 0))) (.mul 8 (.v 3)))
private noncomputable def _fqr332:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def _fqr333:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 0)))
private noncomputable def _fqr334:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 3 (.v 4)))
private noncomputable def _fqr335:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.mul 4 (.v 10)))
private noncomputable def _fqr336:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 9)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr337:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.v 1)) (.mul 3 (.v 0)))
private noncomputable def _fqr338:FQ.R:=.lt (.v 2) (.neg (.k 2))
private noncomputable def _fqr339:FQ.R:=.lt (.v 1) (.k 9)
private noncomputable def _fqr340:FQ.R:=.le (.k 9) (.v 1)
private noncomputable def _fqr341:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def _fqr342:FQ.R:=.le (.k 9) (.v 4)
private noncomputable def _fqr343:FQ.R:=.le (.neg (.k 2)) (.v 1)
private noncomputable def _fqr344:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def _fqr345:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 10))))
private noncomputable def _fqr346:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def _fqr347:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 4))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def _fqr348:FQ.R:=.lt (.v 10) (.k 3)
private noncomputable def _fqr349:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 5 (.v 4))) (.mul 3 (.v 0))) (.mul 32 (.v 2)))
private noncomputable def _fqr350:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.v 3)) (.mul 3 (.v 2)))
private noncomputable def _fqr351:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 5))))
private noncomputable def _fqr352:FQ.R:=.lt (.v 5) (.neg (.k 3))
private noncomputable def _fqr353:FQ.R:=.lt (.v 3) (.k 13)
private noncomputable def _fqr354:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 3) (.v 4)) (.v 5)) (.mul 2 (.v 1))) (.mul 2 (.v 6)))
private noncomputable def _fqr355:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 7)) (.v 3)) (.v 0)) (.v 4))
private noncomputable def _fqr356:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr357:FQ.R:=.lt (.v 7) (.k 1)
private noncomputable def _fqr358:FQ.R:=.le (.neg (.k 9)) (.v 6)
private noncomputable def _fqr359:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.mul 4 (.v 4))) (.mul 4 (.v 1))) (.mul 4 (.v 0)))
private noncomputable def _fqr360:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 1)) (.v 4)) (.v 0))
private noncomputable def _fqr361:FQ.R:=.lt (.v 2) (.k 6)
private noncomputable def _fqr362:FQ.R:=.le (.k 13) (.v 3)
private noncomputable def _fqr363:FQ.R:=.le (.k 0) (.sub (.v 5) (.mul 2 (.v 6)))
private noncomputable def _fqr364:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr365:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 4)
private noncomputable def _fqr366:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.mul 4 (.v 13))))
private noncomputable def _fqr367:FQ.R:=.lt (.v 13) (.neg (.k 3))
private noncomputable def _fqr368:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 3) (.v 0)) (.v 4)) (.mul 2 (.v 1))) (.v 5)) (.mul 4 (.v 6)))
private noncomputable def _fqr369:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 7)) (.v 0))
private noncomputable def _fqr370:FQ.R:=.lt (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 1))) (.k 4)
private noncomputable def _fqr371:FQ.R:=.lt (.v 5) (.k 3)
private noncomputable def _fqr372:FQ.R:=.le (.neg (.k 3)) (.v 6)
private noncomputable def _fqr373:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 4 (.v 11))))
private noncomputable def _fqr374:FQ.R:=.le (.k 4) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr375:FQ.R:=.lt (.v 11) (.neg (.k 3))
private noncomputable def _fqr376:FQ.R:=.le (.neg (.k 3)) (.v 11)
private noncomputable def _fqr377:FQ.R:=.lt (.v 2) (.k 14)
private noncomputable def _fqr378:FQ.R:=.le (.k 14) (.v 0)
private noncomputable def _fqr379:FQ.R:=.le (.k 0) (.sub (.v 3) (.mul 4 (.v 5)))
private noncomputable def _fqr380:FQ.R:=.le (.k 0) (.neg (.sub (.v 6) (.mul 2 (.v 7))))
private noncomputable def _fqr381:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 1)) (.v 4)) (.v 0))
private noncomputable def _fqr382:FQ.R:=.le (.k 4) (.v 5)
private noncomputable def _fqr383:FQ.R:=.lt (.v 2) (.k 7)
private noncomputable def _fqr384:FQ.R:=.le (.k 5) (.v 10)
private noncomputable def _fqr385:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.neg (.k 6))
private noncomputable def _fqr386:FQ.R:=.le (.neg (.k 3)) (.v 4)
private noncomputable def _fqr387:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 4))) (.v 5)) (.mul 4 (.v 6))))
private noncomputable def _fqr388:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr389:FQ.R:=.le (.neg (.k 6)) (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def _fqr390:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.k 1)
private noncomputable def _fqr391:FQ.R:=.le (.neg (.k 6)) (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr392:FQ.R:=.le (.k 0) (.neg (.sub (.v 4) (.mul 2 (.v 5))))
private noncomputable def _fqr393:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 6) (.v 1)) (.v 7)) (.mul 2 (.v 2))) (.v 4)) (.mul 4 (.v 8)))
private noncomputable def _fqr394:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 6)) (.v 0)) (.v 1))
private noncomputable def _fqr395:FQ.R:=.lt (.sub (.add (.mul 8 (.v 6)) (.mul 20 (.v 7))) (.mul 8 (.v 2))) (.k 22)
private noncomputable def _fqr396:FQ.R:=.le (.neg (.k 1)) (.v 8)
private noncomputable def _fqr397:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 0))) (.mul 8 (.v 4))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.mul 4 (.v 2)))
private noncomputable def _fqr398:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 3) (.v 2)) (.v 0)) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 7))))
private noncomputable def _fqr399:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 3)) (.v 5)) (.v 2))
private noncomputable def _fqr400:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 0))) (.mul 2 (.v 4)))
private noncomputable def _fqr401:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def _fqr402:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 5))))
private noncomputable def _fqr403:FQ.R:=.le (.k 0) (.sub (.v 6) (.mul 2 (.v 7)))
private noncomputable def _fqr404:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 1)) (.v 4)) (.v 0)))
private noncomputable def _fqr405:FQ.R:=.lt (.v 4) (.k 4)
private noncomputable def _fqr406:FQ.R:=.lt (.v 3) (.k 5)
private noncomputable def _fqr407:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 7))))
private noncomputable def _fqr408:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def _fqr409:FQ.R:=.le (.neg (.k 1)) (.v 4)
private noncomputable def _fqr410:FQ.R:=.lt (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 22)
private noncomputable def _fqr411:FQ.R:=.le (.neg (.k 6)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr412:FQ.R:=.le (.k 22) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr413:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 6)
private noncomputable def _fqr414:FQ.R:=.lt (.v 7) (.k 2)
private noncomputable def _fqr415:FQ.R:=.le (.k 6) (.sub (.add (.mul 2 (.v 6)) (.mul 5 (.v 7))) (.mul 2 (.v 2)))
private noncomputable def _fqr416:FQ.R:=.le (.k 0) (.neg (.sub (.v 9) (.mul 2 (.v 10))))
private noncomputable def _fqr417:FQ.R:=.le (.k 6) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr418:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3)))
private noncomputable def _fqr419:FQ.R:=.lt (.v 4) (.k 0)
private noncomputable def _fqr420:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0)))
private noncomputable def _fqr421:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.v 0))) (.mul 2 (.v 5))))
private noncomputable def _fqr422:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.mul 4 (.v 1))) (.mul 4 (.v 4)))
private noncomputable def _fqr423:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5)))
private noncomputable def _fqr424:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 7))))
private noncomputable def _fqr425:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr426:FQ.R:=.le (.neg (.k 9)) (.v 5)
private noncomputable def _fqr427:FQ.R:=.lt (.v 7) (.neg (.k 4))
private noncomputable def _fqr428:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 4) (.v 1)) (.v 5)) (.mul 2 (.v 2))) (.v 6)) (.mul 4 (.v 7)))
private noncomputable def _fqr429:FQ.R:=.le (.neg (.k 4)) (.v 7)
private noncomputable def _fqr430:FQ.R:=.lt (.sub (.add (.mul 2 (.v 4)) (.mul 5 (.v 5))) (.mul 2 (.v 2))) (.k 4)
private noncomputable def _fqr431:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 1)) (.v 4)) (.v 0)))
private noncomputable def _fqr432:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.k 4)
private noncomputable def _fqr433:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def _fqr434:FQ.R:=.le (.k 1) (.v 8)
private noncomputable def _fqr435:FQ.R:=.lt (.v 10) (.neg (.k 8))
private noncomputable def _fqr436:FQ.R:=.le (.neg (.k 9)) (.v 9)
private noncomputable def _fqr437:FQ.R:=.le (.k 13) (.v 2)
private noncomputable def _fqr438:FQ.R:=.lt (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 16)
private noncomputable def _fqr439:FQ.R:=.le (.k 16) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr440:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def _fqr441:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.v 0))) (.v 5)) (.mul 4 (.v 6))))
private noncomputable def _fqr442:FQ.R:=.lt (.v 0) (.k 4)
private noncomputable def _fqr443:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 1))
private noncomputable def _fqr444:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 0))) (.mul 8 (.v 4))) (.mul 4 (.v 3))) (.mul 4 (.v 5)))
private noncomputable def _fqr445:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 3) (.v 2)) (.v 0)) (.mul 2 (.v 4))) (.v 6)) (.mul 4 (.v 8))))
private noncomputable def _fqr446:FQ.R:=.lt (.v 8) (.k 0)
private noncomputable def _fqr447:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.mul 4 (.v 13)))
private noncomputable def _fqr448:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr449:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.mul 4 (.v 3))) (.mul 4 (.v 5)))
private noncomputable def _fqr450:FQ.R:=.le (.k 0) (.neg (.sub (.add (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))) (.v 8)) (.mul 4 (.v 9))))
private noncomputable def _fqr451:FQ.R:=.le (.k 4) (.v 8)
private noncomputable def _fqr452:FQ.R:=.le (.k 4) (.v 11)
private noncomputable def _fqr453:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 5)) (.mul 4 (.v 6)))
private noncomputable def _fqr454:FQ.R:=.le (.k 4) (.v 0)
private noncomputable def _fqr455:FQ.R:=.le (.k 0) (.sub (.v 3) (.v 0))
private noncomputable def _fqr456:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.k 0)
private noncomputable def _fqr457:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr458:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.neg (.mul 147310 (.v 0)))) (.neg (.mul 13195 (.v 4)))) (.neg (.mul 1641698 (.v 2)))) (.mul 2052123 (.v 5))) (.k 6494277)) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr459:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 6494277))
private noncomputable def _fqr460:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.neg (.mul 147310 (.v 0)))) (.neg (.mul 13195 (.v 4)))) (.neg (.mul 1641698 (.v 2)))) (.mul 2052123 (.v 5))) (.k 3136755)) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr461:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 3136755))
private noncomputable def _fqr462:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.neg (.mul 147310 (.v 0)))) (.neg (.mul 13195 (.v 4)))) (.neg (.mul 1641698 (.v 2)))) (.mul 2052123 (.v 5))) (.neg (.k 4145881))) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr463:FQ.R:=.le (.k 4145881) (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8)))
private noncomputable def _fqr464:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.neg (.mul 147310 (.v 0)))) (.neg (.mul 13195 (.v 4)))) (.neg (.mul 1641698 (.v 2)))) (.mul 2052123 (.v 5))) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr465:FQ.R:=.le (.mul 953121 (.v 8)) (.add (.add (.add (.sub (.sub (.sub (.add (.mul 294624 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1790318 (.v 3))) (.mul 147310 (.v 0))) (.mul 13195 (.v 4))) (.mul 1641698 (.v 2))) (.mul 2052123 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7)))
private noncomputable def _fqr466:FQ.R:=.lt (.sub (.add (.add (.sub (.add (.add (.mul 4000000 (.v 0)) (.v 1)) (.v 2)) (.v 3)) (.v 4)) (.v 5)) (.v 6)) (.add (.add (.mul 3998649 (.k 262144)) (.k 10000000)) (.v 7))
private noncomputable def _fqr467:FQ.R:=.le (.v 8) (.sub (.v 0) (.k 2))
private noncomputable def _fqr468:FQ.R:=.le (.sub (.add (.add (.mul 8 (.v 9)) (.mul 20 (.v 10))) (.v 11)) (.mul 8 (.v 12))) (.sub (.mul 8 (.v 0)) (.k 24))
private noncomputable def _fqr469:FQ.R:=.eq (.v 13) (.v 11)
private noncomputable def _fqr470:FQ.R:=.le (.mul 8 (.v 12)) (.v 11)
private noncomputable def _fqr471:FQ.R:=.le (.mul 8 (.v 14)) (.add (.mul 8 (.v 12)) (.v 11))
private noncomputable def _fqr472:FQ.R:=.le (.add (.v 7) (.v 6)) (.add (.add (.add (.add (.add (.add (.add (.add (.mul 294624 (.sub (.add (.mul 8 (.v 9)) (.mul 20 (.v 10))) (.mul 8 (.add (.k 262144) (.v 12))))) (.mul 1790318 (.v 8))) (.mul (-147310) (.v 9))) (.mul (-13195) (.v 13))) (.mul (-1641698) (.add (.k 262144) (.v 12)))) (.mul 2052123 (.v 14))) (.mul 0 (.v 15))) (.sub (.add (.v 1) (.v 2)) (.v 3))) (.add (.v 4) (.v 5)))
private noncomputable def _fqr473:FQ.R:=.le (.add (.v 9) (.mul 4 (.v 10))) (.sub (.v 0) (.k 4))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr0,_fqr1],[1,1]⟩,⟨[_fqr1,_fqr0],[1,1]⟩,⟨[_fqr178,_fqr223],[1,1]⟩,⟨[_fqr27,_fqr25],[1,1]⟩,⟨[_fqr0,_fqr223],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr2,_fqr1,_fqr3],[1,1,2]⟩,⟨[_fqr0,_fqr8,_fqr6],[1,1,4]⟩,⟨[_fqr25,_fqr8,_fqr26],[1,1,4]⟩,⟨[_fqr2,_fqr27,_fqr28],[1,1,2]⟩,⟨[_fqr4,_fqr65,_fqr6],[1,1,2]⟩,⟨[_fqr27,_fqr80,_fqr81],[1,1,4]⟩,⟨[_fqr2,_fqr126,_fqr52],[1,1,2]⟩,⟨[_fqr80,_fqr153,_fqr15],[1,1,4]⟩,⟨[_fqr2,_fqr164,_fqr3],[1,1,2]⟩,⟨[_fqr2,_fqr200,_fqr81],[1,1,2]⟩,⟨[_fqr1,_fqr80,_fqr3],[1,1,4]⟩,⟨[_fqr246,_fqr8,_fqr6],[1,1,4]⟩,⟨[_fqr2,_fqr261,_fqr15],[1,1,2]⟩,⟨[_fqr8,_fqr246,_fqr6],[1,1,4]⟩,⟨[_fqr80,_fqr378,_fqr232],[1,1,4]⟩,⟨[_fqr80,_fqr223,_fqr3],[1,1,4]⟩,⟨[_fqr4,_fqr442,_fqr26],[1,1,2]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr6,_fqr7],[1,1,2,4]⟩,⟨[_fqr4,_fqr5,_fqr29,_fqr30],[1,1,2,4]⟩,⟨[_fqr111,_fqr112,_fqr113,_fqr114],[1,1,1,4]⟩,⟨[_fqr4,_fqr5,_fqr53,_fqr127],[1,1,2,4]⟩,⟨[_fqr138,_fqr139],[1,4]⟩,⟨[_fqr39,_fqr140,_fqr15,_fqr137],[2,1,2,5]⟩,⟨[_fqr177,_fqr178,_fqr26,_fqr7],[1,1,1,2]⟩,⟨[_fqr4,_fqr5,_fqr252,_fqr167],[1,1,2,4]⟩,⟨[_fqr4,_fqr277,_fqr167,_fqr252],[1,1,1,2]⟩,⟨[_fqr323,_fqr324,_fqr189,_fqr3],[1,8,8,20]⟩,⟨[_fqr412,_fqr413],[1,4]⟩,⟨[_fqr438,_fqr374],[1,4]⟩,⟨[_fqr177,_fqr178,_fqr234,_fqr167],[1,1,1,2]⟩,⟨[_fqr443,_fqr202],[1,4]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr16,_fqr134,_fqr135,_fqr136,_fqr137],[1,1,1,1,2]⟩,⟨[_fqr8,_fqr30,_fqr182,_fqr247,_fqr6],[2,2,5,1,8]⟩,⟨[_fqr306,_fqr0,_fqr143,_fqr148,_fqr15],[1,8,8,32,20]⟩,⟨[_fqr96,_fqr331,_fqr136,_fqr332,_fqr30],[20,1,8,40,8]⟩,⟨[_fqr39,_fqr134,_fqr135,_fqr154,_fqr167],[1,1,1,1,2]⟩,⟨[_fqr178,_fqr337,_fqr136,_fqr338,_fqr339],[3,1,8,20,7]⟩,⟨[_fqr178,_fqr337,_fqr216,_fqr340],[3,1,4,1]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr84,_fqr86,_fqr115],[1,2,1]⟩,⟨[_fqr9,_fqr10,_fqr123,_fqr39,_fqr124,_fqr125],[1,20,20,12,40,32]⟩,⟨[_fqr1,_fqr165,_fqr166,_fqr167,_fqr168,_fqr15],[1,1,2,4,1,1]⟩,⟨[_fqr84,_fqr115,_fqr86],[1,1,2]⟩,⟨[_fqr16,_fqr134,_fqr179,_fqr180,_fqr181,_fqr182],[1,1,2,1,1,4]⟩,⟨[_fqr184,_fqr185,_fqr186],[1,1,2]⟩,⟨[_fqr177,_fqr178,_fqr136,_fqr194,_fqr195,_fqr196],[2,2,2,1,5,4]⟩,⟨[_fqr0,_fqr214,_fqr215,_fqr136,_fqr158,_fqr216],[5,3,5,8,10,13]⟩,⟨[_fqr1,_fqr224,_fqr94,_fqr225,_fqr7],[4,1,4,4,16]⟩,⟨[_fqr184,_fqr236,_fqr237],[1,1,2]⟩,⟨[_fqr1,_fqr282,_fqr283,_fqr284,_fqr189,_fqr145],[1,1,2,1,2,4]⟩,⟨[_fqr39,_fqr17,_fqr179,_fqr180,_fqr21,_fqr182],[1,1,2,1,1,4]⟩,⟨[_fqr39,_fqr134,_fqr156,_fqr283,_fqr308,_fqr145],[1,1,1,2,1,4]⟩,⟨[_fqr39,_fqr17,_fqr156,_fqr283,_fqr308,_fqr145],[1,1,1,2,1,4]⟩,⟨[_fqr39,_fqr134,_fqr179,_fqr180,_fqr341,_fqr342],[1,1,2,1,4,1]⟩,⟨[_fqr39,_fqr337,_fqr165,_fqr134,_fqr353,_fqr124],[17,1,20,13,32,40]⟩,⟨[_fqr84,_fqr385,_fqr386],[1,1,2]⟩,⟨[_fqr0,_fqr337,_fqr102,_fqr390,_fqr106,_fqr391],[14,3,8,13,32,5]⟩,⟨[_fqr306,_fqr136,_fqr123,_fqr39,_fqr419,_fqr167],[1,20,20,12,40,32]⟩,⟨[_fqr306,_fqr136,_fqr123,_fqr39,_fqr124,_fqr125],[1,20,20,12,40,32]⟩,⟨[_fqr84,_fqr456,_fqr21],[1,1,2]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr1,_fqr149,_fqr134,_fqr21,_fqr114,_fqr150,_fqr151],[1,1,1,1,1,2,4]⟩,⟨[_fqr16,_fqr134,_fqr197,_fqr189,_fqr198,_fqr158,_fqr199],[1,1,1,1,1,2,2]⟩,⟨[_fqr177,_fqr102,_fqr178,_fqr167,_fqr253,_fqr254,_fqr106],[2,2,2,4,5,1,8]⟩,⟨[_fqr177,_fqr102,_fqr178,_fqr167,_fqr259,_fqr260,_fqr254],[2,2,2,4,8,5,1]⟩,⟨[_fqr2,_fqr189,_fqr350,_fqr351,_fqr136,_fqr81,_fqr352],[32,17,1,20,13,64,40]⟩,⟨[_fqr39,_fqr359,_fqr360,_fqr361,_fqr253,_fqr362],[8,1,4,20,8,8]⟩,⟨[_fqr2,_fqr420,_fqr21,_fqr421,_fqr189,_fqr81,_fqr352],[32,1,20,20,12,64,40]⟩,⟨[_fqr0,_fqr422,_fqr431,_fqr432,_fqr23,_fqr145],[4,1,4,4,8,8]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[1,12,1,8,4,32,32]⟩,⟨[_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr31,_fqr28],[1,12,1,8,4,32,32]⟩,⟨[_fqr84,_fqr85,_fqr23,_fqr86,_fqr87],[1,1,1,2,4]⟩,⟨[_fqr4,_fqr119,_fqr87,_fqr6,_fqr120],[1,1,4,2,1]⟩,⟨[_fqr16,_fqr17,_fqr143,_fqr144,_fqr145,_fqr146,_fqr147,_fqr148],[2,2,2,2,4,5,1,8]⟩,⟨[_fqr16,_fqr17,_fqr143,_fqr144,_fqr145,_fqr154,_fqr155,_fqr147],[2,2,2,2,4,8,5,1]⟩,⟨[_fqr2,_fqr156,_fqr157,_fqr136,_fqr59,_fqr158,_fqr52,_fqr31],[2,1,1,1,1,1,4,4]⟩,⟨[_fqr16,_fqr17,_fqr143,_fqr144,_fqr145,_fqr147,_fqr159,_fqr160],[2,2,2,2,4,1,8,5]⟩,⟨[_fqr1,_fqr255,_fqr256,_fqr154,_fqr106,_fqr257,_fqr87,_fqr258],[1,1,1,1,1,2,4,2]⟩,⟨[_fqr285,_fqr10,_fqr286,_fqr287,_fqr39,_fqr87,_fqr288,_fqr196],[1,20,20,20,12,80,40,32]⟩,⟨[_fqr296,_fqr297,_fqr87,_fqr59],[1,1,2,4]⟩,⟨[_fqr306,_fqr10,_fqr317,_fqr12,_fqr13,_fqr15,_fqr87],[1,12,1,8,4,32,32]⟩,⟨[_fqr323,_fqr10,_fqr324,_fqr286,_fqr287,_fqr288,_fqr87,_fqr81],[1,4,4,4,4,8,16,16]⟩,⟨[_fqr84,_fqr85,_fqr23,_fqr181,_fqr146],[1,1,1,2,4]⟩,⟨[_fqr346,_fqr363,_fqr364,_fqr365,_fqr249,_fqr182],[1,8,4,4,16,8]⟩,⟨[_fqr39,_fqr134,_fqr387,_fqr388,_fqr189,_fqr389,_fqr14],[1,1,2,1,1,2,8]⟩,⟨[_fqr39,_fqr134,_fqr387,_fqr388,_fqr189,_fqr14,_fqr389],[1,1,2,1,1,8,2]⟩,⟨[_fqr2,_fqr420,_fqr21,_fqr441,_fqr87,_fqr23,_fqr258,_fqr81],[32,1,20,20,80,20,12,64]⟩,⟨[_fqr184,_fqr453,_fqr199,_fqr249,_fqr419],[1,1,1,4,2]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24],[1,3,4,2,1,3,8,2,16]⟩,⟨[_fqr96,_fqr97,_fqr72,_fqr98,_fqr99,_fqr100,_fqr3,_fqr22],[32,1,12,1,8,4,64,32]⟩,⟨[_fqr25,_fqr17,_fqr169,_fqr170,_fqr171,_fqr148,_fqr172,_fqr14,_fqr173],[8,2,11,5,3,22,3,20,1]⟩,⟨[_fqr39,_fqr206,_fqr207,_fqr208,_fqr209,_fqr210,_fqr211,_fqr212,_fqr213],[7,32,1,46,26,13,104,13,92]⟩,⟨[_fqr0,_fqr226,_fqr227,_fqr228,_fqr229,_fqr230,_fqr167,_fqr106],[1,2,2,1,1,1,8,4]⟩,⟨[_fqr2,_fqr156,_fqr227,_fqr248,_fqr249,_fqr81,_fqr212,_fqr23,_fqr106],[2,1,1,1,1,4,4,1,2]⟩,⟨[_fqr1,_fqr17,_fqr18,_fqr286,_fqr326,_fqr288,_fqr212,_fqr327,_fqr24],[1,1,2,1,1,2,4,1,8]⟩,⟨[_fqr39,_fqr112,_fqr354,_fqr355,_fqr356,_fqr257,_fqr357,_fqr358],[1,2,1,1,8,1,2,2]⟩,⟨[_fqr0,_fqr112,_fqr368,_fqr369,_fqr356,_fqr370,_fqr230,_fqr371,_fqr372],[2,8,5,3,32,1,3,11,20]⟩,⟨[_fqr39,_fqr359,_fqr379,_fqr380,_fqr381,_fqr382,_fqr383,_fqr357],[8,1,8,8,4,32,20,16]⟩,⟨[_fqr96,_fqr189,_fqr397,_fqr398,_fqr399,_fqr400,_fqr3,_fqr212],[32,16,1,8,4,4,64,32]⟩,⟨[_fqr39,_fqr359,_fqr402,_fqr403,_fqr404,_fqr268,_fqr405,_fqr406,_fqr151],[8,1,20,32,16,64,20,32,40]⟩,⟨[_fqr84,_fqr363,_fqr407,_fqr408,_fqr409,_fqr357],[1,1,1,2,2,4]⟩,⟨[_fqr39,_fqr134,_fqr143,_fqr392,_fqr394,_fqr414,_fqr148,_fqr415,_fqr401],[2,2,2,4,2,5,8,1,8]⟩,⟨[_fqr39,_fqr422,_fqr379,_fqr380,_fqr381,_fqr382,_fqr383,_fqr357],[4,1,8,8,4,32,20,16]⟩,⟨[_fqr39,_fqr134,_fqr423,_fqr424,_fqr425,_fqr189,_fqr426,_fqr427],[1,1,2,2,1,1,4,8]⟩,⟨[_fqr39,_fqr206,_fqr143,_fqr428,_fqr20,_fqr154,_fqr429,_fqr430,_fqr146],[3,2,8,5,3,32,20,1,11]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr38,_fqr39,_fqr40,_fqr49,_fqr50],[1,24774,1790318,2052123,13195,953121,1256561,9229,5892480,1946567]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr42,_fqr38,_fqr40,_fqr51,_fqr52],[4,99096,2135028,8208492,52780,1256561,3812484,36916,2266220,1561300]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr42,_fqr38,_fqr39,_fqr40,_fqr53],[8,198192,6536276,16416984,105560,1946567,7624968,2266220,73832,8208500]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr93,_fqr94,_fqr95,_fqr44,_fqr38,_fqr40],[1,24774,1790318,2052123,1641698,13195,294624,805807,147314,9229]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr44,_fqr38,_fqr40,_fqr26,_fqr154,_fqr162],[2,49548,4104246,26390,1380012,526230,18458,2052125,3580636,1946567]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr93,_fqr94,_fqr192,_fqr44,_fqr40,_fqr217],[7,173418,12532226,14364861,10313374,92365,2209682,6671847,64603,2946280]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr93,_fqr94,_fqr44,_fqr40,_fqr218,_fqr219],[1,24774,1790318,2052123,1789008,13195,953121,9229,1104841,368275]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr93,_fqr94,_fqr192,_fqr44,_fqr40,_fqr204,_fqr136],[1,24774,2052123,1641698,13195,147310,953121,9229,589256,1790318]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr57,_fqr36,_fqr222,_fqr250,_fqr44,_fqr261,_fqr262],[1,24774,611822,2052123,13195,294624,9229,953121,1031186,410425]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr59,_fqr35,_fqr36,_fqr250,_fqr289,_fqr299,_fqr44],[1,24774,294624,410425,1641698,13195,9229,1790318,1643008,953121]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr59,_fqr35,_fqr36,_fqr250,_fqr289,_fqr302,_fqr44],[1,24774,294624,410425,1641698,13195,9229,147310,1643008,953121]⟩,⟨[_fqr325,_fqr33,_fqr136,_fqr59,_fqr93,_fqr94,_fqr1,_fqr38,_fqr40,_fqr6],[1,24774,1790318,2052123,3998690,13195,1256561,953121,9229,5892480]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr21,_fqr334,_fqr346,_fqr38,_fqr40,_fqr7],[3,74322,2147726,6156369,2949448,78065,805807,2859363,27687,4925094]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr94,_fqr38,_fqr39,_fqr40,_fqr49,_fqr377],[1,24774,1790318,2052123,13195,953121,1256561,9229,5892480,1946567]⟩,⟨[_fqr39,_fqr206,_fqr143,_fqr392,_fqr393,_fqr394,_fqr253,_fqr148,_fqr395,_fqr396],[12,8,32,44,20,12,88,128,1,80]⟩,⟨[_fqr39,_fqr206,_fqr143,_fqr392,_fqr393,_fqr394,_fqr278,_fqr401,_fqr148,_fqr395],[12,8,32,44,20,12,80,88,128,1]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr35,_fqr94,_fqr334,_fqr44,_fqr40,_fqr204,_fqr159],[1,24774,410425,1641698,455125,147310,953121,9229,589256,1790318]⟩,⟨[_fqr96,_fqr189,_fqr444,_fqr380,_fqr445,_fqr399,_fqr3,_fqr414,_fqr446,_fqr159],[16,8,1,4,4,4,32,8,16,4]⟩,⟨[_fqr458,_fqr459],[1,1]⟩,⟨[_fqr460,_fqr461],[1,1]⟩,⟨[_fqr462,_fqr463],[1,1]⟩,⟨[_fqr464,_fqr465],[1,1]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37,_fqr38,_fqr39,_fqr40,_fqr29,_fqr41],[1,24774,1790318,2052123,13195,1946567,953121,1256561,9229,5892480,7786268]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr9,_fqr57,_fqr36,_fqr42,_fqr43,_fqr38,_fqr40,_fqr58],[4,99096,2759548,78065,8208492,52780,1100431,1641700,3812484,36916,6566800]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr66,_fqr43,_fqr44,_fqr38,_fqr40,_fqr62],[1,24774,2674190,2052123,13195,294624,3072286,805807,147314,9229,12289144]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr67,_fqr43,_fqr44,_fqr38,_fqr40,_fqr62],[1,24774,1790318,2052123,13195,294624,7786270,216559,736562,9229,31145080]⟩,⟨[_fqr96,_fqr101,_fqr102,_fqr103,_fqr104,_fqr105,_fqr106,_fqr3,_fqr107,_fqr108],[1,1,2,3,1,1,8,2,4,6]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr93,_fqr94,_fqr38,_fqr142,_fqr40,_fqr92,_fqr134],[1,24774,533757,2052123,3998690,1269756,953121,1256561,9229,2513122,5892480]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37,_fqr38,_fqr39,_fqr40,_fqr53,_fqr161],[1,24774,1790318,2052123,13195,1946567,953121,1256561,9229,5892480,7786268]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr93,_fqr94,_fqr192,_fqr44,_fqr142,_fqr40,_fqr46,_fqr193],[1,24774,2052123,1641698,1803513,1937628,953121,1790318,9229,3580636,6572016]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr93,_fqr94,_fqr44,_fqr142,_fqr40,_fqr46,_fqr220,_fqr221],[1,24774,2052123,3579326,1803513,953121,1790318,9229,3580636,209682,4844070]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr222,_fqr231,_fqr43,_fqr44,_fqr40,_fqr55,_fqr232],[2,49548,4104246,26390,1104841,838728,4945594,1906242,18458,19782376,10311860]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr36,_fqr222,_fqr250,_fqr233,_fqr278,_fqr58,_fqr23,_fqr196],[1,24774,611822,13195,294624,9229,1031186,78065,2062372,2052123,1641698]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr35,_fqr36,_fqr222,_fqr250,_fqr233,_fqr278,_fqr58,_fqr234],[8,198192,6536276,16416984,105560,1946567,73832,9891188,2266220,19782376,8208500]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr57,_fqr36,_fqr222,_fqr250,_fqr233,_fqr261,_fqr58,_fqr279],[1,24774,611822,2052123,13195,294624,9229,953121,78065,1906242,410425]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr36,_fqr156,_fqr281,_fqr233,_fqr44,_fqr40,_fqr62],[1,24774,1790318,2052123,13195,7786270,294624,736562,216559,9229,1473124]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr57,_fqr36,_fqr289,_fqr43,_fqr38,_fqr39,_fqr40,_fqr58],[1,24774,294624,2052123,13195,1790318,410425,953121,689887,9229,1641700]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr59,_fqr36,_fqr250,_fqr289,_fqr43,_fqr301,_fqr44,_fqr62],[1,24774,500000,2052123,13195,9229,1790318,1310,4107520,953121,5240]⟩,⟨[_fqr305,_fqr33,_fqr136,_fqr306,_fqr59,_fqr93,_fqr94,_fqr0,_fqr307,_fqr38,_fqr40],[1,24774,1790318,294624,2052123,1641698,13195,1100431,218210,953121,9229]⟩,⟨[_fqr305,_fqr33,_fqr136,_fqr59,_fqr36,_fqr156,_fqr322,_fqr311,_fqr44,_fqr38,_fqr40],[1,24774,1790318,2052123,13195,7786270,294624,218210,216559,736562,9229]⟩,⟨[_fqr325,_fqr33,_fqr136,_fqr323,_fqr57,_fqr36,_fqr324,_fqr43,_fqr44,_fqr40,_fqr58],[1,24774,1790318,294624,2052123,13195,147310,410425,953121,9229,1641700]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr36,_fqr93,_fqr334,_fqr44,_fqr142,_fqr40,_fqr46,_fqr343],[7,173418,14364861,13882683,24635918,419364,6671847,12532226,64603,25064452,32860080]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr306,_fqr59,_fqr93,_fqr334,_fqr38,_fqr336,_fqr40,_fqr117],[1,24774,2618940,22815,2052123,1641698,271809,953121,828622,9229,1657244]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr94,_fqr37,_fqr38,_fqr39,_fqr40,_fqr53,_fqr161],[1,24774,1790318,2052123,13195,1946567,953121,1256561,9229,5892480,7786268]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr57,_fqr21,_fqr334,_fqr346,_fqr43,_fqr38,_fqr40,_fqr58],[3,74322,2147726,6156369,2949448,78065,805807,1231275,2859363,27687,4925100]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr306,_fqr59,_fqr36,_fqr418,_fqr44,_fqr38,_fqr40,_fqr71],[4,99096,16416980,209027,8208492,52780,1790318,3807244,5240,36916,32833960]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr136,_fqr306,_fqr35,_fqr94,_fqr418,_fqr38,_fqr40,_fqr46],[8,198192,8208500,8802496,566555,16416984,105560,1380012,7624968,73832,16417000]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr418,_fqr187,_fqr44,_fqr40,_fqr436,_fqr148,_fqr437],[8,198192,16416984,10417420,1841399,10311860,7624968,73832,20623720,6956948,19782376]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr306,_fqr57,_fqr94,_fqr418,_fqr43,_fqr38,_fqr40,_fqr58],[4,99096,2759548,78065,8208492,52780,1100431,1641700,3812484,36916,6566800]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr35,_fqr94,_fqr418,_fqr142,_fqr40,_fqr204,_fqr46,_fqr433],[2,49548,820850,3283396,1669398,484407,1643008,18458,419364,3286016,1906242]⟩,⟨[_fqr2,_fqr189,_fqr449,_fqr264,_fqr450,_fqr267,_fqr451,_fqr249,_fqr117,_fqr81,_fqr268],[32,24,1,20,20,4,12,20,80,64,40]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr35,_fqr94,_fqr418,_fqr44,_fqr142,_fqr40,_fqr204,_fqr163],[2,49548,820850,3283396,1669398,484407,1906242,1643008,18458,419364,3286016]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr35,_fqr94,_fqr418,_fqr455,_fqr233,_fqr40,_fqr454,_fqr58],[1,24774,410425,1641698,13195,294624,611822,953121,9229,689887,1906242]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr306,_fqr59,_fqr418,_fqr38,_fqr336,_fqr40,_fqr457,_fqr117],[16,396384,34444204,1185889,32833968,2707246,15249936,16628100,147664,16416980,33256200]⟩]
private theorem _fqk9:FQ.allOk 10 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr418,_fqr43,_fqr44,_fqr40,_fqr457,_fqr62],[8,198192,6956948,16416984,10417420,1841399,3365392,7624968,73832,10311860,13461568]⟩]
private theorem _fqk10:FQ.allOk 10 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr9,_fqr35,_fqr72,_fqr42,_fqr73,_fqr44,_fqr40,_fqr74,_fqr3],[8,198192,2472797,16416984,16321904,3580636,16427464,7624968,73832,32854928,57501356]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr136,_fqr35,_fqr21,_fqr334,_fqr346,_fqr38,_fqr40,_fqr46],[24,594576,24625500,28673708,49250952,7178584,2266220,3573481,22874904,221496,49251000]⟩,⟨[_fqr333,_fqr33,_fqr306,_fqr59,_fqr94,_fqr38,_fqr142,_fqr40,_fqr58,_fqr440,_fqr411],[16,396384,3893135,32833968,45273188,15249936,28645088,147664,57290176,56102172,16416980]⟩]
private theorem _fqk11:FQ.allOkB 4294967296 10 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr35,_fqr36,_fqr42,_fqr95,_fqr43,_fqr44,_fqr40,_fqr46,_fqr47],[14,346836,28729722,184730,6266113,838728,29586790,13343694,129206,118347160,59602100]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr21,_fqr334,_fqr346,_fqr43,_fqr44,_fqr40,_fqr47,_fqr46],[14,346836,28729722,22363538,838728,6266113,29586790,13343694,129206,59602100,118347160]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr136,_fqr59,_fqr94,_fqr334,_fqr347,_fqr38,_fqr40,_fqr92],[56,1387344,128929120,127165321,114918888,30896384,1083317,8969171,53374776,516824,257858240]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr136,_fqr59,_fqr94,_fqr334,_fqr349,_fqr38,_fqr40,_fqr92],[120,2972880,225024280,214838160,246254760,91832740,15134495,8969171,114374520,1107480,450048560]⟩]
private theorem _fqk12:FQ.allOkB 281474976710656 10 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr9,_fqr35,_fqr42,_fqr43,_fqr44,_fqr45,_fqr40,_fqr46,_fqr47,_fqr48],[4,99096,209682,8208492,1803513,8319292,3812484,52780,36916,33277168,16693980,105560]⟩,⟨[_fqr32,_fqr33,_fqr68,_fqr9,_fqr59,_fqr36,_fqr42,_fqr69,_fqr44,_fqr40,_fqr70,_fqr71],[2,49548,8215040,104841,4104246,26390,895159,2620,1906242,18458,10480,16430080]⟩,⟨[_fqr32,_fqr33,_fqr9,_fqr35,_fqr36,_fqr42,_fqr43,_fqr44,_fqr82,_fqr40,_fqr55,_fqr83],[2,49548,104841,4104246,1669398,484407,820850,1906242,1643008,18458,3283400,3286016]⟩,⟨[_fqr32,_fqr33,_fqr57,_fqr36,_fqr42,_fqr43,_fqr44,_fqr38,_fqr82,_fqr40,_fqr83,_fqr58],[1,24774,2052123,625017,294624,410425,533757,419364,611822,9229,1223644,1641700]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr66,_fqr43,_fqr44,_fqr82,_fqr40,_fqr62,_fqr83],[1,24774,2526876,2052123,160509,294624,3072286,953121,147314,9229,12289144,294628]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr67,_fqr43,_fqr44,_fqr82,_fqr40,_fqr62,_fqr83],[1,24774,1053756,2052123,749757,294624,7786270,953121,736562,9229,31145080,1473124]⟩,⟨[_fqr32,_fqr33,_fqr68,_fqr59,_fqr36,_fqr42,_fqr95,_fqr69,_fqr44,_fqr40,_fqr70,_fqr71],[14,346836,59602100,28729722,184730,6266113,838728,857068,13343694,129206,3428272,119204200]⟩,⟨[_fqr32,_fqr33,_fqr90,_fqr34,_fqr35,_fqr36,_fqr122,_fqr38,_fqr39,_fqr40,_fqr62,_fqr48],[1,24774,5892480,1790318,2052123,13195,1946567,953121,1256561,9229,11784960,7786268]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr35,_fqr72,_fqr43,_fqr38,_fqr45,_fqr40,_fqr152,_fqr162,_fqr163],[1,24774,2890749,2052123,1087236,410425,953121,1100431,9229,2200862,1178496,1641700]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr57,_fqr43,_fqr44,_fqr45,_fqr40,_fqr152,_fqr58,_fqr162,_fqr65],[1,24774,1803513,2052123,410425,953121,13195,9229,26390,1641700,1178496,134115]⟩,⟨[_fqr141,_fqr33,_fqr57,_fqr36,_fqr175,_fqr44,_fqr142,_fqr40,_fqr70,_fqr26,_fqr162,_fqr65],[2,49548,4104246,3607026,7161272,1906242,3580636,18458,14322544,2052125,1946567,3054406]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr21,_fqr93,_fqr175,_fqr44,_fqr142,_fqr40,_fqr162,_fqr70,_fqr183],[1,24774,2052123,1425867,6808706,3580636,953121,1790318,9229,1824372,7161272,3229380]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr94,_fqr191,_fqr44,_fqr45,_fqr189,_fqr40,_fqr190,_fqr46],[1,24774,5473116,2052123,2222877,5892480,953121,3682798,7786270,9229,13258076,11784960]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr93,_fqr94,_fqr192,_fqr175,_fqr44,_fqr142,_fqr40,_fqr201,_fqr202],[1,24774,2052123,1641698,1803513,1937628,3580636,953121,1790318,9229,7161272,6572016]⟩,⟨[_fqr141,_fqr33,_fqr68,_fqr59,_fqr36,_fqr222,_fqr69,_fqr44,_fqr40,_fqr162,_fqr70,_fqr71],[2,49548,8215040,4104246,26390,895159,2620,1906242,18458,419364,10480,16430080]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr57,_fqr36,_fqr222,_fqr233,_fqr69,_fqr40,_fqr83,_fqr223,_fqr62],[1,24774,611822,2052123,13195,294624,953121,410425,9229,1641700,78065,1906242]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr57,_fqr36,_fqr222,_fqr250,_fqr233,_fqr69,_fqr83,_fqr223,_fqr62],[1,24774,611822,2052123,13195,294624,9229,953121,410425,1641700,78065,1906242]⟩,⟨[_fqr111,_fqr156,_fqr263,_fqr264,_fqr265,_fqr266,_fqr40,_fqr267,_fqr268,_fqr65,_fqr269,_fqr62],[32,24,1,20,12,20,20,4,40,32,80,24]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr222,_fqr250,_fqr233,_fqr69,_fqr44,_fqr58,_fqr201,_fqr232],[2,49548,4104246,26390,895159,18458,838728,3268138,1067514,1677456,13072552,6118220]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr35,_fqr36,_fqr250,_fqr289,_fqr191,_fqr298,_fqr44,_fqr82,_fqr92],[1,24774,243280,2052123,1553515,9229,1276878,1026880,2053433,953121,513440,2053760]⟩,⟨[_fqr305,_fqr33,_fqr309,_fqr136,_fqr59,_fqr93,_fqr94,_fqr310,_fqr311,_fqr44,_fqr40,_fqr312],[7,173418,2946280,12532226,14364861,10313374,92365,2209682,1527470,6671847,64603,5892560]⟩,⟨[_fqr305,_fqr33,_fqr306,_fqr35,_fqr72,_fqr318,_fqr311,_fqr75,_fqr44,_fqr40,_fqr312,_fqr3],[8,198192,2472797,16416984,16321904,3580636,1745680,16427464,7624968,73832,32854928,57501356]⟩,⟨[_fqr305,_fqr33,_fqr306,_fqr35,_fqr36,_fqr318,_fqr311,_fqr69,_fqr44,_fqr40,_fqr201,_fqr28],[2,49548,104841,4104246,26390,895159,436420,4106866,1906242,18458,16427464,8215040]⟩,⟨[_fqr305,_fqr33,_fqr136,_fqr57,_fqr36,_fqr318,_fqr1,_fqr311,_fqr69,_fqr38,_fqr40,_fqr83],[1,24774,611822,2052123,13195,294624,78065,218210,410425,953121,9229,1641700]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr93,_fqr334,_fqr73,_fqr44,_fqr82,_fqr40,_fqr261,_fqr83,_fqr79],[17,421158,34886091,113905186,7695993,53747700,16203057,30435406,156893,7004937,60870812,107495400]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr36,_fqr335,_fqr44,_fqr336,_fqr189,_fqr40,_fqr83,_fqr41],[1,24774,5473116,2052123,2222877,5892480,953121,3682798,7786270,9229,23569920,13258076]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr36,_fqr93,_fqr334,_fqr335,_fqr44,_fqr142,_fqr40,_fqr235],[23,569802,39704174,47198829,24610019,33045006,6629038,2946280,21921783,1473140,212267,11785120]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr334,_fqr233,_fqr347,_fqr45,_fqr40,_fqr58,_fqr348],[8,198192,23231547,16416984,730080,1536143,7624968,820849,6446456,73832,15249936,12892912]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr233,_fqr349,_fqr45,_fqr189,_fqr40,_fqr58,_fqr348],[1,24774,2006877,2052123,1269756,953121,294624,216559,7786270,9229,1906242,433118]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr59,_fqr21,_fqr334,_fqr345,_fqr346,_fqr44,_fqr40,_fqr71,_fqr83],[4,99096,16416980,8208492,6481411,209027,214267,1790318,3598217,36916,32833960,428534]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr334,_fqr347,_fqr175,_fqr44,_fqr142,_fqr40,_fqr83],[8,198192,15606579,16416984,8355048,1536143,820849,2357024,7624968,1178512,73832,4714048]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr349,_fqr175,_fqr44,_fqr142,_fqr189,_fqr40,_fqr83],[1,24774,1053756,2052123,2222877,294624,1473124,953121,736562,7786270,9229,2946248]⟩]
private theorem _fqk13:FQ.allOk 11 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr333,_fqr33,_fqr90,_fqr136,_fqr59,_fqr36,_fqr93,_fqr38,_fqr82,_fqr40,_fqr92,_fqr70],[1,24774,5892480,533757,2052123,1269756,3998690,953121,1256561,9229,11784960,2513122]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr334,_fqr346,_fqr43,_fqr44,_fqr82,_fqr40,_fqr55,_fqr201],[7,173418,14364861,738651,419364,1643004,2872975,6671847,5960210,64603,11491900,11920420]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr334,_fqr346,_fqr175,_fqr44,_fqr142,_fqr40,_fqr49,_fqr70],[56,1387344,114918888,28893008,3354912,10271057,118347160,53374776,59173580,516824,57459500,236694320]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr35,_fqr21,_fqr334,_fqr346,_fqr69,_fqr44,_fqr40,_fqr41,_fqr384],[14,346836,59602100,28729722,22363538,838728,6266113,29586790,13343694,129206,119204200,118347160]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr35,_fqr21,_fqr416,_fqr38,_fqr336,_fqr40,_fqr152,_fqr417],[1,24774,2890749,410425,1641698,1087236,2200862,953121,1100431,9229,4401724,1178496]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr35,_fqr21,_fqr346,_fqr175,_fqr44,_fqr142,_fqr40,_fqr417,_fqr83],[2,49548,820850,3283396,268230,484407,3286016,1906242,1643008,18458,419364,6572032]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr306,_fqr35,_fqr94,_fqr418,_fqr69,_fqr44,_fqr40,_fqr235,_fqr275],[2,49548,8215040,104841,4104246,26390,895159,4106866,1906242,18458,16427464,16430080]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr35,_fqr94,_fqr418,_fqr69,_fqr44,_fqr38,_fqr40,_fqr41,_fqr384],[2,49548,6118220,4104246,26390,895159,3268138,1067514,838728,18458,12236440,13072552]⟩,⟨[_fqr333,_fqr33,_fqr306,_fqr35,_fqr94,_fqr418,_fqr43,_fqr82,_fqr40,_fqr55,_fqr83,_fqr433],[2,49548,104841,4104246,1669398,484407,820850,1643008,18458,3283400,3286016,1906242]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr21,_fqr418,_fqr233,_fqr75,_fqr40,_fqr434,_fqr435,_fqr125,_fqr62],[2,49548,4104246,6091830,895159,6956948,6118220,18458,5050706,12236440,8968302,13913896]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr418,_fqr43,_fqr128,_fqr44,_fqr40,_fqr55,_fqr148,_fqr329],[8,198192,16416984,10417420,1841399,19782376,10311860,7624968,73832,79129504,6956948,20623720]⟩,⟨[_fqr333,_fqr33,_fqr174,_fqr35,_fqr94,_fqr44,_fqr82,_fqr40,_fqr83,_fqr55,_fqr411,_fqr442],[1,24774,9838393,2052123,7695993,953121,1790318,9229,3580636,19676786,5892480,5473116]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr136,_fqr35,_fqr94,_fqr345,_fqr40,_fqr62,_fqr411,_fqr454,_fqr83],[2,49548,9838393,3580636,4104246,1972957,1906242,18458,19676786,1946567,566555,3812484]⟩]
private theorem _fqk14:FQ.allOk 11 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr43,_fqr54,_fqr44,_fqr45,_fqr40,_fqr55,_fqr56,_fqr48],[1,24774,5473116,2052123,2222877,9838393,5892480,953121,3682798,9229,39353572,23569920,13258076]⟩,⟨[_fqr32,_fqr33,_fqr35,_fqr36,_fqr37,_fqr75,_fqr38,_fqr76,_fqr40,_fqr77,_fqr78,_fqr6,_fqr79],[1,24774,2052123,1269756,3014081,533757,953121,1790318,9229,3580636,1067514,6426237,12056324]⟩,⟨[_fqr32,_fqr33,_fqr68,_fqr34,_fqr36,_fqr42,_fqr54,_fqr44,_fqr82,_fqr40,_fqr116,_fqr117,_fqr118],[4,99096,9686196,5240,2576824,1578671,1682696,3812484,841348,36916,8208492,19372392,6730784]⟩,⟨[_fqr32,_fqr33,_fqr90,_fqr35,_fqr36,_fqr42,_fqr91,_fqr44,_fqr82,_fqr40,_fqr77,_fqr92,_fqr121],[8,198192,21628148,16416984,13351660,1107839,19782376,7624968,9891188,73832,39564752,43256296,3354912]⟩,⟨[_fqr32,_fqr33,_fqr35,_fqr36,_fqr42,_fqr95,_fqr43,_fqr91,_fqr44,_fqr82,_fqr40,_fqr133,_fqr55],[7,173418,14364861,6052575,1643004,419364,2872975,11920420,6671847,5960210,64603,23840840,11491900]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr36,_fqr43,_fqr54,_fqr38,_fqr45,_fqr40,_fqr152,_fqr118,_fqr62],[1,24774,6426237,2052123,1269756,7786270,5892480,953121,4635919,9229,15164318,23569920,31145080]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr35,_fqr36,_fqr43,_fqr54,_fqr38,_fqr45,_fqr40,_fqr152,_fqr55,_fqr56],[1,24774,6426237,2052123,1269756,9838393,5892480,953121,4635919,9229,15164318,39353572,23569920]⟩,⟨[_fqr141,_fqr33,_fqr174,_fqr35,_fqr36,_fqr91,_fqr44,_fqr82,_fqr40,_fqr133,_fqr163,_fqr162,_fqr65],[1,24774,410425,2052123,1803513,3580636,953121,1790318,9229,7161272,820850,1178496,1937628]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr175,_fqr176,_fqr44,_fqr142,_fqr40,_fqr70,_fqr26,_fqr118,_fqr65],[2,49548,4104246,5553593,5214705,1946567,1906242,3580636,18458,10429410,9838393,7786268,1107839]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr43,_fqr91,_fqr44,_fqr82,_fqr40,_fqr133,_fqr121,_fqr65,_fqr62],[1,24774,2052123,7695993,7786270,3580636,953121,1790318,9229,7161272,5892480,5473116,31145080]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr94,_fqr187,_fqr188,_fqr44,_fqr130,_fqr189,_fqr40,_fqr58,_fqr190],[1,24774,5473116,2052123,2222877,13258076,7365596,953121,3682798,7786270,9229,26516152,14731192]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr21,_fqr93,_fqr175,_fqr203,_fqr44,_fqr142,_fqr40,_fqr201,_fqr204,_fqr205],[1,24774,2052123,1425867,6808706,6810016,3229380,953121,1790318,9229,13620032,1824372,12917520]⟩,⟨[_fqr141,_fqr33,_fqr90,_fqr34,_fqr59,_fqr35,_fqr36,_fqr54,_fqr44,_fqr82,_fqr40,_fqr133,_fqr92],[3,74322,13258076,3161272,2999027,3157342,6668631,4419364,2859363,2209682,27687,17677456,26516152]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr250,_fqr37,_fqr91,_fqr44,_fqr82,_fqr261,_fqr234,_fqr41,_fqr133],[1,24774,2052123,1803513,9229,1946567,3580636,953121,1790318,419364,5892480,7786268,7161272]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr222,_fqr250,_fqr43,_fqr91,_fqr44,_fqr82,_fqr261,_fqr46,_fqr133],[1,24774,2052123,625017,294624,9229,410425,1223644,953121,611822,419364,1641700,2447288]⟩,⟨[_fqr141,_fqr33,_fqr174,_fqr34,_fqr59,_fqr36,_fqr280,_fqr91,_fqr44,_fqr82,_fqr40,_fqr133,_fqr62],[1,24774,3072286,2526876,2052123,160509,294624,294628,953121,147314,9229,589256,6144572]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr289,_fqr43,_fqr91,_fqr138,_fqr38,_fqr82,_fqr40,_fqr55,_fqr133],[2,49548,4104246,716277,2890749,820850,1379774,589248,1906242,689887,18458,3283400,2759548]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr35,_fqr36,_fqr289,_fqr43,_fqr290,_fqr291,_fqr44,_fqr76,_fqr40,_fqr55],[9,222966,2446240,18469107,10387555,9951582,10265857,4107520,8215040,8578089,6161280,83061,41063428]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr59,_fqr36,_fqr178,_fqr43,_fqr290,_fqr44,_fqr76,_fqr40,_fqr276,_fqr62],[5,123870,577961,10260615,26920745,20430048,20436598,17903180,4765605,8951590,46145,35806360,81746392]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr231,_fqr289,_fqr43,_fqr290,_fqr38,_fqr76,_fqr40,_fqr276,_fqr62],[1,24774,2052123,8851915,8738081,7582159,7786270,5892480,953121,2946240,9229,11784960,31145080]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr59,_fqr36,_fqr250,_fqr43,_fqr290,_fqr300,_fqr44,_fqr76,_fqr276,_fqr62],[5,123870,577961,10260615,26920745,46145,20436598,17903180,20430048,4765605,8951590,35806360,81746392]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr250,_fqr289,_fqr43,_fqr290,_fqr17,_fqr44,_fqr76,_fqr276,_fqr62],[1,24774,2052123,3013195,9229,790318,1310,2000000,3892480,953121,1000000,4000000,5240]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr250,_fqr289,_fqr43,_fqr290,_fqr303,_fqr44,_fqr76,_fqr276,_fqr62],[1,24774,2052123,8851915,9229,6629038,7786270,5892480,7784960,953121,2946240,11784960,31145080]⟩,⟨[_fqr141,_fqr285,_fqr59,_fqr36,_fqr250,_fqr289,_fqr43,_fqr290,_fqr304,_fqr44,_fqr76,_fqr276,_fqr62],[1,243280,2052123,1553515,9229,1276878,1310,1026880,24774,953121,513440,2053760,5240]⟩,⟨[_fqr305,_fqr33,_fqr136,_fqr59,_fqr35,_fqr36,_fqr318,_fqr311,_fqr54,_fqr44,_fqr82,_fqr40,_fqr133],[1,24774,373856,1679577,372546,1203025,254963,218210,793220,953121,396610,9229,3172880]⟩,⟨[_fqr305,_fqr33,_fqr136,_fqr59,_fqr36,_fqr156,_fqr321,_fqr311,_fqr91,_fqr44,_fqr82,_fqr40,_fqr133],[1,24774,2526876,2052123,160509,3072286,294624,218210,294628,953121,147314,9229,589256]⟩,⟨[_fqr325,_fqr33,_fqr323,_fqr35,_fqr36,_fqr324,_fqr73,_fqr91,_fqr44,_fqr82,_fqr40,_fqr328,_fqr133],[32,792768,9838393,65667936,49503916,57078996,8208500,114580352,30499872,57290176,295328,16417000,229160704]⟩,⟨[_fqr325,_fqr33,_fqr323,_fqr59,_fqr36,_fqr324,_fqr43,_fqr54,_fqr44,_fqr82,_fqr40,_fqr62,_fqr330],[5,123870,577961,10260615,26920745,20430048,20436598,17903180,4765605,8951590,46145,81746392,71612720]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr93,_fqr334,_fqr175,_fqr203,_fqr44,_fqr142,_fqr40,_fqr218,_fqr201,_fqr205],[14,346836,28729722,83914948,4277601,88210889,38081985,13343694,25064452,129206,7004937,176421778,152327940]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr59,_fqr94,_fqr334,_fqr344,_fqr44,_fqr76,_fqr40,_fqr71,_fqr77,_fqr48],[4,99096,16416980,8208492,13212087,1999345,12317959,16130443,7161272,36916,32833960,14322544,24635918]⟩,⟨[_fqr333,_fqr33,_fqr68,_fqr59,_fqr21,_fqr345,_fqr346,_fqr44,_fqr130,_fqr40,_fqr71,_fqr83,_fqr270],[4,99096,16416980,8208492,8780708,1677456,1999345,2135028,836108,36916,32833960,3354912,1672216]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr21,_fqr43,_fqr373,_fqr44,_fqr45,_fqr40,_fqr55,_fqr374,_fqr375],[11,272514,20430048,22573353,2064505,2157715,1473100,10484331,736550,101519,8630860,13258076,5892400]⟩]
private theorem _fqk15:FQ.allOk 12 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr94,_fqr346,_fqr43,_fqr54,_fqr44,_fqr82,_fqr40,_fqr55,_fqr376],[1,24774,373856,2052123,183173,254963,1679577,793220,953121,396610,9229,6718308,3172880]⟩,⟨[_fqr333,_fqr33,_fqr59,_fqr94,_fqr346,_fqr175,_fqr176,_fqr44,_fqr142,_fqr40,_fqr83,_fqr410,_fqr133],[32,792768,65667936,8841904,10213059,41920,32833960,30499872,16437940,295328,83840,2426789,131335840]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr346,_fqr175,_fqr176,_fqr44,_fqr142,_fqr40,_fqr330,_fqr83,_fqr279],[5,123870,10260615,168153,1368279,4860128,2096820,4765605,3478474,46145,8387280,9720256,5407037]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr35,_fqr94,_fqr91,_fqr44,_fqr82,_fqr40,_fqr133,_fqr62,_fqr410,_fqr411],[8,198192,57078996,16416984,26645728,28645088,7624968,14322544,73832,57290176,114157992,1107839,12217624]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr37,_fqr91,_fqr44,_fqr82,_fqr40,_fqr26,_fqr133,_fqr417,_fqr79],[1,24774,2052123,1803513,1527203,3580636,953121,1790318,9229,4844070,7161272,209682,6108812]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr21,_fqr43,_fqr60,_fqr44,_fqr45,_fqr40,_fqr417,_fqr88,_fqr58],[1,24774,1937628,2052123,134115,410425,294620,953121,147310,9229,1178496,589240,1641700]⟩,⟨[_fqr333,_fqr33,_fqr90,_fqr306,_fqr35,_fqr94,_fqr418,_fqr91,_fqr44,_fqr82,_fqr40,_fqr55,_fqr133],[8,198192,8208500,419364,16416984,8319292,1527203,16427464,7624968,8213732,73832,16417000,32854928]⟩,⟨[_fqr333,_fqr33,_fqr306,_fqr35,_fqr94,_fqr238,_fqr69,_fqr44,_fqr76,_fqr40,_fqr201,_fqr77,_fqr117],[1,24774,294624,2052123,1803513,1937628,410425,2890749,1790318,9229,1641700,3580636,3875256]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr21,_fqr43,_fqr373,_fqr44,_fqr45,_fqr40,_fqr55,_fqr439,_fqr375],[11,272514,20430048,22573353,2064505,2157715,1473100,10484331,736550,101519,8630860,3314519,5892400]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr35,_fqr94,_fqr418,_fqr43,_fqr54,_fqr44,_fqr82,_fqr40,_fqr55,_fqr376],[1,24774,373856,2052123,1203025,254963,1679577,793220,953121,396610,9229,6718308,3172880]⟩,⟨[_fqr333,_fqr33,_fqr306,_fqr59,_fqr94,_fqr43,_fqr54,_fqr44,_fqr82,_fqr40,_fqr330,_fqr62,_fqr442],[5,123870,577961,10260615,26920745,20436598,17903180,4765605,8951590,46145,71612720,81746392,20430048]⟩,⟨[_fqr333,_fqr33,_fqr174,_fqr35,_fqr94,_fqr418,_fqr345,_fqr44,_fqr76,_fqr40,_fqr452,_fqr55,_fqr83],[1,24774,410425,2052123,625017,294624,419364,533757,611822,9229,1223644,820850,838728]⟩,⟨[_fqr333,_fqr33,_fqr271,_fqr272,_fqr59,_fqr94,_fqr44,_fqr38,_fqr76,_fqr40,_fqr276,_fqr133,_fqr117],[1,24774,3998690,5892480,2052123,1803513,533757,419364,1790318,9229,11784960,3580636,7997380]⟩]
private theorem _fqk16:FQ.allOk 12 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr43,_fqr60,_fqr61,_fqr38,_fqr45,_fqr40,_fqr62,_fqr63,_fqr64],[1,24774,6426237,2052123,1269756,7786270,15164318,5892480,953121,4635919,9229,31145080,23569920,30328636]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr43,_fqr60,_fqr61,_fqr44,_fqr45,_fqr40,_fqr88,_fqr62,_fqr89],[1,24774,5473116,2052123,2222877,7786270,13258076,5892480,953121,3682798,9229,26516152,31145080,23569920]⟩,⟨[_fqr32,_fqr33,_fqr90,_fqr35,_fqr36,_fqr42,_fqr91,_fqr61,_fqr44,_fqr82,_fqr40,_fqr77,_fqr92,_fqr89],[8,198192,21628148,16416984,13351660,1107839,16427464,3354912,7624968,9891188,73832,32854928,43256296,13419648]⟩,⟨[_fqr32,_fqr33,_fqr9,_fqr35,_fqr72,_fqr37,_fqr75,_fqr109,_fqr38,_fqr76,_fqr40,_fqr78,_fqr79,_fqr110],[4,99096,2142079,8208492,12057608,29192956,19271660,14322544,3812484,7161272,36916,38543320,116771824,28645088]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr59,_fqr36,_fqr43,_fqr60,_fqr61,_fqr44,_fqr45,_fqr40,_fqr89,_fqr88,_fqr62],[1,24774,5473116,2052123,2222877,7786270,13258076,5892480,953121,3682798,9229,23569920,26516152,31145080]⟩,⟨[_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr43,_fqr128,_fqr129,_fqr38,_fqr130,_fqr40,_fqr131,_fqr132,_fqr55],[1,24774,6426237,2052123,1269756,9838393,5892480,9271838,953121,4635919,9229,11784960,18543676,39353572]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr233,_fqr122,_fqr109,_fqr44,_fqr76,_fqr40,_fqr234,_fqr190,_fqr62,_fqr110],[1,24774,2052123,1803513,419364,1946567,3580636,533757,1790318,9229,5892480,7786268,838728,7161272]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr222,_fqr233,_fqr69,_fqr109,_fqr44,_fqr76,_fqr40,_fqr235,_fqr62,_fqr110],[1,24774,2052123,625017,294624,419364,410425,1223644,533757,611822,9229,1641700,838728,2447288]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr250,_fqr233,_fqr69,_fqr251,_fqr76,_fqr113,_fqr6,_fqr89,_fqr62,_fqr70],[1,24774,2052123,5384149,9229,953121,3162582,3580636,1790318,4114393,2311844,14322544,1906242,12650328]⟩,⟨[_fqr141,_fqr33,_fqr35,_fqr36,_fqr250,_fqr233,_fqr69,_fqr109,_fqr76,_fqr113,_fqr201,_fqr162,_fqr62,_fqr110],[1,24774,2052123,1803513,9229,953121,410425,3580636,1790318,2890749,1641700,1178496,1906242,7161272]⟩,⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr250,_fqr238,_fqr69,_fqr251,_fqr44,_fqr76,_fqr79,_fqr6,_fqr89,_fqr70],[1,24774,2052123,5384149,9229,3161272,3162582,3580636,4114393,1790318,6322544,2311844,14322544,12650328]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr36,_fqr250,_fqr233,_fqr69,_fqr251,_fqr130,_fqr58,_fqr270,_fqr89,_fqr70],[1,24774,6426237,2052123,1269756,9229,953121,7786270,5892480,4635919,1906242,15164318,23569920,31145080]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr35,_fqr36,_fqr289,_fqr175,_fqr292,_fqr293,_fqr38,_fqr142,_fqr40,_fqr294,_fqr70],[32,792768,9838393,65667936,5714482,43789434,51626984,8208500,16417000,30499872,13500742,295328,65668000,103253968]⟩,⟨[_fqr141,_fqr33,_fqr285,_fqr35,_fqr36,_fqr289,_fqr43,_fqr290,_fqr295,_fqr44,_fqr76,_fqr40,_fqr55,_fqr63],[9,222966,2446240,18469107,10387555,9951582,10265857,4107520,8215040,8578089,6161280,83061,41063428,32860160]⟩,⟨[_fqr305,_fqr33,_fqr35,_fqr36,_fqr0,_fqr307,_fqr122,_fqr109,_fqr38,_fqr76,_fqr40,_fqr110,_fqr26,_fqr48],[1,24774,2052123,1803513,533757,218210,1946567,3580636,953121,1790318,9229,7161272,5892480,7786268]⟩,⟨[_fqr305,_fqr33,_fqr306,_fqr35,_fqr36,_fqr0,_fqr307,_fqr69,_fqr109,_fqr38,_fqr76,_fqr40,_fqr110,_fqr83],[1,24774,294624,2052123,1803513,2890749,218210,410425,3580636,953121,1790318,9229,7161272,1641700]⟩,⟨[_fqr305,_fqr33,_fqr59,_fqr21,_fqr93,_fqr310,_fqr311,_fqr91,_fqr313,_fqr44,_fqr82,_fqr40,_fqr133,_fqr314],[13,322062,26677599,9414411,73918202,5473116,2836730,79408348,32860080,12390573,23274134,119977,158816696,131440320]⟩,⟨[_fqr305,_fqr33,_fqr272,_fqr136,_fqr59,_fqr93,_fqr94,_fqr311,_fqr251,_fqr44,_fqr76,_fqr40,_fqr315,_fqr316],[3,74322,13258076,3161272,6156369,3157342,6668631,654630,4419364,2859363,2209682,27687,26516152,17677456]⟩,⟨[_fqr305,_fqr33,_fqr35,_fqr36,_fqr318,_fqr311,_fqr75,_fqr251,_fqr44,_fqr76,_fqr40,_fqr312,_fqr89,_fqr6],[8,198192,16416984,13351660,1107839,1745680,16427464,19782376,7624968,9891188,73832,32854928,79129504,21628148]⟩,⟨[_fqr305,_fqr33,_fqr35,_fqr36,_fqr311,_fqr122,_fqr109,_fqr44,_fqr38,_fqr76,_fqr40,_fqr110,_fqr26,_fqr48],[1,24774,2052123,1803513,218210,1946567,3580636,533757,419364,1790318,9229,7161272,5892480,7786268]⟩,⟨[_fqr305,_fqr33,_fqr35,_fqr36,_fqr318,_fqr311,_fqr91,_fqr313,_fqr44,_fqr38,_fqr82,_fqr40,_fqr133,_fqr319],[32,792768,65667936,10150344,9838393,6982720,44081708,8208500,8871724,21628148,17936604,295328,88163416,32834000]⟩,⟨[_fqr305,_fqr33,_fqr35,_fqr36,_fqr318,_fqr311,_fqr91,_fqr61,_fqr44,_fqr82,_fqr40,_fqr133,_fqr29,_fqr320],[8,198192,16416984,13351660,1107839,1745680,16427464,3354912,7624968,9891188,73832,32854928,21628148,13419648]⟩,⟨[_fqr325,_fqr33,_fqr35,_fqr36,_fqr324,_fqr43,_fqr128,_fqr109,_fqr44,_fqr76,_fqr40,_fqr55,_fqr329,_fqr110],[1,24774,2052123,7695993,5473116,9838393,5892480,3580636,953121,1790318,9229,39353572,11784960,7161272]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr94,_fqr334,_fqr238,_fqr69,_fqr109,_fqr44,_fqr76,_fqr40,_fqr201,_fqr110,_fqr117],[1,24774,2052123,2687385,294624,1643004,410425,3580636,2596125,1790318,9229,1641700,7161272,3286008]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr43,_fqr60,_fqr61,_fqr38,_fqr45,_fqr40,_fqr64,_fqr63,_fqr62],[1,24774,6426237,2052123,1269756,7786270,15164318,5892480,953121,4635919,9229,30328636,23569920,31145080]⟩]
private theorem _fqk17:FQ.allOk 13 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr141,_fqr33,_fqr59,_fqr36,_fqr238,_fqr69,_fqr239,_fqr240,_fqr44,_fqr241,_fqr40,_fqr118,_fqr79,_fqr242,_fqr70],[1,24774,2052123,7695993,5473116,7786270,5892480,3580636,6426237,1790318,9229,11784960,10946232,7161272,31145080]⟩,⟨[_fqr141,_fqr33,_fqr34,_fqr59,_fqr36,_fqr233,_fqr69,_fqr239,_fqr243,_fqr244,_fqr40,_fqr118,_fqr245,_fqr58,_fqr70],[1,24774,6426237,2052123,1269756,953121,7786270,15164318,9271838,4635919,9229,30328636,37087352,1906242,31145080]⟩,⟨[_fqr141,_fqr33,_fqr271,_fqr272,_fqr35,_fqr36,_fqr250,_fqr273,_fqr240,_fqr44,_fqr241,_fqr77,_fqr274,_fqr275,_fqr276],[1,24774,1946567,5892480,2052123,1803513,9229,419364,3580636,533757,1790318,838728,7161272,3893134,11784960]⟩,⟨[_fqr305,_fqr33,_fqr136,_fqr59,_fqr36,_fqr311,_fqr69,_fqr239,_fqr243,_fqr44,_fqr244,_fqr40,_fqr70,_fqr118,_fqr245],[1,24774,5473116,2052123,2222877,218210,7786270,13258076,7365596,953121,3682798,9229,31145080,26516152,29462384]⟩,⟨[_fqr333,_fqr33,_fqr35,_fqr21,_fqr334,_fqr233,_fqr122,_fqr109,_fqr366,_fqr76,_fqr40,_fqr110,_fqr190,_fqr367,_fqr62],[13,322062,26677599,9198120,6426237,12390573,77740475,98470768,51922500,23274134,119977,196941536,310961900,207690000,24781146]⟩,⟨[_fqr333,_fqr33,_fqr136,_fqr59,_fqr94,_fqr233,_fqr69,_fqr129,_fqr447,_fqr130,_fqr40,_fqr314,_fqr448,_fqr70,_fqr58],[1,24774,6426237,2052123,1269756,953121,7786270,15164318,5892480,4635919,9229,30328636,23569920,31145080,1906242]⟩]
private theorem _fqk18:FQ.allOk 14 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr466,_fqr467,_fqr468,_fqr469,_fqr470,_fqr471,_fqr89,_fqr472,_fqr473],[24,42967632,5892496,(-316680),52807,6156369,96,24,5892400]⟩]
private theorem _fqk19:FQ.allOk 16 _fqc19=true:=by decide +kernel
end _FQCerts


set_option linter.all false
section UnitBetaRaw60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
namespace Jet60
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Q" => FractionRing F[X]
variable {x:F} {f g h:FractionRing F[X]} {i j k:ℤ}
set_option linter.unusedSectionVars false
private theorem expand60 (a b c M s R d e V q U g:Q)
  (dn:d≠0) (Mn:M≠0)
  (form:s=M*e^8+d^8)
  (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
  (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
  ((g*e^2*d^2*(a*(V+M*R*e^2/d^2)))^2+s*q*(a*V))^2=
   ((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=by
 have eq:g^4*a*b=M*U^2*s:=by
  field_simp[Mn] at f
  linear_combination f
 have corr:a*(V+M*R*e^2/d^2)^4=c+b*V^2+a*M^3*R^4:=by
  have frac:a*M^3*s*R^4/d^8=a*(M*R*e^2/d^2)^4+a*M^3*R^4:=by
   rw[form]
   field_simp[dn]
  rw[show (V+M*R*e^2/d^2)^4=V^4+(M*R*e^2/d^2)^4 from
   add_pow_char_pow V (M*R*e^2/d^2) 2 2,quartic,frac]
  linear_combination -(CharTwo.add_self_eq_zero (b*V^2))-(CharTwo.add_self_eq_zero (a*M^3*R^4))
 rw[add_sq,(CharTwo.two_eq_zero:(2:Q)=0),zero_mul,zero_mul,add_zero,fq]
 generalize V+M*R*e^2/d^2=W at corr ⊢
 linear_combination (g*e^2*d^2)^4*a^3*corr +
  a^2*V^2*e^8*d^8*eq+a^2*V^2*U^2*d^8*s*form +
  (a^2*V^2*U^2*d^8*s*M*e^8)*(CharTwo.two_eq_zero:(2:Q)=0)
private theorem normal (a b c M s R d e V q U g:Q)
 (dn:d≠0) (Mn:M≠0) (gn:g≠0) (en:e≠0)
 (form:s=M*e^8+d^8)
 (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
 (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8):
 ((a*(V+M*R*e^2/d^2))^2+s*q/(g*e^2*d^2)^2*(a*V))^2=
 a^3*c+a^4*M^3*R^4+(a*V*(q/(g*e^2)^2))^2*s:=by
 have eq:=expand60 a b c M s R d e V q U g dn Mn form f fq quartic
 generalize V+M*R*e^2/d^2=W at eq ⊢
 apply mul_left_cancel₀ (pow_ne_zero 4 (mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 en)) (pow_ne_zero 2 dn)))
 calc
  _=((g*e^2*d^2*(a*W))^2+s*q*(a*V))^2:=by field_simp
  _=((g*e^2*d^2)^4*a^3*c+(g*e^2*d^2*a)^4*M^3*R^4)+(a*V*q*d^4)^2*s:=eq
  _=_:=by field_simp
theorem prepare (x:F) (a b c M s R d e V q U g:Q)
 (α ρ τ δ θ t B:ℤ)
 (ha:At x a α) (hr:At x R ρ) (hd:At x d τ) (he:At x e 0)
 (hg:At x g 0) (hm:At x M δ) (hs:At x s δ) (hq:At x q θ)
 (hc:Ge x c 0) (hu:Ge x (∂ (a*V)) 0)
 (form:s=M*e^8+d^8)
 (f:g^4*(a*b/M)=U^2*s) (fq:q=U*d^4)
 (quartic:c=a*V^4+b*V^2+a*M^3*s*R^4/d^8)
 (tt:t=θ+δ-4*τ) (tp:0≤t) (bp:0≤B)
 (b1:2*B-1≤3*α) (b2:2*B-1≤4*α+3*δ+4*ρ)
 (b3:max 0 (-(α+δ+ρ-2*τ))+B≤θ) (ds:0≤δ) (jl:2≤α+ρ+6*τ):
 Test x (a*s*R/(e^3*d)^2) (s*q/(g*e^2*d^2)^2) (a*V) (a*(V+M*R*e^2/d^2))
  (a*R*(d/e)^6) (α+δ+ρ-2*τ) t B:=by
 have dn:=hd.1
 have en:=he.1
 refine ⟨(((ha.prod hs).prod hr).quot (((he.power 3).prod hd).power 2)).scale (by omega),
  ((hs.prod hq).quot (((hg.prod (he.power 2)).prod (hd.power 2)).power 2)).scale (by omega),hu,
  ((ha.prod hr).prod ((hd.quot he).power 6)).lo (by omega),?_,?_,tp,bp⟩
 ·rw[form,mul_add a V]
  congr 1
  rw[show a*(M*R*e^2/d^2)=a*(M*R*e^2/d^2)+a*R*(d/e)^6+a*R*(d/e)^6 from
   (by rw[add_assoc,CharTwo.add_self_eq_zero,add_zero])]
  congr 1
  field_simp
 ·intro n hz
  refine Ge.unSq (i:=2*min B (max 0 (-(α+δ+ρ-2*τ))+B+n)-1) ?_ (le_refl _)
  rw[normal a b c M s R d e V q U g dn hm.1 hg.1 en form f fq quartic]
  have c1:= (ha.power 3).ge.prod hc
  have c2:=((ha.power 4).prod (hm.power 3)).prod (hr.power 4)
  have q1:=hz.prod (hq.quot ((hg.prod (he.power 2)).power 2)).ge
  have c3:=((q1.prod q1).prod hs.ge)
  rw[←sq] at c3
  exact ((c1.sum c2.ge).sum c3).weak (by omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaRaw60

section UnitBetaGrid60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
noncomputable def pol (f:K[X]):G:=ext (planeMap f)
noncomputable def po (f:K[X]) (x:L):ℤ:=(f.map jK).rootMultiplicity x
noncomputable def alpha (d:NativeFlatBetaData S p q r):G:=
 pol (D.gj 2)*pol d.source*ext d.R/(pol d.e^3*pol d.d)^2
noncomputable def temp (d:NativeFlatBetaData S p q r) (g:K):G:=
 pol d.source*pol q/(pol (C g)*pol d.e^2*pol d.d^2)^2
noncomputable def zv (S:KerD45Syzygy D):G:=
 pol (D.gj 2)*ext (planeValue S)
noncomputable def wv (d:NativeFlatBetaData S p q r):G:=
 pol (D.gj 2)*(ext (planeValue S)+pol Ndom*ext d.R*pol d.e^2/pol d.d^2)
noncomputable def jv (d:NativeFlatBetaData S p q r):G:=
 pol (D.gj 2)*ext d.R*(pol d.d/pol d.e)^6
abbrev Lab (d:NativeFlatBetaData S p q r) (g:K):=Tape (alpha d) (temp d g)
def zz (a ρ τ y:ℤ):=a+y+ρ-2*τ
def tt (θ τ y:ℤ):=θ+y-4*τ
theorem po_at (x:L) (f:K[X]) (h:f≠0):At x (pol f) (po f x):=by
 refine ⟨(_root_.map_ne_zero ext).mpr (fun z=> h ((IsFractionRing.injective K[X] E)
   (by simpa using z))),?_⟩
 rw[pol,extend_algebraMap,ord_algebraMap,po]
theorem sn (d:NativeFlatBetaData S p q r):d.source≠0:=by
 intro h
 have k:=d.degree_source
 rw[h,natDegree_zero] at k
 omega
theorem gn (c:g^4=Ndom.coeff 1):g≠0:=
 fun h=> locator_structure.2.1 (by rw[←c,h,zero_pow (by decide)])
theorem ga (x:L) (c:g^4=Ndom.coeff 1):At x (pol (C g)) 0:=
 (po_at x _ (C_ne_zero.mpr (gn c))).scale (by rw[po,map_C,rootMultiplicity_C,Nat.cast_zero])
theorem ra (d:NativeFlatBetaData S p q r) (x:L):At x (ext d.R) (ROrder d x):=
 ⟨(_root_.map_ne_zero ext).mpr d.R_ne,rfl⟩
theorem ua (x:L):Ge x (∂ (zv S)) 0:=by
 right
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative,extend_algebraMap,ord_algebraMap]
 positivity
theorem u0 (i:I) (h:Ge (nativeDomainEmbedding i) (∂ (zv S)) 1):
 (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
 have ph:D.f0.coeff 4=(D.Pj 2).comp (Polynomial.X^2):=D.f0_coeff_even 2
 rw[coeff_map,ph]
 let f:=(D.Pj 2).comp (Polynomial.X^2)
 change f.eval (BinaryIRSProfile.domain i)=0
 change Ge (jK (BinaryIRSProfile.domain i)) _ _ at h
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative] at h
 by_contra b
 have pn:f≠0:=fun n=>b (by rw[n,eval_zero])
 have h1:=(po_at (jK (BinaryIRSProfile.domain i)) f pn).up h
 rw[po,←eq_rootMultiplicity_map (jK).injective,rootMultiplicity_eq_zero b,Nat.cast_zero] at h1
 omega
theorem e0 (x:L) (ht:0< tauOrder d x):po d.e x=0:=by
 have cop:IsCoprime (d.d.map jK) (d.e.map jK):=d.coprime.map (Polynomial.mapRingHom jK)
 have dn:=(Polynomial.map_ne_zero_iff (jK).injective).mpr d.d_ne
 unfold tauOrder at ht
 have dv:(d.d.map jK).eval x=0:=(rootMultiplicity_pos dn).mp (by omega)
 unfold po
 rw[rootMultiplicity_eq_zero,Nat.cast_zero]
 intro bad
 obtain ⟨u,v,h⟩:=cop
 have m:=congrArg (eval x) h
 rw[eval_add,eval_mul,eval_mul,eval_one,dv,bad,mul_zero,mul_zero,add_zero] at m
 exact zero_ne_one m
theorem e4 (F:NativeRootLevel d) (h:2≤F.j) (x:L):∃ n:ℤ,po d.e x=4*n:=by
 have m:4∣2^F.j:=pow_dvd_pow 2 h
 have k:po d.e x=((2:ℕ)^F.j:ℤ)*((F.e0.map jK).rootMultiplicity x:ℤ):=by
  have u:=(po_at x _ d.e_ne).2
  rw[F.denominator,pol,map_pow,map_pow] at u
  rw[F.denominator,←u]
  exact ((po_at x _ F.e_nonzero).power _).2
 rw[k]
 obtain ⟨v,hv⟩:=m
 refine ⟨(v:ℤ)*(F.e0.map jK).rootMultiplicity x,?_⟩
 rw[←Nat.cast_pow,hv,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
theorem lower (F:NativeRootLevel d) (hf:2≤F.j) (c:g^4=Ndom.coeff 1)
 (qn:q≠0) (D₁:Lab d g) (x:L):
 Floor60 D₁.j (zz (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x))
 (tt (po q x) (tauOrder d x) (sourceOrder d x)) (D₁.fee x):=by
 obtain ⟨n,hn⟩:=e4 F hf x
 have ha:At x (pol (D.gj 2)) (leadingOrder D x):=po_at _ _ D.g2_ne_zero
 have hs:At x (pol d.source) (sourceOrder d x):=po_at _ _ (sn d)
 have hd:At x (pol d.d) (tauOrder d x):=po_at _ _ d.d_ne
 have he:=(po_at x _ d.e_ne).scale hn
 refine Floor60.shift (n:=n) (D₁.fl ?_ ?_)
 ·exact (((ha.prod hs).prod (ra d x)).quot (((he.power 3).prod hd).power 2)).scale (by unfold zz;omega)
 exact ((hs.prod (po_at x _ qn)).quot ((((ga x c).prod (he.power 2)).prod
  (hd.power 2)).power 2)).scale (by unfold tt;omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaGrid60

section UnitBetaPoint60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
def Ready (x:L) (A T V W J:G) (a ρ τ y θ:ℤ):Prop:=
 ∀ b:ℤ,0≤ tt θ τ y→0≤ b→2*b-1≤3*a→2*b-1≤4*a+3*y+4*ρ→
  max 0 (-zz a ρ τ y)+b≤θ→0≤y→2≤a+ρ+6*τ→
  Test x A T V W J (zz a ρ τ y) (tt θ τ y) b
theorem ready (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L)
 (h:0< tauOrder d x) (m:po Ndom x=sourceOrder d x):
 Ready x (alpha d) (temp d g) (zv S) (wv d) (jv d)
 (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x) (po q x):=by
 intro b tp bp b1 b2 b3 ys jl
 have mn:Ndom≠0:=fun z=> locator_structure.2.1 (by rw[z,coeff_zero])
 let v:=rationalOdd (nativeBetaCoefficient D)/(planeMap d.e)^4
 have frm:(planeMap (C g))^4*(planeMap (D.gj 2)*planeMap (D.gj 1)/planeMap Ndom)=v^2*planeMap d.source:=by
  rw[←map_pow,←C_pow,c,←map_mul]
  exact d.coefficient_form
 have hc:Ge x (pol (D.gj 0)) 0:=by right;rw[pol,extend_algebraMap,ord_algebraMap];positivity
 refine prepare x (pol (D.gj 2)) (pol (D.gj 1)) (pol (D.gj 0)) (pol Ndom) (pol d.source)
  (ext d.R) (pol d.d) (pol d.e) (ext (planeValue S)) (pol q) (ext v) (pol (C g))
  (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x)
  (po q x) (tt (po q x) (tauOrder d x) (sourceOrder d x)) b
  (po_at x _ D.g2_ne_zero) (ra d x) (po_at x _ d.d_ne) ((po_at x _ d.e_ne).scale (e0 x h))
  (ga x c) ((po_at x _ mn).scale m) (po_at x _ (sn d)) (po_at x _ qn) hc (ua x)
  ?_ ?_ ?_ ?_ (by unfold tt;omega) tp bp b1 b2 b3 ys jl
 ·simpa only [pol,map_add,map_mul,map_pow] using congrArg (fun y=>ext (planeMap y)) d.source_form
 ·simpa only [pol,map_div₀,map_mul,map_pow] using congrArg ext frm
 ·simpa only [pol,map_mul,map_pow] using congrArg ext (show planeMap q=v*planeMap d.d^4 from d.wronskian_form)
 ·simpa only [pol,map_add,map_mul,map_pow,map_div₀] using congrArg ext d.quartic_value
variable {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
theorem Ready.hard (h:Ready x A T V W J a ρ τ y θ)
 (D₁:Tape A T) (hy:y=1) (ht:4≤τ) (ha:0≤a) (tp:0< tt θ τ y)
 (eq:betaD a ρ τ= -8∨betaD a ρ τ=0):
 Hard D₁.j a (zz a ρ τ y) (tt θ τ y) (D₁.fee x) (Ge x (∂ V) 1):=by
 let b:=min ((3*a+1)/2) (min ((4*a+3*y+4*ρ+1)/2) (θ-max 0 (-zz a ρ τ y)))
 have c:Test x A T V W J (zz a ρ τ y) (tt θ τ y) b:=by
  unfold betaD at eq
  unfold tt at tp
  apply h b tp.le<;>first | omega | (dsimp only[b,zz];omega)
 apply c.hard
 all_goals unfold betaD at eq;unfold tt at tp;dsimp only[b,zz,tt];omega
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaPoint60

section UnitBetaExterior63
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}

/- At a zero budget exterior point with equal leading and middle orders,
   the two Wronskian products force the leading coefficient derivative
   to be a unit. The second level test instead gives a zero. -/
private theorem coefficient62 (x:L) (i j:Fin 3) (b:K[X])
 (sq:b^2=(D.gj i*D.gj j).derivative) (S:KerD45Syzygy D) :
 pol b^2*ext (planeValue S)=
 pol (D.gj i)*pol ((D.Pj j).comp (Polynomial.X^2))+pol (D.gj j)*pol ((D.Pj i).comp (Polynomial.X^2)):=by
 unfold pol
 rw[← map_pow,← map_pow,sq,← map_mul,native_plane_wronskian_product]
 simp only [map_add,map_mul]

private theorem contact62 {x:L} {a u θ:ℤ} {b c e v q r A B C:G}
 (ba:At x b a) (ca:At x c a) (en:Ge x e 0) (vn:At x v (-u))
 (qa:At x q θ) (rshape:r=q*v^2)
 (p1:q^2*v=b*B+c*A) (p2:r^2*v=c*C+e*B)
 (az:Ge x A 1) (cn:Ge x C 0)
 (pos:0<a) (eq:5*u=2*θ) (lb:a<4*u):False:=by
 have w:Ge x (q^2*v) (a+1):=((qa.power 2).prod vn).lo (by omega)
 rw[p1] at w
 have bz:Ge x B 1:=by
  have h:=w.cancel (ca.ge.prod az)
  rw[mul_comm] at h
  exact (h.left ba).weak (by omega)
 have z:Ge x (r^2*v) 1:=by
  rw[p2]
  exact ((ca.ge.prod cn).weak (by omega)).add ((en.prod bz).weak (by omega))
 rw[rshape] at z
 have := (((qa.prod (vn.power 2)).power 2).prod vn).up z
 omega

private theorem gePol62 (x:L) (p:K[X]):Ge x (pol p) 0:=by
 right
 rw[pol,extend_algebraMap,ord_algebraMap]
 positivity

theorem native62 (G₀:PlaceInputs D p q r) (x:L) (liftY:L[X])
 (B:BetaExteriorOrders (leadingOrder D x) (middleExteriorOrder D x)
   (ROrder d x) (tauOrder d x) (sourceOrder d x) (po q x)
   (ord x (ext d.rootK)) (-ord x (ext (planeValue S)+algebraMap L[X] G liftY)))
 (ht:0<tauOrder d x) (ha:0<leadingOrder D x)
 (h:betaD (leadingOrder D x) (ROrder d x) (tauOrder d x)=0)
 (e:leadingOrder D x=middleExteriorOrder D x) (az:Ge x (∂ (zv S)) 1):False:=by
 let m := -ord x (ext (planeValue S)+algebraMap L[X] G liftY)
 have key:0<m ∧ 5*m=2*po q x ∧ leadingOrder D x<4*m:=by
  have hd:=B.determinant_order
  have hp:=B.plane_pole
  have hw:=B.wronskian_order
  have hy:=B.source_unit_at_denominator_root ht
  have hm:=B.minimum_alternative
  unfold betaD at h
  dsimp only [m]
  clear * - hd hp hw hy hm h e ha ht
  rcases hm with hm|hm|hm<;>omega
 have vv:At x (ext (planeValue S)) (-m):=by
  have hy:Ge x (algebraMap L[X] G liftY) 0:=by
   right;rw[ord_algebraMap];positivity
  have hn:At x (ext (planeValue S)+algebraMap L[X] G liftY) (-m):=by
   constructor
   ·intro z
    have ht:=key.1
    dsimp only [m] at ht
    rw[z,general_ord_zero] at ht
    omega
   ·dsimp only [m];omega
  have h0:=hn.plus hy (by omega)
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at h0
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative] at az
 exact contact62 (r:=pol r) (po_at x _ D.g2_ne_zero)
  ((po_at x _ G₀.middle).scale e.symm) (gePol62 x (D.gj 0)) vv
  (po_at x _ G₀.qNonzero) (by simpa only [pol,map_mul,map_pow] using congrArg ext d.centre)
  (coefficient62 x 2 1 q G₀.qSquare S) (coefficient62 x 1 0 r G₀.rSquare S)
  az (gePol62 x _) ha key.2.1 key.2.2

theorem exclude62 {a H ρ τ y θ γ m:ℤ} {x:L} {A T V W J:G}
 (B:BetaExteriorOrders a H ρ τ y θ γ m)
 (D₁:Tape A T) (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (hx:0<τ→0<a→betaD a ρ τ=0→a=H→Ge x (∂ V) 1→False)
 (level:2≤D₁.j) (ht:8≤τ) (ha:3≤a) (e:betaD a ρ τ=0) (eq:a=H):False:=by
 have sy:=B.source_unit_at_denominator_root (by omega)
 have hw:=B.wronskian_order
 have tt0:tt θ τ y=a:=by unfold tt;omega
 apply hx (by omega) (by omega) e eq
 unfold betaD at e
 have C:=R (by omega) (a+2) (by omega) (by omega) (by omega) (by omega)
  (by unfold zz;omega) (by omega) (by omega)
 exact C.markT (D₁.sz level) (by omega)

theorem two62 {a H ρ τ y θ γ m:ℤ} {x:L} {A T V W J:G}
 (B:BetaExteriorOrders a H ρ τ y θ γ m)
 (D₁:Tape A T) (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (level:3≤D₁.j) (ht:τ=32) (ha:a=2) (e:betaD a ρ τ=0) (eq:a=H):False:=by
 have hy:=B.source_unit_at_denominator_root (by omega)
 have hw:=B.wronskian_order
 unfold betaD at e
 have C:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
  (by unfold zz;omega) (by omega) (by omega)
 rw[show zz a ρ τ y= -50 by unfold zz;omega,show tt θ τ y=2 by unfold tt;omega] at C
 have C₁:=C.shift (D₁.az (by omega)) (D₁.rr (by omega)) (i:= -24) (by decide)
 have C₂:=C₁.shift (D₁.rz level) (D₁.uu level) (i:= -11) (by decide)
 have :=C₂.parity.1 (by decide)
 omega
/- A common comparison on the domain and away from the domain.
   The middle polynomial has order H+y. The contact equations for q
   and r share the middle coefficient B. If the first coefficient A
   vanished too deeply, the first equation would force a deep zero of
   B, contradicting the exact order on the left in the second equation. -/
private theorem compare64 {x:L} {a h m θ j:ℤ} {b c e v q r A B C:G}
 (ba:At x b a) (ca:At x c h) (en:Ge x e 0) (vn:At x v (-m))
 (qa:At x q θ) (rshape:r=q*v^2)
 (p1:q^2*v=b*B+c*A) (p2:r^2*v=c*C+e*B)
 (az:Ge x A j) (cn:Ge x C 0)
 (low:a<4*m) (up:2*θ-5*m<h):j+h≤a+2*θ-5*m:=by
 by_contra! bad
 let n:=2*θ-5*m
 have w:Ge x (q^2*v) (a+n+1):=((qa.power 2).prod vn).lo (by dsimp only [n];omega)
 rw[p1] at w
 have bz:Ge x B (n+1):=by
  have h:=w.cancel ((ca.ge.prod az).weak (by dsimp only [n];omega))
  rw[mul_comm] at h
  exact (h.left ba).weak (by omega)
 have z:Ge x (r^2*v) (n+1):=by
  rw[p2]
  exact ((ca.ge.prod cn).weak (by dsimp only [n];omega)).add ((en.prod bz).weak (by omega))
 rw[rshape] at z
 have u:=(((qa.prod (vn.power 2)).power 2).prod vn).up z
 dsimp only [n] at u
 omega

def Contact64 (x:L) (V:G) (a H ρ τ y:ℤ):Prop:=
 8≤τ→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→8*a+20*ρ-8*τ+12*y<4*a→
 ∀ j:ℤ,Ge x (∂ V) j→
  4*j≤8*a+20*ρ-8*τ+12*y ∧ (1≤j→8≤8*a+20*ρ-8*τ+12*y)

private theorem move64 {x:L} {m:ℤ} {v e:G}
 (hn:0<m) (eq:m= -ord x (v+e)) (ge:Ge x e 0):At x v (-m):=by
 have u:At x (v+e) (-m):=by
  refine ⟨?_,by omega⟩
  intro h;rw[h,general_ord_zero] at eq;omega
 have a:=u.plus ge (by omega)
 rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at a

private theorem native64 (G₀:PlaceInputs D p q r) (x:L)
 (a H ρ τ y θ m:ℤ)
 (ba:At x (pol (D.gj 2)) a) (ca:At x (pol (D.gj 1)) (H+y))
 (qa:At x (pol q) θ) (data:NativeFlatBetaData S p q r)
 (ha:0≤a) (hw:2*θ=a+H-y+8*τ)
 (val:0<m→At x (ext (planeValue S)) (-m))
 (low:8≤τ→a<4*(2*τ-ρ-y)→a-H-y<2*(2*τ-ρ-y)→2*τ-ρ-y≤m):
 Contact64 x (zv S) a H ρ τ y:=by
 intro step lo hi small j dv
 have p:=low step lo hi
 have even:Ge x (∂ (zv S)) (if j=1 then 2 else j):=by
  split_ifs with h
  ·by_cases z:∂ (zv S)=0
   ·exact Or.inl z
   have atv:At x (∂ (zv S)) (ord x (∂ (zv S))):=⟨z,rfl⟩
   have dz:∂ (∂ (zv S))=0:=by
    rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative,
     rationalDerivative_extend,rationalDerivative_algebraMap,B6407ExteriorHasse.derivative_comp_square,map_zero,map_zero]
   have u:=atv.even (Or.inl dz)
   have hh:=dv.low z
   exact Or.inr (by omega)
  exact dv
 rw[zv,pol,←map_mul,rationalDerivative_extend,native_plane_coefficient_derivative] at even
 have lim:=compare64 (r:=pol r) ba ca (gePol62 x (D.gj 0)) (val (by omega))
  qa (by simpa only [pol,map_mul,map_pow] using congrArg ext data.centre)
  (coefficient62 x 2 1 q G₀.qSquare S) (coefficient62 x 1 0 r G₀.rSquare S)
  even (gePol62 x _) (by omega) (by omega)
 split_ifs at lim<;>omega

theorem exterior64 (G₀:PlaceInputs D p q r) (x:L) (liftY:L[X])
 (B:BetaExteriorOrders (leadingOrder D x) (middleExteriorOrder D x)
   (ROrder d x) (tauOrder d x) (sourceOrder d x) (po q x)
   (ord x (ext d.rootK)) (-ord x (ext (planeValue S)+algebraMap L[X] G liftY))):
 Contact64 x (zv S) (leadingOrder D x) (middleExteriorOrder D x)
   (ROrder d x) (tauOrder d x) (sourceOrder d x):=by
 intro big
 have y:=B.source_unit_at_denominator_root (by omega)
 have w:=B.wronskian_order
 refine native64 G₀ x _ _ _ _ _ _ (-ord x (ext (planeValue S)+algebraMap L[X] G liftY)) (po_at x _ D.g2_ne_zero)
   ((po_at x _ G₀.middle).scale (by rw[y,add_zero];rfl))
   (po_at x _ G₀.qNonzero) d B.leading_nonnegative w ?_ ?_ big
 ·intro pos
  apply move64 pos rfl
  right;rw[ord_algebraMap];positivity
 intro _ lo hi
 rcases B.minimum_alternative with h|h|h<;>omega

private theorem simple64 (i:I):
  Ndom≠0∧Ndom.rootMultiplicity (BinaryIRSProfile.domain i)=1:=by
 obtain ⟨line,mu,_⟩:=locator_structure
 have dn:Ndom.derivative≠0:=by rw[line];exact C_ne_zero.mpr mu
 have nn:Ndom≠0:=fun z=> dn (by rw[z,derivative_zero])
 have d:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero Ndom
  (BinaryIRSProfile.domain i) dn
 rw[line,rootMultiplicity_C] at d
 have p:=(rootMultiplicity_pos nn).mpr (locator_root i)
 exact ⟨nn,by omega⟩

theorem node64 (G₀:PlaceInputs D p q r) (i:I) (liftY:K[X])
 (B:BetaNodeOrders (D.k i) (nodeLeading D i) (nodeMiddle D i)
   (nodeROrder d i) (nodeTau d i) (d.source.rootMultiplicity (BinaryIRSProfile.domain i))
   (q.rootMultiplicity (BinaryIRSProfile.domain i)) (ord (BinaryIRSProfile.domain i) d.rootK)
   (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))):
 Contact64 (nativeDomainEmbedding i) (zv S) (nodeLeading D i) (nodeMiddle D i)
   (nodeROrder d i) (nodeTau d i) (d.source.rootMultiplicity (BinaryIRSProfile.domain i)):=by
 intro big
 let x:=BinaryIRSProfile.domain i
 have y:=B.source_order.trans (ite_eq_left (by omega))
 have atp (f:K[X]) (fn:f≠0):At (nativeDomainEmbedding i) (pol f) (f.rootMultiplicity x):=by
  apply (po_at _ _ fn).scale
  unfold po
  change ((f.map jK).rootMultiplicity (jK x):ℤ)=_
  rw[←eq_rootMultiplicity_map (jK).injective]
 have hh:nodeMiddle D i+1=((D.gj 1).rootMultiplicity x:ℤ):=by
  have nz (P:K[X]) (hn:P≠0):planeMap P≠0:=
   fun v=> hn ((IsFractionRing.injective K[X] E) (by simpa using v))
  obtain ⟨mn,ms⟩:=simple64 i
  unfold nodeMiddle
  rw[ord_div _ (nz _ G₀.middle) (nz _ mn),ord_algebraMap,ord_algebraMap,ms,Nat.cast_one]
  exact sub_add_cancel _ _
 refine native64 G₀ (nativeDomainEmbedding i) _ _ _ _ _ _ (-ord (BinaryIRSProfile.domain i) (planeValue S+planeMap liftY))
   (atp _ D.g2_ne_zero) ((atp _ G₀.middle).scale (by rw[y,hh]))
   (atp _ G₀.qNonzero) d B.leading_nonnegative B.wronskian_order ?_ ?_ big
 ·intro pos
  apply move64 (e:=pol liftY) pos
  ·have hn:planeValue S+planeMap liftY≠0:=by
    intro z;rw[z,general_ord_zero] at pos;omega
   rw[pol,←map_add]
   exact congrArg Neg.neg (ord_extend jK x _ hn).symm
  exact gePol62 _ _
 intro _ lo hi
 have hc:0≤betaContactConstant (D.k i):=by unfold betaContactConstant;split_ifs<;>decide
 rcases B.third_term_alternative with h|h|h<;>omega

variable {x:L} {A T V W J:G} {a H ρ τ y θ:ℤ}
theorem Ready.test64 (B:Ready x A T V W J a ρ τ y θ)
 (ha:0≤a) (hy:0≤y) (ht:8≤τ) (tp:0≤tt θ τ y) (d:-12≤8*a+20*ρ-8*τ)
 (ys:y≤1):
 Test x A T V W J (zz a ρ τ y) (tt θ τ y) (levelBudget64 a ρ τ y (tt θ τ y)):=by
 apply B _ tp
 all_goals simp only [levelBudget64,tt,zz] at tp ⊢ <;> omega

theorem Ready.law64 (B:Ready x A T V W J a ρ τ y θ)
 (D₁:Tape A T) (contact:Contact64 x V a H ρ τ y)
 (ha:0≤a) (hy:0≤y) (ht:8≤τ) (tp:0≤tt θ τ y) (d:-12≤8*a+20*ρ-8*τ)
 (ys:y≤1):
 Law64 D₁.j a H ρ τ y (tt θ τ y) (D₁.fee x):=by
 let z:=zz a ρ τ y
 let t:=tt θ τ y
 let b:=levelBudget64 a ρ τ y t
 have C:Test x A T V W J z t b:=B.test64 ha hy ht tp d ys
 have fl:=D₁.fl C.af C.tf
 have R (h:2≤D₁.j):Test x D₁.R T (V+A) (W+D₁.R) J (root1 z t) t b:=
  C.shift (D₁.az (by omega)) (D₁.rr h) (by
   have p:=fl.az (by omega)
   have q:=fl.sz h
   unfold root1;omega)
 have U (h:3≤D₁.j):Test x D₁.U T (V+A+D₁.R) (W+D₁.R+D₁.U) J (root2 z t) t b:=
  (R (by omega)).shift (D₁.rz h) (D₁.uu h) (by
   have p:=fl.rz h
   have q:=fl.sz (by omega)
   unfold root2 root1;omega)
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·intro e;rw[D₁.f0 e];exact C.logA (D₁.a e)
 ·intro e h;rw[D₁.f1 e];exact C.logT (D₁.s e) h
 ·intro e;rw[D₁.f2 e];exact (R e.ge).logA (D₁.r e)
 ·intro e;rw[D₁.f3 e];exact (U e.ge).logA (D₁.u e)
 ·intro h lo hi sm
  have e:=C.der2
  rw[D₁.sz h,zero_mul,zero_add,mul_comm] at e
  exact (contact ht lo hi sm _ (e.left C.tf)).1
 ·intro h lo hi sm low b3 t3 s3
  change 3≤t at t3
  change 3≤t+root1 z t at s3
  have e:=(R (by omega)).mark (D₁.rz h) (by omega) b3
  rw[rationalDerivative_add,D₁.az (by omega),add_zero] at e
  exact (not_le_of_gt low) ((contact ht lo hi sm _ e).2 le_rfl)
 intro h lo hi sm low b3 t3 s3
 change 3≤t at t3
 change 3≤t+root2 z t at s3
 have e:=(U (by omega)).mark (D₁.uz h) (by omega) b3
 rw[rationalDerivative_add,rationalDerivative_add,D₁.az (by omega),D₁.rz (by omega),add_zero,add_zero] at e
 exact (not_le_of_gt low) ((contact ht lo hi sm _ e).2 le_rfl)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaExterior63

section UnitBetaEarlyRule68
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false

/-- The first two tests of the derivative tower only depend on parity.
At the next step it suffices to know both input orders are even. -/
structure EarlyFloor68 (l:ℕ) (z t φ:ℤ) : Prop where
 first : l = 0 → -(z%2) ≤ φ
 firstEven : 1 ≤ l → z%2 = 0
 second : l = 1 → -(t%2) ≤ φ
 secondEven : 2 ≤ l → t%2 = 0

theorem early_shift68 {l:ℕ} {z t φ n:ℤ}
 (f:Floor60 l (z-6*n) (t-4*n) φ) : EarlyFloor68 l z t φ := by
 have a : (z-6*n)%2 = z%2 := by omega
 have b : (t-4*n)%2 = t%2 := by omega
 exact ⟨fun h => by simpa only [a] using f.a h,
        fun h => by simpa only [a] using f.az h,
        fun h => by simpa only [b] using f.s h,
        fun h => by simpa only [b] using f.sz h⟩

variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}

/-- No divisibility condition on the denominator order is needed here. -/
theorem early_lower68 (c:g^4=Ndom.coeff 1) (qn:q≠0) (L₁:Lab d g) (x:L) :
 EarlyFloor68 L₁.j (zz (leadingOrder D x) (ROrder d x) (tauOrder d x) (sourceOrder d x))
 (tt (po q x) (tauOrder d x) (sourceOrder d x)) (L₁.fee x) := by
 have ha:At x (pol (D.gj 2)) (leadingOrder D x):=po_at _ _ D.g2_ne_zero
 have hs:At x (pol d.source) (sourceOrder d x):=po_at _ _ (sn d)
 have hd:At x (pol d.d) (tauOrder d x):=po_at _ _ d.d_ne
 have he:=po_at x _ d.e_ne
 refine early_shift68 (n:=po d.e x) (L₁.fl ?_ ?_)
 · exact (((ha.prod hs).prod (ra d x)).quot (((he.power 3).prod hd).power 2)).scale (by unfold zz;omega)
 · exact ((hs.prod (po_at x _ qn)).quot ((((ga x c).prod (he.power 2)).prod
     (hd.power 2)).power 2)).scale (by unfold tt;omega)

def EarlyReady68 (a ρ τ y t:ℤ) : Prop :=
 0 < τ ∧ 0 ≤ t ∧ 0 ≤ levelBudget64 a ρ τ y t ∧ 2 ≤ a+ρ+6*τ

structure EarlyLaw68 (l:ℕ) (z t b φ:ℤ) : Prop where
 parity : (z < 0 → z%2 = 0) ∧ (t+z < 0 → (t+z)%2 = 0)
 first : l = 0 → fee64 z t b ≤ φ
 second : l = 1 → z < 0 → min (b-1) t-z-t ≤ φ
 shifted : 2 ≤ l →
   (root1 z t < 0 → root1 z t%2 = 0) ∧
   (t + root1 z t < 0 → (t + root1 z t)%2 = 0)

theorem Ready.early68 {x:L} {A T V W J:G} {a ρ τ y θ:ℤ}
 (B:Ready x A T V W J a ρ τ y θ) (L₁:Tape A T)
 (hy:0≤y) (hr:EarlyReady68 a ρ τ y (tt θ τ y)) :
 EarlyLaw68 L₁.j (zz a ρ τ y) (tt θ τ y)
   (levelBudget64 a ρ τ y (tt θ τ y)) (L₁.fee x) := by
 let z:=zz a ρ τ y
 let t:=tt θ τ y
 let b:=levelBudget64 a ρ τ y t
 obtain ⟨_,ht,hb,hp⟩:=hr
 have C:Test x A T V W J z t b := by
  refine B _ ht hb ?_ ?_ ?_ hy hp
  all_goals simp only [b,levelBudget64,t,tt,z,zz] <;> omega
 have f:=L₁.fl C.af C.tf
 refine ⟨C.parity,?_,?_,?_⟩
 · intro h
   rw [L₁.f0 h]
   exact C.logA (L₁.a h)
 · intro h neg
   rw [L₁.f1 h]
   exact C.logT (L₁.s h) neg
 · intro h
   have R : Test x L₁.R T (V+A) (W+L₁.R) J (root1 z t) t b :=
     C.shift (L₁.az (by omega)) (L₁.rr h) (by
       have p:=f.az (by omega)
       have q:=f.sz h
       unfold root1
       omega)
   exact R.parity

end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
/-- At the two early levels, parity is available even when the
ordinary full tower cannot yet be used. Further down only the
parity conditions, independent of the fee, are required. -/
structure EarlyInfo68 (j:ℕ) (a ρ τ y t φ:ℤ):Prop where
 floor : EarlyFloor68 j (zz a ρ τ y) t φ
 law : EarlyReady68 a ρ τ y t →
   EarlyLaw68 j (zz a ρ τ y) t (levelBudget64 a ρ τ y t) φ

def CheckTape68 (p:Mix) (r:Rate) (h:ℤ) (l j:ℕ):Prop:=
 ∀ {k:ℕ} {a H ρ τ y t φ i m:ℤ},Site k l a H ρ τ y t φ i m → h∣τ →
 Pole65 a ρ τ → EarlyInfo68 j a ρ τ y t φ →
 r.den*(a%2)+r.pen k a≤
 p.eval (8*a+20*ρ-8*τ) H a y τ (excess65 h τ) φ+r.node k+(r.i*i+r.m*m)

def TotalTape68 (h:ℤ) (l j:ℕ) (W n0 n1 v den E i m:ℤ):Prop:=
 ∃ A R H Y₀ S U C B:ℤ,Bounds W A R H Y₀ S U C B ∧
  ∀ (p:Mix) (r:Rate),CheckTape68 p r h l j→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m

end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaEarlyRule68

section UnitBetaLocal0Step63
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowFour68_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))+6494277:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f24 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f25 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f26 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f27 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))+6494277) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f21
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f21 hh2
   ·rcases lt_or_ge (τ/4) (1) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f24.2 hh2 hh3
    ·rcases lt_or_ge t (2) with hh4|hh4
     ·rcases f20 with f20|f20|f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f20 f24.1 hh3
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh6|hh6
       ·rcases lt_or_ge ρ (2) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f14 f19.2 f20 f27.2 f6.1 hh6 hh7
        ·rcases lt_or_ge (τ/4) (2) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 f13 f19.2 f24.2 f27.2 f6.1 f7 hh6 hh7 hh9
         ·rcases f17 with f17|f17|f17
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f24.1 hh9
          ·rcases lt_or_ge (τ/2) (5) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh11
           ·rcases lt_or_ge (τ/4) (3) with hh12|hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f24.2 hh11 hh12
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh13|hh13
             ·rcases lt_or_ge ρ (5) with hh14|hh14
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 f14 f19.2 f20 f27.2 f6.1 hh13 hh14
              ·rcases lt_or_ge (τ/4) (4) with hh15|hh15
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 bad f10 f13 f16 f18.2 f24.2 f5 f7 f9 hh14 hh15
               ·rcases lt_or_ge ρ (6) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 0 bad f10 f14 f16 f20 f24.1 f4.2 f6.1 f9 hh15 hh16 hh4
                ·rcases lt_or_ge τ (17) with hh17|hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 bad f10 f13 f16 f18.2 f5 f7 f9 hh16 hh17
                 ·rcases lt_or_ge (ρ) (7) with ht0|ht0
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 bad f10 f13 f16 f18.2 f20 f5 f9 hh17 ht0
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 bad f10 f13 f16 f18.2 f20 f5 f7 f9 ht0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 0 bad f10 f13 f16 f18.2 f24.1 f27.1 f4.2 f6.1 f9 hh12 hh13 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 1 bad f10 f13 f14 f17 f18.2 f20 f24.1 f5 f9 hh9
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 0 bad f10 f13 f15 f18.2 f24.1 f26.2 f27.1 f5 f6.1 f9 hh3 hh6 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 f26.1 hh4 hh7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 2 bad f10 f13 f15 f18.2 f20 f24.1 f4.2 f5 f9 hh3
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 3 bad f10 f13 f15 f18.2 f20 f24.1 f4.2 f5 f9 hh3
     ·rcases f20 with f20|f20|f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f20 f24.1 hh3
      ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 1 bad f10 f12.2 f14 f15 f18.2 f20 f24.1 f4.2 f9 hh3 hh6
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-2) with hh7|hh7
        ·rcases lt_or_ge ρ (1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 0 bad f10 f14 f16 f19.2 f20 f25.2 f4.2 f9 hh7 hh8
         ·rcases lt_or_ge (τ/4) (2) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 1 bad f10 f16 f18.2 f24.2 f25.2 f5 f6.2 f9 hh4 hh7 hh8 hh9
          ·rcases f17 with f17|f17|f17
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f24.1 hh9
           ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f17 f24.2 hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 2 bad f10 f14 f16 f18.2 f20 f24.1 f4.2 f6.2 f9 hh11 hh4
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 3 bad f10 f17 f18.2 f20 f24.1 f4.2 f5 f6.2 f9 hh4 hh9
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 2 f25.1 f27.2 hh4 hh7 hh8
         ·rcases lt_or_ge (t/2) (2) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 1 bad f10 f13 f15 f18.2 f24.1 f26.2 f27.1 f4.2 f6.1 f9 hh10 hh3 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 2 bad f10 f12.1 f16 f18.2 f20 f26.1 f27.1 f4.2 f6.2 f9 hh10 hh6 hh8
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 4 bad f10 f13 f15 f18.2 f20 f24.1 f4.2 f6.2 f9 hh3 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 5 bad f10 f13 f15 f18.2 f20 f24.1 f4.2 f6.2 f9 hh3 hh4
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 3 bad f10 f13 f15 f19.1 f19.2 f21 f4.2 f5 f9
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f19.1 hh2
   ·rcases lt_or_ge (τ/4) (1) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f24.2 hh2 hh3
    ·rcases f20 with f20|f20|f20|f20
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f20 f24.1 hh3
     ·rcases lt_or_ge (ρ/2) (1) with hh5|hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 f12.2 f14 f19.2 f20 f27.2 f6.1 hh5 hh6
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 4 f12.2 f13 f24.1 f26.2 f27.1 f6.1 hh3 hh5 hh6 hh7
        ·rcases lt_or_ge (ρ/2) (0) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 6 bad f10 f12.2 f15 f18.2 f20 f21 f24.1 f4.2 f9 hh3 hh8
         ·rcases lt_or_ge (a+y+ρ-2*τ) (-4) with hh9|hh9
          ·rcases lt_or_ge (excess65 4 τ) (3) with hh10|hh10
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-2) with hh11|hh11
            ·rcases lt_or_ge (τ/4) (2) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 3 bad f10 f14 f16 f19.2 f24.2 f25.2 f26.1 f5 f6.2 f9 hh11 hh12 hh7
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f16 f24.1 hh10 hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f25.1 hh11 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 2 bad f10 f12.2 f13 f18.2 f20 f27.1 f4.2 f6.2 f9 hh10 hh5 hh6
          ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 3 f26.1 f27.2 hh10 hh7 hh9
           ·rcases lt_or_ge (t/2) (2) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 4 bad f10 f13 f15 f18.2 f24.1 f26.2 f27.1 f4.2 f6.1 f9 hh10 hh11 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 3 bad f10 f12.1 f16 f18.2 f20 f26.1 f4.2 f6.2 f9 hh11 hh8 hh9
      ·rcases lt_or_ge (τ/4) (2) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 7 bad f10 f12.1 f13 f16 f18.2 f24.2 f5 f7 f9 hh5 hh6
       ·rcases f17 with f17|f17|f17
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f24.1 hh6
        ·rcases lt_or_ge (τ/2) (5) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh8
         ·rcases lt_or_ge (τ/4) (3) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f24.2 hh8 hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-9) with hh10|hh10
           ·rcases lt_or_ge τ (13) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f14 f19.2 f25.2 f7 hh10 hh11
            ·rcases lt_or_ge (τ/2) (7) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f11.2 hh11 hh12
             ·rcases lt_or_ge (τ/4) (4) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f11.1 f24.2 hh12 hh13
              ·rcases lt_or_ge ρ (6) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk12 0 bad f10 f16 f18.2 f20 f21 f24.1 f4.2 f9 hh13 hh14
               ·rcases lt_or_ge τ (17) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 bad f10 f13 f16 f18.2 f5 f7 f9 hh14 hh15
                ·rcases lt_or_ge (ρ) (7) with ht0|ht0
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 bad f10 f13 f16 f18.2 f20 f5 f9 hh15 ht0
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 bad f10 f13 f16 f18.2 f20 f5 f7 f9 ht0
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 5 bad f10 f13 f16 f18.2 f24.1 f25.1 f26.2 f5 f6.1 f9 hh10 hh11 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 4 bad f10 f16 f18.2 f20 f21 f24.1 f26.1 f4.2 f6.2 f9 hh11 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 1 bad f10 f13 f14 f17 f18.2 f20 f24.1 f5 f9 hh6
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 2 bad f10 f13 f15 f18.2 f20 f24.1 f4.2 f5 f9 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 3 bad f10 f13 f15 f18.2 f20 f24.1 f4.2 f5 f9 hh3

private theorem rowFour68_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))+3136755:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 ≤ m:=s.hit rfl h₀ h₁ h₂ h₃ lev.1 lev.2
 have hard (h₀:8 ≤ τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard lev.2 h₀ (.inl ⟨rfl,h₁⟩)).odd lev.1 h₂
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f24 : 0 ≤ 1-a ∨ 0 ≤ -H ∨ 0 ≤ 3-τ ∨ 0 ≤ i-1 := by clear * - pay;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f30 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 have f34 : 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t ∧ 0 ≤ -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t) := by clear * - hrz;omega
 have f35 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ 7-τ ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4) ∧ 0 ≤ 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2) := by clear * - hard d;omega
 have f36 : 0 ≤ τ-(5) ∨ 0 ≤ (3)-τ ∨ 0 ≤ a-(4) ∨ 0 ≤ (2)-a ∨ 0 ≤ ρ-(1) ∨ 0 ≤ (-1)-ρ ∨ 0 ≤ H-(5) ∨ 0 ≤ (3)-H ∨ 0 ≤ m-1 := by clear * - hit;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))+3136755) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases lt_or_ge t (0) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f18.1 f6.1 f7 hh1
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 f25 hh2
   ·rcases lt_or_ge a (2) with hh3|hh3
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f8 hh2 hh3 hh4
     ·rcases f19 with f19|f19
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 5 bad f10 f13 f15 f19.1 f19.2 f5 f6.2 f9 hh1 hh4
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f19.1 hh6
       ·rcases lt_or_ge (τ/4) (1) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f30.2 hh6 hh8
        ·rcases lt_or_ge t (1) with hh10|hh10
         ·rcases lt_or_ge ρ (2) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 4 f13 f19.2 f30.1 f6.1 hh10 hh11 hh2 hh8
          ·rcases lt_or_ge τ (6) with hh13|hh13
           ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh14|hh14
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f19.2 f33.2 f7 hh1 hh11 hh13 hh14
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 5 bad f10 f13 f15 f18.2 f30.1 f33.1 f5 f6.1 f9 hh10 hh14 hh8
           ·rcases lt_or_ge (τ/4) (2) with hh14|hh14
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 f30.2 hh13 hh14
            ·rcases f17 with f17|f17|f17
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f30.1 hh14
             ·rcases lt_or_ge (τ/2) (5) with hh16|hh16
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh16
              ·rcases lt_or_ge (τ/4) (3) with hh17|hh17
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f30.2 hh16 hh17
               ·rcases lt_or_ge ρ (5) with hh18|hh18
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 5 f13 f19.2 f30.1 f6.1 hh10 hh17 hh18 hh2
                ·rcases lt_or_ge (τ/2) (7) with hh19|hh19
                 ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh20|hh20
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 6 f11.2 f19.2 f33.2 f7 hh1 hh18 hh19 hh20
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 6 bad f10 f13 f16 f18.2 f30.1 f33.1 f5 f6.1 f9 hh10 hh17 hh20
                 ·rcases lt_or_ge (τ/4) (4) with hh20|hh20
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f11.1 f30.2 hh19 hh20
                  ·rcases lt_or_ge ρ (7) with hh21|hh21
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 7 f13 f19.2 f30.1 f6.1 hh10 hh2 hh20 hh21
                   ·rcases lt_or_ge (τ/4) (5) with hh22|hh22
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 6 bad f10 f13 f16 f18.2 f30.2 f5 f7 f9 hh21 hh22
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 8 bad f10 f13 f16 f19.2 f30.1 f5 f6.1 f9 hh10 hh2 hh22
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 9 bad f10 f13 f17 f30.1 f4.2 f6.1 f9 hh10 hh14 hh2 hh3
         ·rcases lt_or_ge (t/2) (1) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 f32.2 hh10 hh11
          ·rcases lt_or_ge (a+y+ρ-2*τ) (-4) with hh12|hh12
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-2) with hh13|hh13
            ·rcases lt_or_ge ρ (2) with hh14|hh14
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f19.2 f31.2 hh13 hh14 hh2 hh3
             ·rcases lt_or_ge H (3) with hh16|hh16
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh17|hh17
               ·rcases f17 with f17|f17|f17
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 f17 f19.2 f32.1 f33.2 f6.2 hh11 hh16 hh17 hh2
                ·rcases lt_or_ge (τ/2) (5) with hh19|hh19
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh19
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 7 bad f10 f11.1 f16 f18.2 f32.1 f4.2 f6.2 f9 hh11 hh19 hh2 hh3
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 10 bad f10 f17 f18.2 f32.1 f4.2 f6.2 f9 hh11 hh14 hh2 hh3
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 8 bad f10 f16 f18.2 f32.1 f33.1 f4.2 f6.2 f9 hh11 hh14 hh17 hh3
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 4 bad f10 f16 f18.2 f4.2 f5 f9 hh14 hh16 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f31.1 hh12 hh13
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 9 bad f10 f15 f18.2 f30.1 f32.1 f4.2 f6.2 f9 hh11 hh12 hh3 hh8
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 f3.1 f4.2 hh3 hh4
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 4 f13 f18.1 f32.2 f6.1 hh3 hh5
      ·rcases f19 with f19|f19
       ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 11 bad f10 f15 f18.1 f19.1 f32.1 f4.2 f6.2 f9 hh2 hh5 hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 5 f31.2 hh7 hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (4) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 10 bad f10 f13 f15 f19.2 f31.1 f34.1 f4.2 f6.1 f8 f9 hh8 hh9
          ·rcases f21 with f21|f21
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f21
           ·rcases lt_or_ge t (4) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 12 bad f10 f13 f15 f19.2 f34.2 f4.2 f6.1 f8 f9 hh11 hh9
            ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 7 bad f10 f15 f19.1 f19.2 f21 f4.2 f6.2 f9 hh11 hh12
             ·rcases lt_or_ge ρ (-3) with hh13|hh13
              ·rcases lt_or_ge (a/2) (5) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 6 f3.1 f4.2 f8 hh12 hh13 hh14
               ·rcases lt_or_ge t (5) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 f13 f18.1 f3.2 f4.1 f6.1 hh14 hh15
                ·rcases lt_or_ge (t/2) (3) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 f32.2 hh15 hh16
                 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh17|hh17
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 13 bad f10 f15 f19.1 f19.2 f21 f32.1 f4.2 f6.2 f9 hh16 hh17
                  ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (4) with hh18|hh18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 11 bad f10 f15 f18.1 f19.1 f32.1 f33.2 f4.2 f6.2 f9 hh16 hh17 hh18
                   ·rcases lt_or_ge H (0) with hh19|hh19
                    ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (5) with hh20|hh20
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 3 f18.1 f19.1 f21 f31.2 f33.1 f6.2 hh18 hh19 hh20
                     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh21|hh21
                      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 7 f19.2 f21 f31.1 f8 hh20 hh21
                      ·rcases lt_or_ge (ρ) (-7) with ht0|ht0
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 5 bad f10 f13 f15 f19.1 f19.2 f21 f4.2 f9 ht0
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 6 bad f10 f13 f15 f19.1 f19.2 f4.2 f9 hh21 ht0
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 7 bad f10 f15 f19.1 f19.2 f21 f4.2 f9 hh17 hh19
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 8 bad f10 f15 f19.1 f19.2 f4.2 f6.2 f9 hh11 hh12 hh13
       ·rcases f20 with f20|f20|f20|f20
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f20
        ·rcases lt_or_ge (τ/4) (1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 10 f19.1 f30.2 hh8
         ·rcases lt_or_ge (ρ/2) (0) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 14 bad f10 f12.2 f15 f18.2 f20 f30.1 f4.2 f9 hh2 hh8 hh9
          ·rcases f24 with f24|f24|f24|f24
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f24 hh3
           ·rcases lt_or_ge (a+y+ρ-2*τ) (-3) with hh11|hh11
            ·rcases lt_or_ge ρ (1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 8 f19.2 f20 f24 hh11 hh12
             ·rcases lt_or_ge (τ/4) (2) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 4 f24 f30.2 f32.1 f6.2 hh11 hh12 hh13 hh5
              ·rcases f17 with f17|f17|f17
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f30.1 hh13
               ·rcases lt_or_ge (τ/2) (5) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh15
                ·rcases lt_or_ge (τ/4) (3) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f30.2 hh15 hh16
                 ·rcases lt_or_ge ρ (4) with hh17|hh17
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 9 bad f10 f16 f18.2 f20 f24 f30.1 f4.2 f9 hh16 hh17
                  ·rcases lt_or_ge (τ/4) (4) with hh18|hh18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 6 bad f10 f16 f18.2 f3.2 f30.2 f32.1 f4.2 f6.2 f9 hh17 hh18 hh4 hh5
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 7 bad f10 f16 f18.2 f20 f3.2 f30.1 f32.1 f4.2 f6.2 f9 hh18 hh4 hh5
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 15 bad f10 f13 f17 f18.2 f20 f3.2 f30.1 f9 hh13 hh3 hh4
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 9 f31.2 hh11 hh12
             ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh14|hh14
              ·rcases lt_or_ge (a/2) (2) with hh15|hh15
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk18 0 bad f10 f15 f18.2 f3.1 f30.1 f31.1 f32.1 f4.2 f6.2 f9 hh12 hh15 hh5 hh8
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk18 1 bad f10 f13 f15 f18.2 f3.2 f30.1 f31.1 f33.2 f6.1 f9 hh12 hh14 hh15 hh8
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 12 bad f10 f12.1 f13 f15 f16 f18.2 f33.1 f4.2 f6.2 f9 hh14 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 11 f24 f30.1 hh8
           ·rcases lt_or_ge a (3) with hh11|hh11
            ·rcases lt_or_ge ρ (1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 1 f30.1 hh11 hh12 hh2 hh8
             ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 5 f11.2 f19.2 f32.1 f33.2 hh12 hh13 hh14 hh3 hh5
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 8 bad f10 f15 f18.2 f24 f3.2 f30.1 f33.1 f6.2 hh11 hh12 hh14 hh4 hh8
              ·rcases lt_or_ge (τ/4) (2) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f11.1 f30.2 hh13 hh14
               ·rcases f17 with f17|f17|f17
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f30.1 hh14
                ·rcases lt_or_ge (τ/4) (3) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f17 f30.2 hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 9 bad f10 f16 f18.2 f24 f3.2 f30.1 f32.1 f6.2 hh11 hh16 hh2 hh4 hh5
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 16 bad f10 f13 f17 f18.2 f20 f24 f3.2 f30.1 hh14 hh3 hh4
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·rcases lt_or_ge ρ (1) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 f3.1 f30.1 f4.2 hh12 hh13 hh2 hh8
              ·rcases lt_or_ge τ (6) with hh14|hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 8 f19.2 f32.1 f33.2 hh11 hh13 hh14 hh15 hh5
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 10 bad f10 f15 f18.2 f24 f3.1 f30.1 f33.1 f4.2 f6.2 hh12 hh13 hh15 hh8
               ·rcases lt_or_ge (τ/4) (2) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 f30.2 hh14 hh15
                ·rcases f17 with f17|f17|f17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f30.1 hh15
                 ·rcases lt_or_ge (τ/2) (5) with hh17|hh17
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh17
                  ·rcases lt_or_ge (τ/4) (3) with hh18|hh18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f30.2 hh17 hh18
                   ·rcases lt_or_ge ρ (4) with hh19|hh19
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 f3.1 f30.1 f4.2 hh12 hh18 hh19 hh2
                    ·rcases lt_or_ge (τ/4) (4) with hh20|hh20
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 13 bad f10 f16 f18.2 f24 f30.2 f32.1 f4.2 f6.2 hh11 hh19 hh20 hh5
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 14 bad f10 f16 f18.2 f20 f24 f30.1 f32.1 f4.2 f6.2 hh11 hh20 hh5
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 8 bad f10 f13 f17 f18.2 f20 f24 f4.2 hh11 hh14
             ·rcases lt_or_ge (excess65 4 τ) (2) with hh13|hh13
              ·rcases lt_or_ge t (3) with hh15|hh15
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 17 f16 f19.2 f20 f3.2 f32.1 f33.2 f4.1 f6.1 hh12 hh13 hh16 hh5
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 11 bad f10 f13 f15 f18.2 f24 f3.2 f30.1 f33.1 f6.1 hh12 hh15 hh16 hh8
               ·rcases lt_or_ge (t/2) (2) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 12 f32.2 hh15 hh16
                ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk18 2 bad f10 f11.2 f12.1 f16 f18.2 f24 f3.2 f32.1 f4.2 f6.2 hh12 hh16 hh17 hh9
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 f11.1 f16 hh13 hh17
              ·rcases lt_or_ge τ (5) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 10 bad f10 f13 f18.2 f20 f24 f3.2 f4.1 hh12 hh13 hh14
               ·rcases lt_or_ge (τ/2) (3) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 f11.2 hh14 hh15
                ·rcases lt_or_ge (τ/4) (2) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f11.1 f30.2 hh15 hh16
                 ·rcases f17 with f17|f17|f17
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f30.1 hh16
                  ·rcases lt_or_ge (τ/4) (3) with hh18|hh18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f17 f30.2 hh18
                   ·rcases lt_or_ge (ρ) (4) with ht0|ht0
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 18 bad f10 f16 f18.2 f20 f24 f3.2 f30.1 f4.2 hh12 hh18 ht0
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 11 bad f10 f13 f16 f18.2 f20 f24 f3.2 f4.1 hh12 ht0
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 12 bad f10 f13 f17 f18.2 f20 f24 f3.2 hh11 hh12 hh14
        ·rcases lt_or_ge (τ/2) (1) with ht0|ht0
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f19.1 ht0
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 15 bad f10 f11.1 f13 f15 f18.2 f20 f32.1 f4.2 f6.2 f9 hh5 ht0
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 13 bad f10 f13 f15 f18.2 f19.1 f20 f3.2 f4.2 f9 hh4
 ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh1|hh1
  ·rcases f19 with f19|f19
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f25.2
   ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh3|hh3
    ·rcases lt_or_ge (t/2) (1) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f19.2 f25.1 f32.2 f6.1 f7 hh5
     ·rcases lt_or_ge τ (5) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 9 f14 f19.2 f32.1 f33.2 f7 hh3 hh5 hh6
      ·rcases lt_or_ge (τ/2) (3) with hh7|hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 f11.2 hh6 hh7
       ·rcases lt_or_ge (τ/4) (2) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f11.1 f30.2 hh7 hh8
        ·rcases f17 with f17|f17|f17
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f30.1 hh8
         ·rcases lt_or_ge (τ/2) (5) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh10
          ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f30.2 hh10 hh11
           ·rcases f35 with f35|f35|f35|f35
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 16 bad f10 f16 f18.2 f25.1 f30.1 f32.1 f35 f5 f6.2 f9 hh11 hh5
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f17 f35
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 17 bad f10 f14 f16 f18.2 f25.1 f30.1 f34.2 f35 f4.2 f6.2 f9 hh11
            ·rcases lt_or_ge ((t+(a+y+ρ-2*τ+t)/2)/4) (-1) with hh13|hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 12 bad f10 f14 f16 f18.2 f25.1 f32.1 f34.1 f35.2 f5 f6.2 f9 hh13 hh5
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 13 bad f10 f14 f16 f18.2 f25.1 f30.1 f34.2 f35.1 f4.2 f6.2 f9 hh11 hh13
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 14 bad f10 f14 f17 f18.2 f25.1 f30.1 f5 f7 f9 hh8
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 10 f33.1 f34.1 hh1 hh3
  ·rcases lt_or_ge (τ/4) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 10 f25.2 f30.2 hh2
   ·rcases f24 with f24|f24|f24|f24
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 18 bad f10 f14 f15 f18.2 f24 f30.1 f34.2 f4.2 f6.2 f9 hh1 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 19 bad f10 f15 f18.2 f24 f25.1 f30.1 f34.2 f5 f6.2 f9 hh1 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 11 f24 f30.1 hh2
    ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36|f36
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 19 bad f10 f14 f16 f18.2 f24 f25.1 f34.2 f36 f4.2 f6.2 hh1
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 13 f30.1 f36 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 9 bad f10 f14 f15 f16 f18.2 f24 f25.1 f36 f4.2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 20 bad f10 f14 f15 f18.2 f24 f30.1 f34.2 f36 f4.2 f6.2 hh1 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 21 bad f10 f15 f18.2 f24 f25.1 f30.1 f34.2 f36 f4.2 f6.2 hh1 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 15 bad f10 f14 f15 f18.2 f24 f25.1 f30.1 f36 f4.2 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 10 bad f10 f14 f15 f16 f18.2 f24 f25.1 f36 f4.2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 22 bad f10 f15 f18.2 f24 f25.1 f30.1 f34.2 f36 f4.2 f6.2 hh1 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 23 bad f14 f15 f18.2 f24 f25.1 f30.1 f34.2 f36 f4.2 f6.2 hh1 hh2

private theorem rowFour68_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have hp:=s.double63
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f34 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f37 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 16 bad f10 f13 f14 f15 f19.1 f19.2 f25.1 f25.2 f5 f9
  ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f19.1 hh3
   ·rcases lt_or_ge (τ/4) (1) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f34.2 hh3 hh4
    ·rcases lt_or_ge (t/2) (1) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 11 f13 f19.2 f36.2 f6.1 f7 hh5
     ·rcases lt_or_ge ρ (2) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 f14 f25.1 f34.1 hh4 hh6
      ·rcases lt_or_ge (τ/4) (2) with hh7|hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 14 bad f10 f16 f18.2 f25.1 f25.2 f34.2 f36.1 f5 f6.2 f9 hh5 hh6 hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 15 bad f10 f14 f16 f18.2 f25.1 f25.2 f34.1 f36.1 f5 f6.2 f9 hh5 hh7
 ·rcases lt_or_ge (t/2) (1) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 12 f13 f18.1 f25.1 f36.2 f6.1 hh1
  ·rcases f19 with f19|f19
   ·rcases f21 with f21|f21
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f21
    ·rcases lt_or_ge (ρ/2) (-1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 20 bad f10 f12.2 f13 f15 f19.1 f19.2 f21 f26 f4.2 f9 hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 16 bad f10 f15 f18.1 f19.1 f21 f26 f36.1 f37.2 f4.2 f6.2 f9 hh1 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 17 bad f10 f12.1 f13 f15 f19.1 f19.2 f26 f37.1 f4.2 f6.2 f9 hh4 hh5
   ·rcases f20 with f20|f20|f20|f20
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f20
    ·rcases lt_or_ge (τ/4) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 10 f19.1 f34.2 hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh5|hh5
      ·rcases lt_or_ge ρ (2) with hh6|hh6
       ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 11 f14 f19.2 f20 f37.2 f6.1 hh6 hh8
        ·rcases lt_or_ge ρ (1) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 21 bad f10 f14 f16 f19.2 f20 f26 f35.2 f4.2 f9 hh5 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 18 bad f10 f16 f18.2 f20 f26 f35.2 f37.1 f4.2 f6.2 f9 hh5 hh8 hh9
       ·rcases lt_or_ge (τ/4) (2) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 19 bad f10 f16 f18.2 f26 f34.2 f36.1 f4.2 f5 f6.2 f9 hh1 hh6 hh8
        ·rcases f17 with f17|f17|f17
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f34.1 hh8
         ·rcases lt_or_ge (τ/2) (5) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh10
          ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f34.2 hh10 hh11
           ·rcases lt_or_ge ρ (5) with hh13|hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 22 bad f10 f14 f16 f18.2 f20 f26 f34.1 f4.2 f9 hh11 hh13
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh14|hh14
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 20 bad f10 f16 f18.2 f20 f26 f36.1 f37.2 f4.2 f5 f6.2 f9 hh1 hh14
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 21 bad f10 f16 f18.2 f20 f26 f36.1 f37.1 f4.2 f6.2 f9 hh1 hh13 hh14
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 23 bad f10 f13 f17 f18.2 f20 f25.1 f25.2.2 f34.1 f5 f9 hh8
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk18 3 bad f10 f13 f15 f18.2 f26 f34.1 f35.1 f37.2 f4.2 f6.1 f9 hh4 hh5 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 24 bad f10 f13 f15 f16 f18.2 f20 f26 f37.1 f4.2 f6.2 f9 hh6
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 25 bad f10 f13 f15 f18.2 f19.1 f20 f26 f36.1 f4.2 f6.2 f9 hh1
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 17 bad f10 f13 f15 f18.2 f19.1 f20 f26 f4.2 f5 f9

private theorem rowFour68_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))-4145881:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f23 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f24 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f26 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))-4145881) := by clear * - bad64;omega
 rcases lt_or_ge ρ (1) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 f14 f21.2 f8 hh0
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 11 bad f10 f13 f15 f19.1 f19.2 f21.1 f5 f9 hh0
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f19.1 hh2
   ·rcases lt_or_ge (τ/4) (1) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f23.2 hh2 hh3
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 13 f13 f19.2 f21.1 f25.2 f6.1 hh4
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh6|hh6
      ·rcases lt_or_ge ρ (3) with hh7|hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 12 f14 f19.2 f21.2 f25.1 f26.2 hh4 hh6 hh7
       ·rcases lt_or_ge (τ/4) (2) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 6 f19.2 f21.1 f23.2 f25.1 f26.2 hh4 hh6 hh7 hh8
        ·rcases f17 with f17|f17|f17
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f23.1 hh8
         ·rcases lt_or_ge (τ/2) (5) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh10
          ·rcases lt_or_ge (τ/4) (3) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f23.2 hh10 hh11
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-8) with hh12|hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 26 bad f10 f14 f16 f18.2 f21.2 f24.2 f25.1 f4.2 f6.2 f9 hh12 hh4
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 22 bad f10 f16 f18.2 f21.2 f23.1 f24.1 f25.1 f4.2 f6.2 f9 hh11 hh12 hh4
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 18 bad f10 f13 f14 f17 f18.2 f21.2 f23.1 f4.2 f9 hh8
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 27 bad f10 f14 f15 f18.2 f21.2 f23.1 f26.1 f4.2 f6.2 f9 hh3 hh6

private theorem rowFour68_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 ≤ l∧l ≤ 4) :
 0  ≤  294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by omega)
 have sz:=f.sz (by omega)
 have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 4 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 4 τ)-τ+4 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 4 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ H-a := by clear * - pos d;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f32 : 0 ≤ τ-4*(τ/4) ∧ 0 ≤ -(τ-4*(τ/4)) := by clear * - dv;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - az;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - sz;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)) := by clear * - hrz;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(294624*((8*a+20*ρ-8*τ))+1790318*(H)-147310*(a)-13195*(y)-1641698*(τ)+2052123*((excess65 4 τ))+9229*(i)+24774*(m)-953121*((a%2))+0) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases lt_or_ge (ρ/2) (0) with hh1|hh1
  ·rcases lt_or_ge a (3) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f12.2 f14 f8 hh1 hh2
   ·rcases lt_or_ge t (2) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 4 f13 f18.1 f6.1 hh2 hh3
    ·rcases f19 with f19|f19
     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 24 bad f10 f15 f19 f21 f33.2 f4.2 f6.2 f9 hh2 hh3 hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (2) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 13 f33.1 f35.2 hh3 hh5 hh6
       ·rcases lt_or_ge t (4) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 25 bad f10 f13 f15 f18.2 f35.1 f4.2 f6.1 f8 f9 hh6 hh7
        ·rcases lt_or_ge ρ (-2) with hh8|hh8
         ·rcases lt_or_ge a (9) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f18.2 f21 f8 hh8 hh9
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 6 f18.2 f21 hh10 hh9
           ·rcases lt_or_ge (t/2) (3) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 14 f13 f18.1 f34.2 f6.1 hh11 hh9
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (4) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 28 bad f10 f15 f19 f21 f34.1 f35.2 f4.2 f6.2 f9 hh10 hh11 hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 26 bad f10 f13 f15 f18.2 f19 f21 f35.1 f4.2 f6.2 f9 hh12
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 19 bad f10 f15 f18.2 f19 f21 f4.2 f6.2 f9 hh7 hh8
     ·rcases lt_or_ge (a/2) (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 29 bad f10 f12.2 f15 f19 f21 f3.1 f4.2 f6.2 f9 hh1 hh3 hh5
      ·rcases lt_or_ge t (3) with hh6|hh6
       ·rcases f30 with f30|f30|f30
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 30 bad f10 f12.2 f15 f18.1 f3.2 f30 f4.2 f6.1 f9 hh1 hh5 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 27 bad f10 f13 f15 f19 f21 f3.2 f30 f6.1 f9 hh5 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 28 bad f10 f13 f15 f19 f3.2 f30 f6.1 f8 f9 hh5 hh6
       ·rcases lt_or_ge (t/2) (2) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 12 f34.2 hh6 hh7
        ·rcases f30 with f30|f30|f30
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 29 bad f10 f12.2 f15 f18.1 f21 f3.2 f30 f4.2 f9 hh1 hh5
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 30 bad f10 f13 f15 f19 f21 f30 f34.1 f4.2 f6.2 f9 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 31 bad f10 f13 f15 f19 f30 f34.1 f4.2 f6.2 f8 f9 hh7
  ·rcases f19 with f19|f19
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 20 bad f10 f13 f14 f15 f19 f21 f5 f6.1 f9 hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 0 bad f10 f12.1 f13 f15 f18.2 f19 f5 f6.2 f9 hh1 hh3
   ·rcases f30 with f30|f30|f30
    ·rcases lt_or_ge τ (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 12 bad f10 f13 f15 f18.1 f21 f30 f5 f9 hh4
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 f11.2 hh4 hh5
      ·rcases lt_or_ge (τ/4) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f32.2 hh5 hh6
       ·rcases lt_or_ge (8*a+20*ρ-8*τ) (22) with hh7|hh7
        ·rcases lt_or_ge (a+y+ρ-2*τ) (-6) with hh8|hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-3) with hh9|hh9
          ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 f11.2 f18.1 f21 f33.2 f7 hh11 hh9
           ·rcases lt_or_ge (τ/4) (2) with hh12|hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f11.1 f32.2 hh11 hh12
            ·rcases f17 with f17|f17|f17
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f32.1 hh12
             ·rcases lt_or_ge (τ/2) (5) with hh14|hh14
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh14
              ·rcases lt_or_ge (τ/4) (3) with hh15|hh15
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f32.2 hh14 hh15
               ·rcases lt_or_ge ρ (6) with hh16|hh16
                ·rcases lt_or_ge (2*a+5*ρ-2*τ) (4) with hh17|hh17
                 ·rcases lt_or_ge t (1) with hh18|hh18
                  ·rcases lt_or_ge τ (13) with hh20|hh20
                   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-9) with hh21|hh21
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 15 f18.1 f21 f33.2 f7 hh20 hh21
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 7 f13 f32.1 f33.1 f6.1 hh15 hh16 hh18 hh21
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 f18.1 f30 f6.1 hh16 hh18 hh20
                  ·rcases lt_or_ge (t/2) (1) with hh19|hh19
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 f34.2 hh18 hh19
                   ·rcases lt_or_ge H (1) with hh20|hh20
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 14 f30 f34.1 f6.2 hh17 hh19 hh20
                    ·rcases lt_or_ge (τ/4) (4) with hh22|hh22
                     ·rcases lt_or_ge t (3) with hh23|hh23
                      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-3) with hh25|hh25
                       ·rcases lt_or_ge (a/2) (1) with hh26|hh26
                        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 23 bad f10 f16 f19 f21 f3.1 f32.1 f34.1 f4.2 f6.2 f9 hh15 hh19 hh26
                        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk18 4 bad f10 f16 f18.1 f21 f3.2 f32.2 f34.1 f35.2 f6.2 f9 hh19 hh22 hh25 hh26
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 8 f19 f32.1 f35.1 f6.1 hh15 hh17 hh20 hh23 hh25
                      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 1 bad f10 f16 f19 f21 f30 f32.1 f4.2 f6.2 f9 hh15 hh23
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk12 1 bad f10 f16 f18.1 f21 f30 f32.1 f4.2 f9 hh16 hh22
                 ·rcases lt_or_ge ((a + y + ρ - 2*τ + t)/4) (-3) with ht0|ht0
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 31 bad f10 f13 f16 f18.1 f32.1 f35.2 f4.2 f6.1 f9 hh15 hh17 ht0
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 0 bad f10 f13 f16 f19 f30 f32.1 f35.1 f4.2 f6.2 f9 hh15 ht0
                ·rcases lt_or_ge τ (14) with hh18|hh18
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 13 bad f10 f13 f16 f19 f5 f7 f9 hh16 hh18
                 ·rcases lt_or_ge (τ/4) (4) with hh19|hh19
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 14 f32.2 hh18 hh19
                  ·rcases lt_or_ge (ρ/2) (4) with hh21|hh21
                   ·rcases lt_or_ge ρ (7) with hh22|hh22
                    ·rcases lt_or_ge (t/2) (1) with hh23|hh23
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 9 f18.1 f30 f32.1 f34.2 f6.1 hh19 hh22 hh23
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 2 bad f10 f16 f19 f21 f30 f34.1 f4.2 f6.2 f9 hh16 hh23
                    ·rcases lt_or_ge (τ/4) (5) with hh23|hh23
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 21 bad f10 f13 f16 f19 f32.2 f5 f7 f9 hh22 hh23
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 3 bad f10 f12.2 f16 f18.1 f21 f30 f32.1 f4.2 f9 hh21 hh23
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 1 bad f10 f12.1 f13 f16 f18.1 f21 f30 f5 f9 hh21
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 22 bad f10 f13 f17 f18.1 f21 f30 f32.1 f5 f9 hh12
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 16 f33.1 hh8 hh9
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 15 f13 f18.1 f35.2 f6.1 f7 hh8 hh9
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 17 f19 f21 f32.1 hh10 hh6 hh8
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 14 f13 f19 f32.1 f34.2 f35.1 f6.1 hh11 hh6 hh7 hh9
            ·rcases lt_or_ge (ρ/2) (1) with hh12|hh12
             ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 10 f12.2 f18.1 f30 f35.2 f6.1 hh10 hh12 hh13
              ·rcases lt_or_ge (t/2) (2) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 15 f13 f19 f32.1 f34.2 f35.1 f6.1 hh13 hh14 hh6 hh7
               ·rcases lt_or_ge H (4) with hh15|hh15
                ·rcases lt_or_ge τ (5) with hh16|hh16
                 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh17|hh17
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 11 f18.1 f30 f33.2 f34.1 f6.2 hh14 hh15 hh16 hh17
                  ·rcases lt_or_ge ((a + y + ρ - 2*τ + t)/4) (1) with ht0|ht0
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 12 f33.1 f34.1 f35.2 hh14 hh17 ht0
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 1 bad f10 f15 f19 f30 f34.1 f35.1 f4.2 f6.2 f9 hh14 hh7 ht0
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 2 bad f10 f16 f19 f30 f34.1 f35.1 f4.2 f6.2 f9 hh13 hh14 hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 16 bad f10 f15 f16 f19 f21 f4.2 f9 hh10 hh15
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 3 bad f10 f12.1 f16 f19 f34.1 f4.2 f6.2 f9 hh11 hh12 hh7 hh8
        ·rcases lt_or_ge (2*a+5*ρ-2*τ) (6) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 hh7 hh8
         ·rcases lt_or_ge (t/2) (2) with hh9|hh9
          ·rcases lt_or_ge ρ (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 13 f13 f18.1 f32.1 f34.2 f6.1 hh10 hh6 hh8 hh9
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 4 bad f10 f13 f15 f16 f18.1 f34.2 f5 f6.1 f9 hh11 hh8
            ·rcases lt_or_ge (τ/4) (2) with ht0|ht0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 4 bad f10 f16 f19 f32.2 f34.1 f4.2 f6.2 f9 hh10 hh11 hh8 ht0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 5 bad f10 f13 f16 f18.1 f32.1 f34.2 f4.2 f6.1 f9 hh8 hh9 ht0
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 5 bad f10 f15 f16 f18.1 f30 f34.1 f4.2 f6.2 f9 hh8 hh9
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk12 2 bad f10 f12.1 f13 f15 f19 f21 f30 f5 f9 hh1
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk12 3 bad f10 f12.1 f13 f15 f19 f21 f30 f5 f9 hh1
 ·rcases lt_or_ge (ρ/2) (0) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 23 bad f10 f12.2 f14 f15 f18.2 f21 f4.2 f5 f9 hh1
  ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh2|hh2
   ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh3|hh3
    ·rcases lt_or_ge τ (2) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 18 f14 f18.1 f33.2 f7 hh3 hh4
     ·rcases f19 with f19|f19
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f19 hh4
      ·rcases lt_or_ge (τ/4) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 15 f32.2 hh4 hh6
       ·rcases lt_or_ge (a+y+ρ-2*τ) (-6) with hh7|hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-3) with hh8|hh8
         ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 f11.2 f14 f18.1 f33.2 f7 hh10 hh8
          ·rcases lt_or_ge (τ/4) (2) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f11.1 f32.2 hh10 hh11
           ·rcases f17 with f17|f17|f17
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f17 f32.1 hh11
            ·rcases lt_or_ge (τ/2) (5) with hh13|hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh13
             ·rcases lt_or_ge (τ/4) (3) with hh14|hh14
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f11.1 f32.2 hh13 hh14
              ·rcases lt_or_ge (8*a+20*ρ-8*τ) (16) with hh15|hh15
               ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-9) with hh16|hh16
                ·rcases lt_or_ge τ (13) with hh17|hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 19 f14 f18.1 f33.2 f7 hh16 hh17
                 ·rcases lt_or_ge (τ/2) (7) with hh18|hh18
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f11.2 hh17 hh18
                  ·rcases lt_or_ge (τ/4) (4) with hh19|hh19
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f11.1 f32.2 hh18 hh19
                   ·rcases lt_or_ge (ρ/2) (4) with hh20|hh20
                    ·rcases lt_or_ge (ρ/2) (3) with hh21|hh21
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 6 bad f10 f12.2 f14 f16 f19 f21 f32.1 f4.2 f9 hh19 hh21
                     ·rcases lt_or_ge ρ (7) with hh22|hh22
                      ·rcases lt_or_ge (t/2) (1) with hh23|hh23
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 14 f18.1 f21 f32.1 f34.2 f6.1 hh19 hh22 hh23
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 6 bad f10 f12.1 f14 f16 f19 f21 f34.1 f4.2 f6.2 f9 hh21 hh23
                      ·rcases lt_or_ge (τ/4) (5) with hh23|hh23
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 21 bad f10 f13 f16 f19 f32.2 f5 f7 f9 hh22 hh23
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 7 bad f10 f12.2 f16 f19 f21 f32.1 f4.2 f5 f9 hh20 hh23
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 24 bad f10 f12.1 f13 f14 f16 f19 f21 f5 f9 hh20
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4) with hh17|hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 15 f13 f18.1 f33.1 f35.2 f6.1 f7 hh16 hh17
                 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (4) with hh18|hh18
                  ·rcases lt_or_ge t (2) with hh19|hh19
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 16 f13 f19 f32.1 f35.1 f6.1 hh14 hh17 hh18 hh19
                   ·rcases lt_or_ge H (1) with hh20|hh20
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 7 f19 f21 f6.2 hh18 hh19 hh20
                    ·rcases lt_or_ge (a%2) (1) with hh21|hh21
                     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 8 bad f10 f14 f16 f19 f21 f32.1 f6.2 f9 hh14 hh19 hh21
                     ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-8) with hh22|hh22
                      ·rcases lt_or_ge τ (13) with hh23|hh23
                       ·rcases lt_or_ge (a/2) (1) with hh24|hh24
                        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 7 bad f10 f14 f16 f19 f3.1 f32.1 f4.2 f6.2 f9 hh14 hh19 hh24
                        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 9 bad f10 f16 f18.1 f21 f3.2 f33.2 f9 hh21 hh22 hh23 hh24
                       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 25 bad f10 f16 f19 f21 f33.1 f4.2 f9 hh16 hh20 hh23
                      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 10 bad f10 f16 f19 f21 f32.1 f33.1 f4.2 f9 hh14 hh20 hh22
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 hh15 hh18
               ·rcases lt_or_ge ((a + y + ρ - 2*τ + t)/4) (-3) with ht0|ht0
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 8 bad f10 f13 f16 f18.1 f32.1 f35.2 f4.2 f6.1 f9 hh14 hh15 ht0
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 9 bad f10 f13 f16 f19 f21 f32.1 f35.1 f4.2 f6.2 f9 hh14 ht0
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 26 bad f10 f13 f14 f17 f19 f21 f32.1 f5 f9 hh11
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 16 f33.1 hh7 hh8
        ·rcases lt_or_ge a (4) with hh8|hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh10|hh10
          ·rcases lt_or_ge t (2) with hh11|hh11
           ·rcases lt_or_ge (t/2) (1) with hh12|hh12
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1) with hh13|hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 16 f13 f18.1 f35.2 f6.1 f7 hh13 hh7
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 24 bad f10 f13 f15 f19 f32.1 f34.2 f35.1 f5 f6.1 f9 hh12 hh13 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 f34.1 hh11 hh12
           ·rcases lt_or_ge a (1) with hh12|hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 2 bad f10 f14 f15 f19 f5 f6.2 f9 hh11 hh12 hh7
            ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 17 f11.2 f14 f18.1 f35.2 hh10 hh11 hh12 hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 11 bad f10 f11.1 f16 f19 f4.2 f6.2 f9 hh11 hh13 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 10 bad f10 f14 f15 f19 f32.1 f35.1 f4.2 f6.2 f9 hh10 hh6 hh8
         ·rcases lt_or_ge (a/2) (2) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 f3.1 f4.2 hh8 hh9
          ·rcases f22 with f22|f22|f22
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f22 hh4
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 f22 hh11
            ·rcases lt_or_ge (ρ/2) (1) with hh12|hh12
             ·rcases lt_or_ge t (4) with hh13|hh13
              ·rcases lt_or_ge (t/2) (2) with hh14|hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 17 f12.2 f18.1 f21 f34.2 f35.2 f6.1 hh12 hh14 hh15 hh8
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk18 5 bad f10 f13 f15 f19 f3.2 f32.1 f34.2 f35.1 f6.1 f9 hh14 hh15 hh6 hh9
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 16 f34.1 hh13 hh14
              ·rcases lt_or_ge (a%2) (1) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 27 bad f10 f15 f16 f19 f21 f6.2 f9 hh11 hh13 hh14
               ·rcases lt_or_ge t (5) with hh15|hh15
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (1) with hh16|hh16
                 ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 28 f11.2 f18.1 f21 f3.2 f35.2 f6.1 hh13 hh14 hh16 hh17 hh9
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 11 bad f10 f11.1 f16 f19 f21 f3.2 f4.2 f6.2 f9 hh13 hh17 hh9
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 18 f33.2 f35.1 hh15 hh16 hh3
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 29 bad f10 f15 f16 f19 f21 f4.2 f6.2 f9 hh11 hh15
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 12 bad f10 f12.1 f13 f16 f19 f3.2 f9 hh12 hh7 hh8 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 30 bad f10 f15 f16 f19 f21 f22 f3.2 f9 hh8 hh9
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 20 f33.1 hh2 hh3
   ·rcases lt_or_ge t (1) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 31 bad f10 f13 f14 f15 f21 f5 f6.1 f9 hh2 hh3
    ·rcases f19 with f19|f19
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk14 0 bad f10 f12.1 f13 f15 f18.2 f19 f5 f6.2 f9 hh1 hh3
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 12 bad f10 f11.2 f12.1 f15 f19 f4.2 f5 f6.2 f9 hh1 hh3 hh5
      ·rcases lt_or_ge (τ/4) (1) with ht0|ht0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f11.1 f32.2 hh5 ht0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 0 bad f10 f13 f15 f19 f21 f32.1 f4.2 f9 hh2 ht0

theorem cert0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 Check65 ⟨294624,1790318,-147310,-13195,-1641698,2052123,0⟩ corrected65 h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=rowFour68_0 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 18 ζ v)
 ·have v:=rowFour68_1 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 19 ζ v)
 ·have v:=rowFour68_2 s dv jl
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowFour68_3 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 20 ζ v)
 ·have v:=rowFour68_4 s dv jl
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 21 ζ v)
theorem pay0 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid corrected65 3998649 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk19 0 ζ hm hu hy he hc hn data infty)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
end UnitBetaLocal0Step63

section UnitBetaOutside63
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
theorem makeOutside (B:BetaExteriorOrders a H ρ τ y θ γ u)
 (pole:τ=0→ρ<0→BetaExteriorPoleClass a H ρ y)
 (reg:0<τ→0<a→betaD a ρ τ=0→a=H→Ge x (∂ V) 1→False)
 (hD:0≤betaD a ρ τ) (ho:τ=0→a%2=1→1≤betaD a ρ τ)
 (he:0<τ→betaD a ρ τ=0→a%2=1→ρ≤ -2)
 (contact:Contact64 x V a H ρ τ y)
 (D:Tape A T) (hl:l≤4→l=D.j)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (fl:l≤4→Floor60 l (zz a ρ τ y) (tt θ τ y) (D.fee x)):
 Site 4 l a H ρ τ y (tt θ τ y) (D.fee x) 0 0:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hh:=B.middle_nonnegative
 have hw:=B.wronskian_order
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have sy:=B.source_unit_at_denominator_root
 refine ⟨by decide,ha,ht,it,le_rfl,le_rfl,by omega,by omega,by omega,by omega,fun _=>hh,
  by omega,by omega,by omega,by omega,?_,?_,fl,by omega,?_,?_,by omega,fun _=>⟨⟨θ,γ,u,B⟩,pole⟩,by omega,by omega,?_,by omega,?_,?_⟩
 ·intro _
  refine ⟨hy,sy,hD,ho,ext_polar48 B,?_,?_,?_,?_⟩
  ·intro h e
   exact ⟨(ext_order42 B e h).1,fun odd=>⟨he h e odd,(ext_odd45 B e h odd).1⟩⟩
  ·intro hτ hd
   have y0:=sy (by omega)
   have hc:=B.middle_wronskian_contact
   have par:=B.leading_parity
   have pol:=ext_polar48 B
   unfold betaD at pol
   have e:=B.minimum_alternative
   clear * - e hτ hd y0 hw hc par pol ha hh
   rcases e with h|h|h<;>omega
  ·intro hτ ea er eh
   have y0:=sy (by omega)
   have c:=R (by omega) 0 (by omega) le_rfl (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   have p:=c.parity.1 (by unfold zz;omega)
   unfold zz at p
   omega
  ·intro hτ ea er eh
   have y0:=sy (by omega)
   have c:=R (by omega) 6 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=5 by omega] at c
   obtain ⟨p,_⟩:=square_order (c.tf.prod (c.zat (by decide))) c.base (by decide)
   omega
 ·intro _
  have par:=B.minimum_alternative
  have hc:=B.middle_wronskian_contact
  have hp:=B.plane_pole
  have hd:=B.determinant_order
  have pol:=ext_polar48 B
  unfold betaD at pol
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  ·intro tg de he
   have h0:=sy (by omega)
   clear * - tg de he h0 hw ha hc par hp hd pol
   rcases par with h|h|h <;>omega
  ·intro tg de ea he
   have h0:=sy (by omega)
   clear * - tg de ea he h0 hw ha hc par hp hd pol
   rcases par with h|h|h <;>omega
  ·intro de tg
   by_contra bad
   have pk:=pole tg (by omega)
   unfold BetaExteriorPoleClass at pk
   omega
  ·intro de eh ll lu big pa
   exact exclude62 B D R reg (by rw[←hl lu];omega) big pa de eh
  ·intro de eh ll lu big pa
   exact two62 B D R (by rw[←hl lu];omega) big pa de eh
  ·intro hl0 de big pos neg
   have e:=hl (by omega)
   have y0:=sy (by omega)
   have C:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   rw[D.f0 (by omega)]
   exact C.logarithm (D.a (by omega)) neg (Or.inl le_rfl)

 ·intro _ hτ ea er eh u
  have y0:=sy (by omega)
  have c:=R (by omega) 6 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at c
  -- If both derivatives vanish, differentiating the order-six contact
  -- forces the derivative of V to vanish at this place.
  have cap:D.j≤2:=(hl (by omega)).symm.le.trans u
  have hjl:=hl (by omega)
  interval_cases hj:D.j
  ·refine ⟨?_,by omega⟩
   rw[D.f0 hj]
   exact le_trans (by decide) (c.logA (D.a hj))
  ·refine ⟨?_,by omega⟩
   rw[D.f1 hj]
   exact le_trans (by decide) (c.logT (D.s hj) (by decide))
  ·have m:=c.markT (D.sz hj.ge) (by decide)
   exact False.elim (reg (by omega) (by omega) (by unfold betaD;omega) (by omega) m)
 ·intro _ hτ ea er u
  have y0:=sy (by omega)
  have c:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have e:D.j=0:=by have:=hl (by omega);omega
  rw[D.f0 e]
  apply le_trans _ (c.logA (D.a e))
  unfold zz
  omega
 ·intro _ lev hτ ea er eh
  have y0:=sy (by omega)
  have c:=R (by omega) 12 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -8 by unfold zz;omega,show tt θ τ y=8 by omega] at c
  have e:D.j=1:=by have:=hl (by omega);omega
  rw[D.f1 e]
  exact le_trans (by decide) (c.logT (D.s e) (by decide))
 ·intro _ lev hτ ea er eh
  have y0:=sy (by omega)
  have c:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -3 by unfold zz;omega,show tt θ τ y=3 by omega] at c
  have dj:D.j=0:=by have:=hl (by omega);omega
  rw[D.f0 dj]
  exact le_trans (by decide) (c.logA (D.a dj))
 ·intro le big
  rw[hl le]
  unfold betaD at hD
  exact (R (by omega)).law64 D contact ha hy.1 big (by omega) (by omega) hy.2
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaOutside63

section UnitBetaMake60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 3000000
theorem Hard.map {p q:Prop} (h:Hard l a u θ ρ p) (f:p→q):
 Hard l a u θ ρ q:=
 ⟨h.A,h.par,fun b c d e=>f (h.stand b c d e),h.fast,h.slow,
  fun b c d e=>f (h.tip b c d e),h.second,h.odd,fun b c d e=>f (h.plus b c d e),h.third,h.more,fun b c d e=>f (h.higher b c d e)⟩
private theorem dmid (B:BetaNodeOrders 2 a H ρ τ y θ γ u)
  (ht:τ=4) (hD:8*a+20*ρ-8*τ=4) (odd:a%2=1):1≤ H:=by
 have ha:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have hm:=B.third_term_alternative
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 have hi:=B.middle_high (by decide)
 have neg:ρ≤-1:=by
  by_contra! h
  have low:0≤ρ:=by omega
  have hi:ρ≤1:=by omega
  interval_cases ρ<;>omega
 rcases hm with h|h|h<;>omega
private theorem dsmall (B:BetaNodeOrders 2 a H ρ τ y θ γ u)
 (ht:τ=2∨τ=4) (hr:ρ=0) (hd:8*a+20*ρ-8*τ=8):H≠0:=by
 have hw:=B.wronskian_order
 have hc:=B.middle_wronskian_contact
 have hy:y=1:=B.source_order.trans (ite_eq_left (by omega))
 have hm:=B.third_term_alternative
 norm_num[betaContactConstant,betaWronskianConstant] at hc hm
 rcases hm with h|h|h<;>omega
theorem makeNode (B:BetaNodeOrders k a H ρ τ y θ γ u) (hk:k≤3)
 (hL:0≤betaNodeL k a ρ τ) (h0:k=0→1≤betaNodeL k a ρ τ)
 (h3:k=3→6≤betaNodeL k a ρ τ) (s3:k=3→a=1) (hi3:k=3→2≤ H)
 (one:k=1→betaD a ρ τ= -8→a+1≤H)
 (contact:Contact64 x V a H ρ τ y)
 (D:Tape A T) (hl:l≤4→l=D.j)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (fl:l≤4→Floor60 l (zz a ρ τ y) (tt θ τ y) (D.fee x))
 (inn:0≤ i) (mnn:0≤ m)
 (g1:k=1→2≤a→1≤H→4≤τ→1≤ i)
 (g2:k=2→1≤a→1≤H→8≤τ→1≤ i)
 (g4:k=1→2≤a→1≤H→4≤τ→Ge x (∂ V) 1→1≤ m)
 (prim:k=2→2≤a→1≤H→Ge x (∂ V) 1→False):
 Site k l a H ρ τ y (tt θ τ y) (D.fee x) i m:=by
 have ht:=B.numerator_order
 have ha:=B.leading_nonnegative
 have hw:=B.wronskian_order
 have hy (p:0<τ):y=1:=B.source_order.trans (ite_eq_left p)
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have pol:=node_polar48 B
 refine ⟨by omega,ha,ht,it,inn,mnn,g1,g2,fun _=>B.source_order,fun _=>B.middle_lower,
  B.middle_high,?_,?_,?_,?_,by omega,by omega,fl,?_,by omega,by omega,?_,by omega,?_,?_,by omega,fun _=>⟨θ,γ,u,B⟩,by omega,?_⟩
 ·intro h
  subst k
  have n:=h0 rfl
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol n
  exact ⟨by omega,by omega⟩
 ·intro h
  subst k
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol hL
  refine ⟨by omega,by omega,fun e=>⟨(k1_limit42 B e).1,one rfl e⟩,first_contact49 B,?_⟩
  intro hτ hα he bad
  have y1:=hy (by omega)
  have c:=R (by omega) 0
  have unit:=c (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have f:=unit.parity.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  subst k
  norm_num[betaNodeL,betaNodeIndicator,betaD,betaNodePoleAllowance,betaWronskianConstant] at pol hL
  refine ⟨by omega,by omega,fun e=>⟨fun pos=>(k2_order42 B e pos).1,fun z=>zero_two47 B e (by omega)⟩,
   dmid B,dsmall B,?_⟩
  intro he hτ hα
  have y1:=hy (by omega)
  have lo:=(k2_order42 B he (by omega)).1
  have unit:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have f:=unit.parity.1 (by unfold zz;omega)
  unfold zz at f
  omega
 ·intro h
  have n:=h3 h
  rw[h] at n
  norm_num[betaNodeL,betaNodeIndicator,betaD] at n
  have p:=hi3 h
  exact ⟨by omega,s3 h,by omega⟩
 ·intro eq eτ ea er eh da le
  have y1:=hy (by omega)
  have u:=R (by omega) 3 (by unfold tt;omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at u
  exact g4 eq (by omega) (by omega) (by omega) (u.near0 D ((hl le) ▸ da))
 ·intro le big shape
  have mid:a+1≤H:=by
   rcases shape with ⟨e,b⟩|⟨e,b⟩
   ·exact one e b
   rw[e] at B
   exact (k2_order42 B b (by omega)).1
  have y1:=hy (by omega)
  have p:0< tt θ τ y:=by omega
  have w:=(R (by omega)).hard D y1 (by omega) ha p (shape.imp And.right And.right)
  rw[hl le]
  apply w.map
  intro hz
  by_cases sm:a≤1
  ·exact Or.inl sm
  rcases shape with ⟨e,_⟩|⟨e,_⟩
  ·exact Or.inr ⟨e,g4 e (by omega) (by omega) (by omega) hz⟩
  exact False.elim (prim e (by omega) (by omega) hz)

 ·intro _ eτ ea er eh le
  have y1:=hy (by omega)
  have u:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=2 by omega] at u
  have lab:=hl (by omega)
  have zero:D.j=0:=by
   by_contra nz
   have d:=u.par (D.az (by omega)) (by decide)
   exact (by decide : ¬ ((2:ℤ)+(-4))%4=0) d
  rw[D.f0 zero]
  have pay:=u.logA (D.a zero)
  exact ⟨by omega,le_trans (by decide) pay⟩
 ·intro _ eτ ea er eh
  have y1:=hy (by omega)
  have u:=R (by omega) 0 (by unfold tt;omega) le_rfl (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have d:=u.parity.1 (by unfold zz;omega)
  unfold zz at d
  omega

 ·intro le big
  rw[hl le]
  have hb:=B.middle_lower
  have y1:=hy (by omega)
  have cost:-12≤8*a+20*ρ-8*τ:=by
   interval_cases k <;>
    norm_num[betaNodeL,betaNodeIndicator,betaD] at hL h0 h3 <;>omega
  exact (R (by omega)).law64 D contact ha (by omega) big (by omega) cost (by omega)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaMake60

section UnitBetaTwo60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open B6401ContactKerD B6401KerDOrders B6407Prefix B6407ExteriorHasse
open ProximityPrize.SubmissionBinaryLower.BetaKernel.NativeTypes
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
namespace Jet60
set_option linter.unusedSectionVars false
local notation "I" => BinaryIRSProfile.Index
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:K[X]}
variable {d:NativeFlatBetaData S p q r} {g:K}
private theorem topzero (f:K[X][X]) (x y:K)
 (shift:∀ j:ℕ,j<3→((shiftBi x y f).coeff j).coeff 0=0)
 (bound:(f.map (evalRingHom x)).natDegree≤2):
 f.map (evalRingHom x)=0:=by
 apply (taylorEquiv y).injective
 rw[map_zero]
 change taylor y (f.map (evalRingHom x))=0
 apply Polynomial.ext_iff.mpr
 intro j
 rw[coeff_zero]
 by_cases b:j<3
 ·rw[←shifted_fibre,residue,coeff_map]
  exact (coeff_zero_eq_eval_zero _).symm.trans (shift j b)
 apply coeff_eq_zero_of_natDegree_lt
 rw[natDegree_taylor]
 omega
private theorem double (f:K[X]) (x:K) (h:2≤f.rootMultiplicity x):
 f.derivative.eval x=0:=by
 by_cases n:f.derivative=0
 ·rw[n,eval_zero]
 exact (rootMultiplicity_pos n).mp (by
  have t:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero f x n
  omega)
theorem k2top (i:I) (two:D.k i=2)
 (prim:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
 (ha:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
 (hb:2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
 (u:(D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):False:=by
 let x:=BinaryIRSProfile.domain i
 have raw:=D.local_biMult_f0_f1 i
 have az:(D.gj 2).eval x=0:=by
  exact (rootMultiplicity_pos D.g2_ne_zero).mp (by unfold x;omega)
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.f0_coeff_odd 1).trans (gj_derivative D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.f0_coeff_odd 2).trans (gj_derivative D 2).symm
 rcases prim with c|c
 ·apply c
  apply topzero _ x (D.y i) (fun j b=>raw.1 0 j (by rw[two];omega))
  have hi:(D.f0.map (evalRingHom x)).natDegree≤5:=natDegree_map_le.trans D.f0_natDegree_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  by_cases b:5<n
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  interval_cases n
  ·rw[coeff_map,a3];exact double _ _ hb
  ·exact u
  ·rw[coeff_map,a5];exact double _ _ ha
 ·apply c
  apply topzero _ x (D.y i) (fun j b=>raw.2 0 j (by rw[two];omega))
  have hi:(D.f1.map (evalRingHom x)).natDegree≤4:=natDegree_map_le.trans D.f1_natDegree_eq.le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n h
  by_cases b:4<n
  ·exact coeff_eq_zero_of_natDegree_lt (by omega)
  interval_cases n
  ·rw[coeff_map,D.f1_coeff_odd 3 (by decide),map_zero]
  ·rw[coeff_map,show D.f1.coeff 4=D.gj 2 from D.f1_coeff_even 2];exact az
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
end UnitBetaTwo60
