import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.le (.add (.sub (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.mul 2 (.v 5))) (.mul 11 (.v 6))) (.neg (.k 1))
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 8))
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 4))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 6))
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 5))
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.v 4))
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 9))) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 5)) (.mul 50 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 3))
private noncomputable def _fqr10:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 8))) (.v 4))
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 8))) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 5)) (.mul 50 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr16:FQ.R:=.le (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 0)) (.mul 2 (.v 1))) (.mul 7 (.v 2))) (.mul 3 (.v 3))) (.mul 5 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.mul 33 (.v 7))) (.mul 4 (.v 8))) (.mul 2 (.v 9))) (.v 10)) (.v 11)) (.mul 2 (.v 12))) (.neg (.k 1))
private noncomputable def _fqr17:FQ.R:=.le (.v 7) (.v 13)
private noncomputable def _fqr18:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr19:FQ.R:=.ge (.v 0) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def _fqr20:FQ.R:=.le (.v 1) (.sub (.mul 2 (.v 2)) (.v 5))
private noncomputable def _fqr21:FQ.R:=.ge (.v 9) (.k 0)
private noncomputable def _fqr22:FQ.R:=.ge (.mul 4 (.v 11)) (.add (.sub (.neg (.v 15)) (.k 1)) (.v 13))
private noncomputable def _fqr23:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 2))) (.mul 5 (.v 3))) (.mul 10 (.v 4))) (.mul 3 (.v 5))) (.mul 3 (.v 6))) (.mul 56 (.v 7))) (.mul 8 (.v 8))) (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def _fqr24:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 16)) (.k 4))
private noncomputable def _fqr25:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 14)) (.v 3)) (.mul 3 (.v 7)))
private noncomputable def _fqr26:FQ.R:=.eq (.v 7) (.k 0)
private noncomputable def _fqr27:FQ.R:=.ge (.add (.v 0) (.mul 2 (.v 7))) (.k 4)
private noncomputable def _fqr28:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 16))) (.neg (.k 8))
private noncomputable def _fqr29:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 14)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def _fqr30:FQ.R:=.le (.v 15) (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 7))) (.v 13))
private noncomputable def _fqr31:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def _fqr32:FQ.R:=.eq (.add (.v 0) (.mul 2 (.v 7))) (.k 2)
private noncomputable def _fqr33:FQ.R:=.eq (.v 5) (.add (.mul 2 (.v 4)) (.v 13))
private noncomputable def _fqr34:FQ.R:=.le (.v 7) (.v 14)
private noncomputable def _fqr35:FQ.R:=.ge (.v 12) (.k 0)
private noncomputable def _fqr36:FQ.R:=.le (.v 13) (.k 1)
private noncomputable def _fqr37:FQ.R:=.ge (.v 0) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def _fqr38:FQ.R:=.ge (.mul 4 (.v 11)) (.add (.sub (.neg (.v 16)) (.k 1)) (.v 14))
private noncomputable def _fqr39:FQ.R:=.ge (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 0)) (.v 1)) (.mul 10 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.v 5)) (.mul 3 (.v 6))) (.mul 31 (.v 7))) (.mul 3 (.v 12))) (.k 0)
private noncomputable def _fqr40:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 2))) (.mul 5 (.v 3))) (.mul 7 (.v 4))) (.mul 3 (.v 5))) (.mul 2 (.v 6))) (.mul 39 (.v 7))) (.mul 12 (.v 8))) (.v 9)) (.mul 3 (.v 11))) (.v 12)) (.k 0)
private noncomputable def _fqr41:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 17)) (.k 4))
private noncomputable def _fqr42:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 15)) (.v 3)) (.mul 3 (.v 7)))
private noncomputable def _fqr43:FQ.R:=.eq (.v 8) (.k 0)
private noncomputable def _fqr44:FQ.R:=.eq (.add (.v 0) (.mul 2 (.v 7))) (.k 0)
private noncomputable def _fqr45:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr46:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 17))) (.neg (.k 8))
private noncomputable def _fqr47:FQ.R:=.le (.mul 4 (.v 2)) (.sub (.add (.v 16) (.k 1)) (.v 13))
private noncomputable def _fqr48:FQ.R:=.ge (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 0)) (.mul 12 (.v 2))) (.mul 2 (.v 3))) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 30 (.v 7))) (.mul 2 (.v 12))) (.k 0)
private noncomputable def _fqr49:FQ.R:=.ge (.v 2) (.k 1)
private noncomputable def _fqr50:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 15)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def _fqr51:FQ.R:=.le (.v 16) (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 7))) (.v 14))
private noncomputable def _fqr52:FQ.R:=.ge (.v 3) (.k 0)
private noncomputable def _fqr53:FQ.R:=.le (.v 6) (.add (.add (.v 4) (.v 13)) (.v 7))
private noncomputable def _fqr54:FQ.R:=.ge (.add (.add (.v 14) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def _fqr55:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 14))) (.k 0)
private noncomputable def _fqr56:FQ.R:=.ge (.add (.add (.v 15) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def _fqr57:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 15)) (.k 4))
private noncomputable def _fqr58:FQ.R:=.le (.v 2) (.sub (.neg (.v 9)) (.v 11))
private noncomputable def _fqr59:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 15))) (.k 0)
private noncomputable def _fqr60:FQ.R:=.ge (.mul 4 (.v 15)) (.sub (.neg (.v 16)) (.k 1))
private noncomputable def _fqr61:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 14)) (.v 3)) (.mul 3 (.v 7)))
private noncomputable def _fqr62:FQ.R:=.ge (.mul 2 (.add (.v 5) (.mul 2 (.v 15)))) (.v 16)
private noncomputable def _fqr63:FQ.R:=.ge (.add (.add (.v 17) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def _fqr64:FQ.R:=.ge (.mul 4 (.v 17)) (.sub (.neg (.v 18)) (.k 1))
private noncomputable def _fqr65:FQ.R:=.le (.v 18) (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 7))) (.v 14))
private noncomputable def _fqr66:FQ.R:=.le (.v 2) (.sub (.neg (.v 15)) (.v 17))
private noncomputable def _fqr67:FQ.R:=.le (.sub (.sub (.add (.sub (.v 5) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.neg (.k 8))
private noncomputable def _fqr68:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 17))) (.k 0)
private noncomputable def _fqr69:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 16)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def _fqr70:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def _fqr71:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 17))) (.k 0)
private noncomputable def _fqr72:FQ.R:=.le (.v 2) (.sub (.neg (.v 16)) (.v 15))
private noncomputable def _fqr73:FQ.R:=.ge (.mul 2 (.v 11)) (.sub (.sub (.add (.mul 2 (.v 4)) (.mul 2 (.v 13))) (.mul 2 (.v 16))) (.mul 2 (.v 3)))
private noncomputable def _fqr74:FQ.R:=.ge (.sub (.sub (.add (.sub (.v 5) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def _fqr75:FQ.R:=.le (.v 6) (.v 3)
private noncomputable def _fqr76:FQ.R:=.le (.v 16) (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 7))) (.v 14))
private noncomputable def _fqr77:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.mul 8 (.v 18))) (.mul 2 (.v 3))) (.v 17)) (.k 2))
private noncomputable def _fqr78:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def _fqr79:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def _fqr80:FQ.R:=.le (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def _fqr81:FQ.R:=.ge (.v 9) (.k 1)
private noncomputable def _fqr82:FQ.R:=.ge (.v 13) (.k 0)
private noncomputable def _fqr83:FQ.R:=.le (.v 2) (.sub (.neg (.v 18)) (.v 15))
private noncomputable def _fqr84:FQ.R:=.ge (.v 4) (.k 3)
private noncomputable def _fqr85:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 15))) (.k 0)
private noncomputable def _fqr86:FQ.R:=.ge (.add (.add (.v 16) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def _fqr87:FQ.R:=.ge (.mul 4 (.v 16)) (.sub (.neg (.v 17)) (.k 1))
private noncomputable def _fqr88:FQ.R:=.le (.v 17) (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 7))) (.v 14))
private noncomputable def _fqr89:FQ.R:=.le (.v 2) (.sub (.neg (.v 18)) (.v 16))
private noncomputable def _fqr90:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.mul 8 (.v 18))) (.mul 2 (.v 3))) (.v 15)) (.k 2))
private noncomputable def _fqr91:FQ.R:=.ge (.sub (.sub (.sub (.add (.v 5) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 11))) (.k 8)
private noncomputable def _fqr92:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 16))) (.k 0)
private noncomputable def _fqr93:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 16))) (.k 0)
private noncomputable def _fqr94:FQ.R:=.le (.mul 4 (.v 2)) (.sub (.add (.v 18) (.k 1)) (.v 13))
private noncomputable def _fqr95:FQ.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 14)) (.k 4))
private noncomputable def _fqr96:FQ.R:=.le (.mul 4 (.v 2)) (.sub (.add (.v 17) (.k 1)) (.v 13))
private noncomputable def _fqr97:FQ.R:=.ge (.v 0) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def _fqr98:FQ.R:=.ge (.add (.add (.v 13) (.v 0)) (.mul 3 (.v 7))) (.k 0)
private noncomputable def _fqr99:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 13))) (.k 0)
private noncomputable def _fqr100:FQ.R:=.ge (.v 0) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def _fqr101:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 13)) (.mul 2 (.v 7))) (.mul 2 (.v 3)))
private noncomputable def _fqr102:FQ.R:=.eq (.v 10) (.add (.v 11) (.v 14))
private noncomputable def _fqr103:FQ.R:=.ge (.sub (.v 10) (.mul 2 (.v 15))) (.k 8)
private noncomputable def _fqr104:FQ.R:=.eq (.v 10) (.add (.v 11) (.v 15))
private noncomputable def _fqr105:FQ.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.mul 2 (.v 4))) (.mul 24 (.v 5))) (.mul 8 (.v 6))) (.v 7)) (.neg (.k 1))
private noncomputable def _fqr106:FQ.R:=.eq (.v 8) (.add (.mul 2 (.v 9)) (.v 10))
private noncomputable def _fqr107:FQ.R:=.le (.add (.v 11) (.v 5)) (.k 1)
private noncomputable def _fqr108:FQ.R:=.ge (.v 10) (.k 0)
private noncomputable def _fqr109:FQ.R:=.le (.v 4) (.add (.add (.v 9) (.v 10)) (.v 5))
private noncomputable def _fqr110:FQ.R:=.ge (.sub (.add (.mul 2 (.v 8)) (.v 10)) (.v 3)) (.neg (.v 5))
private noncomputable def _fqr111:FQ.R:=.le (.v 1) (.sub (.mul 2 (.v 2)) (.v 8))
private noncomputable def _fqr112:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.sub (.neg (.v 12)) (.mul 2 (.v 5))) (.mul 2 (.v 3)))
private noncomputable def _fqr113:FQ.R:=.ge (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 10 (.v 0)) (.mul 13 (.v 2))) (.mul 3 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 4))) (.mul 33 (.v 5))) (.mul 4 (.v 6))) (.v 7)) (.v 11)) (.k 0)
private noncomputable def _fqr114:FQ.R:=.eq (.v 12) (.k 0)
private noncomputable def _fqr115:FQ.R:=.eq (.v 5) (.k 0)
private noncomputable def _fqr116:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr117:FQ.R:=.eq (.v 0) (.mul (-2) (.v 5))
private noncomputable def _fqr118:FQ.R:=.le (.sub (.v 3) (.v 4)) (.k 2)
private noncomputable def _fqr119:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def _fqr120:FQ.R:=.ge (.sub (.v 3) (.v 4)) (.k 4)
private noncomputable def _fqr121:FQ.R:=.ge (.v 0) (.sub (.k 2) (.mul 2 (.v 5)))
private noncomputable def _fqr122:FQ.R:=.ge (.v 0) (.add (.sub (.v 12) (.mul 2 (.v 5))) (.v 6))
private noncomputable def _fqr123:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def _fqr124:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr125:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def _fqr126:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def _fqr127:FQ.R:=.eq (.v 1) (.k 0)
private noncomputable def _fqr128:FQ.R:=.ge (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 3)) (.neg (.v 5))
private noncomputable def _fqr129:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.sub (.neg (.v 10)) (.mul 2 (.v 5))) (.mul 2 (.v 3)))
private noncomputable def _fqr130:FQ.R:=.eq (.v 10) (.k 0)
private noncomputable def _fqr131:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def _fqr132:FQ.R:=.eq (.v 9) (.k 0)
private noncomputable def _fqr133:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr134:FQ.R:=.ge (.v 0) (.add (.sub (.v 10) (.mul 2 (.v 5))) (.v 6))
private noncomputable def _fqr135:FQ.R:=.eq (.v 9) (.k 1)
private noncomputable def _fqr136:FQ.R:=.le (.v 5) (.v 11)
private noncomputable def _fqr137:FQ.R:=.le (.add (.v 12) (.v 5)) (.k 1)
private noncomputable def _fqr138:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.sub (.neg (.v 13)) (.mul 2 (.v 5))) (.mul 2 (.v 3)))
private noncomputable def _fqr139:FQ.R:=.ge (.mul 4 (.v 7)) (.add (.sub (.neg (.v 14)) (.k 1)) (.v 11))
private noncomputable def _fqr140:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 2))) (.mul 5 (.v 3))) (.mul 7 (.v 9))) (.mul 3 (.v 8))) (.mul 2 (.v 4))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 15)) (.mul 3 (.v 7))) (.v 12)) (.k 0)
private noncomputable def _fqr141:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 13)) (.v 3)) (.mul 3 (.v 5)))
private noncomputable def _fqr142:FQ.R:=.le (.v 2) (.sub (.neg (.v 15)) (.v 7))
private noncomputable def _fqr143:FQ.R:=.eq (.v 13) (.k 0)
private noncomputable def _fqr144:FQ.R:=.le (.sub (.v 1) (.v 10)) (.k 0)
private noncomputable def _fqr145:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 2))) (.mul 5 (.v 3))) (.mul 10 (.v 9))) (.mul 3 (.v 8))) (.mul 3 (.v 4))) (.mul 56 (.v 5))) (.mul 8 (.v 6))) (.v 12)) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def _fqr146:FQ.R:=.le (.v 2) (.sub (.neg (.v 12)) (.v 7))
private noncomputable def _fqr147:FQ.R:=.ge (.sub (.v 1) (.v 10)) (.k 2)
private noncomputable def _fqr148:FQ.R:=.le (.v 14) (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 5))) (.v 11))
private noncomputable def _fqr149:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 2))) (.mul 5 (.v 3))) (.mul 10 (.v 9))) (.mul 3 (.v 8))) (.mul 3 (.v 4))) (.mul 56 (.v 5))) (.mul 8 (.v 6))) (.v 13)) (.mul 2 (.v 7))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def _fqr150:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 2))) (.mul 5 (.v 3))) (.mul 7 (.v 9))) (.mul 3 (.v 8))) (.mul 2 (.v 4))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 13)) (.mul 3 (.v 7))) (.v 11)) (.k 0)
private noncomputable def _fqr151:FQ.R:=.le (.v 2) (.sub (.neg (.v 13)) (.v 7))
private noncomputable def _fqr152:FQ.R:=.le (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 10))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 7))) (.k 0)
private noncomputable def _fqr153:FQ.R:=.le (.v 2) (.sub (.neg (.v 8)) (.v 9))
private noncomputable def _fqr154:FQ.R:=.eq (.v 1) (.sub (.mul 2 (.v 2)) (.v 10))
private noncomputable def _fqr155:FQ.R:=.eq (.v 11) (.k 0)
private noncomputable def _fqr156:FQ.R:=.le (.sub (.v 1) (.v 11)) (.k 0)
private noncomputable def _fqr157:FQ.R:=.le (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 8))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 7))) (.k 0)
private noncomputable def _fqr158:FQ.R:=.le (.sub (.v 7) (.v 9)) (.k 0)
private noncomputable def _fqr159:FQ.R:=.eq (.v 0) (.add (.mul 2 (.v 1)) (.v 2))
private noncomputable def _fqr160:FQ.R:=.le (.add (.v 3) (.v 4)) (.k 1)
private noncomputable def _fqr161:FQ.R:=.ge (.v 2) (.k 0)
private noncomputable def _fqr162:FQ.R:=.ge (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 5)) (.neg (.v 4))
private noncomputable def _fqr163:FQ.R:=.le (.v 6) (.sub (.mul 2 (.v 7)) (.v 0))
private noncomputable def _fqr164:FQ.R:=.ge (.add (.add (.v 8) (.v 9)) (.mul 3 (.v 4))) (.k 0)
private noncomputable def _fqr165:FQ.R:=.ge (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 10 (.v 9)) (.mul 13 (.v 7))) (.mul 3 (.v 5))) (.mul 4 (.v 1))) (.mul 2 (.v 10))) (.mul 33 (.v 4))) (.mul 4 (.v 11))) (.v 12)) (.v 3)) (.k 0)
private noncomputable def _fqr166:FQ.R:=.le (.v 7) (.sub (.neg (.v 13)) (.v 8))
private noncomputable def _fqr167:FQ.R:=.eq (.v 11) (.k 1)
private noncomputable def _fqr168:FQ.R:=.eq (.v 9) (.mul (-2) (.v 4))
private noncomputable def _fqr169:FQ.R:=.eq (.v 10) (.k 1)
private noncomputable def _fqr170:FQ.R:=.ge (.sub (.v 6) (.v 2)) (.k 2)
private noncomputable def _fqr171:FQ.R:=.le (.sub (.v 12) (.v 8)) (.k 0)
private noncomputable def _fqr172:FQ.R:=.ge (.add (.add (.v 10) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def _fqr173:FQ.R:=.le (.v 2) (.sub (.neg (.v 11)) (.v 10))
private noncomputable def _fqr174:FQ.R:=.ge (.sub (.v 7) (.v 10)) (.k 8)
private noncomputable def _fqr175:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 5))) (.mul 2 (.v 3)))
private noncomputable def _fqr176:FQ.R:=.ge (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 11))) (.v 1)) (.mul 2 (.v 3))) (.mul 4 (.v 7))) (.k 8)
private noncomputable def _fqr177:FQ.R:=.ge (.v 0) (.add (.sub (.v 9) (.mul 2 (.v 5))) (.v 6))
private noncomputable def _fqr178:FQ.R:=.ge (.add (.add (.v 11) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def _fqr179:FQ.R:=.le (.v 2) (.sub (.neg (.v 12)) (.v 11))
private noncomputable def _fqr180:FQ.R:=.ge (.v 12) (.k 1)
private noncomputable def _fqr181:FQ.R:=.eq (.v 1) (.mul (-2) (.v 0))
private noncomputable def _fqr182:FQ.R:=.ge (.v 1) (.k 4)
private noncomputable def _fqr183:FQ.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 2))) (.mul 5 (.v 3))) (.mul 7 (.v 9))) (.mul 3 (.v 8))) (.mul 2 (.v 4))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 13)) (.mul 3 (.v 7))) (.v 12)) (.k 0)
private noncomputable def _fqr184:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 15)) (.v 3)) (.mul 3 (.v 5)))
private noncomputable def _fqr185:FQ.R:=.eq (.v 15) (.k 0)
private noncomputable def _fqr186:FQ.R:=.ge (.v 0) (.add (.sub (.v 15) (.mul 2 (.v 5))) (.v 6))
private noncomputable def _fqr187:FQ.R:=.le (.v 14) (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 5))) (.v 11))
private noncomputable def _fqr188:FQ.R:=.ge (.mul 4 (.v 11)) (.sub (.neg (.v 12)) (.k 1))
private noncomputable def _fqr189:FQ.R:=.le (.v 12) (.add (.add (.mul 2 (.v 10)) (.v 3)) (.mul 3 (.v 5)))
private noncomputable def _fqr190:FQ.R:=.le (.v 2) (.sub (.neg (.v 13)) (.v 11))
private noncomputable def _fqr191:FQ.R:=.ge (.mul 2 (.add (.v 8) (.mul 2 (.v 13)))) (.mul 3 (.v 10))
private noncomputable def _fqr192:FQ.R:=.eq (.mul 2 (.v 7)) (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 13))) (.v 10)) (.v 5)) (.v 3))
private noncomputable def _fqr193:FQ.R:=.ge (.v 13) (.k 1)
private noncomputable def _fqr194:FQ.R:=.ge (.mul 4 (.v 7)) (.add (.sub (.neg (.v 13)) (.k 1)) (.v 11))
private noncomputable def _fqr195:FQ.R:=.ge (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 10 (.v 0)) (.mul 13 (.v 2))) (.mul 3 (.v 3))) (.mul 4 (.v 9))) (.mul 2 (.v 4))) (.mul 33 (.v 5))) (.mul 4 (.v 6))) (.v 7)) (.v 12)) (.k 0)
private noncomputable def _fqr196:FQ.R:=.le (.v 13) (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 5))) (.v 11))
private noncomputable def _fqr197:FQ.R:=.le (.v 2) (.sub (.neg (.v 15)) (.v 16))
private noncomputable def _fqr198:FQ.R:=.eq (.v 14) (.k 0)
private noncomputable def _fqr199:FQ.R:=.ge (.mul 2 (.v 7)) (.sub (.sub (.add (.mul 2 (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 15))) (.mul 2 (.v 3)))
private noncomputable def _fqr200:FQ.R:=.ge (.mul 2 (.add (.v 8) (.mul 2 (.v 15)))) (.mul 3 (.v 14))
private noncomputable def _fqr201:FQ.R:=.le (.sub (.v 7) (.v 16)) (.k 0)
private noncomputable def _fqr202:FQ.R:=.le (.v 5) (.v 8)
private noncomputable def _fqr203:FQ.R:=.le (.v 1) (.sub (.mul 2 (.v 2)) (.v 10))
private noncomputable def _fqr204:FQ.R:=.ge (.mul 4 (.v 7)) (.add (.sub (.neg (.v 11)) (.k 1)) (.v 8))
private noncomputable def _fqr205:FQ.R:=.le (.v 11) (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 5))) (.v 8))
private noncomputable def _fqr206:FQ.R:=.le (.v 2) (.sub (.neg (.v 13)) (.v 14))
private noncomputable def _fqr207:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 8 (.v 13))) (.mul 2 (.v 3))) (.v 12)) (.k 2))
private noncomputable def _fqr208:FQ.R:=.ge (.mul 2 (.add (.v 10) (.mul 2 (.v 13)))) (.mul 3 (.v 12))
private noncomputable def _fqr209:FQ.R:=.le (.sub (.v 7) (.v 14)) (.k 0)
private noncomputable def _fqr210:FQ.R:=.ge (.v 0) (.add (.sub (.v 14) (.mul 2 (.v 5))) (.v 6))
private noncomputable def _fqr211:FQ.R:=.ge (.mul 4 (.v 13)) (.sub (.neg (.v 14)) (.k 1))
private noncomputable def _fqr212:FQ.R:=.le (.v 2) (.sub (.neg (.v 16)) (.v 13))
private noncomputable def _fqr213:FQ.R:=.ge (.mul 2 (.add (.v 8) (.mul 2 (.v 16)))) (.mul 3 (.v 15))
private noncomputable def _fqr214:FQ.R:=.ge (.sub (.v 7) (.v 13)) (.k 8)
private noncomputable def _fqr215:FQ.R:=.le (.v 1) (.sub (.mul 2 (.v 2)) (.v 9))
private noncomputable def _fqr216:FQ.R:=.le (.v 12) (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 5))) (.v 8))
private noncomputable def _fqr217:FQ.R:=.eq (.mul 2 (.v 7)) (.sub (.sub (.sub (.add (.v 9) (.mul 2 (.v 13))) (.v 10)) (.v 5)) (.v 3))
private noncomputable def _fqr218:FQ.R:=.le (.v 14) (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 5))) (.v 11))
private noncomputable def _fqr219:FQ.R:=.le (.v 2) (.sub (.neg (.v 15)) (.v 13))
private noncomputable def _fqr220:FQ.R:=.eq (.mul 2 (.v 7)) (.sub (.sub (.sub (.add (.v 8) (.mul 2 (.v 15))) (.v 12)) (.v 5)) (.v 3))
private noncomputable def _fqr221:FQ.R:=.le (.v 12) (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 5))) (.v 8))
private noncomputable def _fqr222:FQ.R:=.le (.v 2) (.sub (.neg (.v 14)) (.v 11))
private noncomputable def _fqr223:FQ.R:=.ge (.v 0) (.add (.sub (.v 13) (.mul 2 (.v 5))) (.v 6))
private noncomputable def _fqr224:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 8 (.v 14))) (.mul 2 (.v 3))) (.v 13)) (.k 2))
private noncomputable def _fqr225:FQ.R:=.eq (.mul 2 (.v 7)) (.sub (.sub (.sub (.add (.v 10) (.mul 2 (.v 14))) (.v 13)) (.v 5)) (.v 3))
private noncomputable def _fqr226:FQ.R:=.ge (.mul 4 (.v 7)) (.sub (.add (.sub (.sub (.mul 2 (.v 14)) (.mul 8 (.v 13))) (.mul 2 (.v 3))) (.v 10)) (.k 2))
private noncomputable def _fqr227:FQ.R:=.eq (.v 14) (.k 1)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr125,_fqr126,_fqr127],[1,(-1),1]⟩,⟨[_fqr126,_fqr181,_fqr127],[(-2),1,(-1)]⟩,⟨[_fqr126,_fqr181,_fqr182],[(-2),1,1]⟩]
private theorem _fqk0:FQ.allOk 2 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr0,_fqr10,_fqr1,_fqr11,_fqr6,_fqr12,_fqr13,_fqr14,_fqr15],[5,2,2,4,2,10,3,1,7]⟩]
private theorem _fqk1:FQ.allOk 9 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9],[5,2,2,2,18,7,9,10,1,18]⟩]
private theorem _fqk2:FQ.allOk 10 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr129,_fqr45,_fqr130,_fqr124,_fqr131,_fqr117,_fqr132,_fqr133],[4,10,4,8,1,36,1,(-34),32,(-28),4,(-2)]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr129,_fqr45,_fqr134,_fqr124,_fqr131,_fqr117,_fqr132,_fqr133],[4,10,4,8,1,36,1,(-34),31,(-27),4,(-2)]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr129,_fqr45,_fqr130,_fqr124,_fqr131,_fqr117,_fqr135,_fqr133],[4,10,4,8,1,36,1,(-34),32,(-28),4,(-2)]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr129,_fqr45,_fqr134,_fqr124,_fqr131,_fqr117,_fqr135,_fqr133],[4,10,4,8,1,36,1,(-34),31,(-27),4,(-2)]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr45,_fqr124,_fqr131,_fqr117,_fqr130,_fqr132,_fqr133,_fqr152],[4,11,5,9,38,(-35),32,(-28),(-2),5,(-3),1]⟩]
private theorem _fqk3:FQ.allOk 11 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr105,_fqr119,_fqr153,_fqr154,_fqr124,_fqr131,_fqr117,_fqr43,_fqr155,_fqr156,_fqr157,_fqr158],[1,2,3,(-1),(-10),8,(-7),(-5),4,4,1,3]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr172,_fqr173,_fqr124,_fqr131,_fqr117,_fqr155,_fqr132,_fqr133,_fqr174],[1,3,1,2,10,9,1,8,3,(-9),1,(-1),1]⟩,⟨[_fqr105,_fqr119,_fqr123,_fqr111,_fqr175,_fqr172,_fqr173,_fqr132,_fqr124,_fqr131,_fqr155,_fqr176],[4,2,6,4,5,28,28,5,(-2),32,(-20),4]⟩,⟨[_fqr105,_fqr119,_fqr123,_fqr111,_fqr175,_fqr172,_fqr173,_fqr177,_fqr124,_fqr131,_fqr117,_fqr155,_fqr176],[4,2,6,4,5,28,28,5,(-2),27,5,(-20),4]⟩]
private theorem _fqk4:FQ.allOk 12 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr109,_fqr110,_fqr111,_fqr112,_fqr113,_fqr114,_fqr115,_fqr116,_fqr117,_fqr118],[39,(-68),27,35,28,5,78,3,27,3,(-27),204,(-3),4]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr119,_fqr110,_fqr111,_fqr112,_fqr113,_fqr114,_fqr115,_fqr116,_fqr117,_fqr120],[13,(-18),9,14,7,4,26,1,9,1,(-16),68,(-1),1]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr119,_fqr109,_fqr110,_fqr111,_fqr112,_fqr113,_fqr114,_fqr115,_fqr116,_fqr121],[13,(-20),9,13,4,4,3,26,1,9,1,(-13),68,1]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr109,_fqr110,_fqr111,_fqr112,_fqr113,_fqr122,_fqr115,_fqr116,_fqr118],[39,(-68),27,35,28,5,78,3,27,3,(-27),201,4]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr119,_fqr110,_fqr111,_fqr112,_fqr113,_fqr122,_fqr115,_fqr116,_fqr120],[13,(-18),9,14,7,4,26,1,9,1,(-16),67,1]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr119,_fqr123,_fqr110,_fqr111,_fqr112,_fqr113,_fqr114,_fqr124,_fqr116,_fqr117],[13,(-18),9,14,7,1,4,26,1,9,1,(-16),68,(-1)]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr119,_fqr123,_fqr110,_fqr111,_fqr112,_fqr113,_fqr114,_fqr124,_fqr116,_fqr121],[13,(-18),9,14,7,1,4,26,1,9,1,(-16),68,1]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr119,_fqr123,_fqr110,_fqr111,_fqr112,_fqr113,_fqr122,_fqr124,_fqr116],[13,(-18),9,14,7,1,4,26,1,9,1,(-16),67]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr108,_fqr110,_fqr111,_fqr145,_fqr146,_fqr124,_fqr117,_fqr133,_fqr147],[1,(-5),4,9,3,8,1,1,11,10,(-1),7]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr129,_fqr178,_fqr179,_fqr130,_fqr124,_fqr131,_fqr117,_fqr180,_fqr135,_fqr133],[4,10,4,8,1,36,36,1,2,32,8,36,4,(-2)]⟩,⟨[_fqr105,_fqr123,_fqr128,_fqr111,_fqr129,_fqr178,_fqr179,_fqr134,_fqr124,_fqr131,_fqr117,_fqr180,_fqr135,_fqr133],[4,10,4,8,1,36,36,1,2,31,9,36,4,(-2)]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr123,_fqr110,_fqr111,_fqr112,_fqr113,_fqr45,_fqr114,_fqr124,_fqr131,_fqr121],[6,(-4),2,8,4,12,1,2,28,1,(-30),40,22]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr123,_fqr110,_fqr111,_fqr112,_fqr113,_fqr45,_fqr122,_fqr124,_fqr131,_fqr121],[6,(-4),2,8,4,12,1,2,28,1,(-30),39,21]⟩]
private theorem _fqk5:FQ.allOk 13 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr16,_fqr75,_fqr20,_fqr21,_fqr98,_fqr23,_fqr44,_fqr99],[2,1,3,3,4,1,1,2]⟩,⟨[_fqr105,_fqr106,_fqr107,_fqr119,_fqr111,_fqr112,_fqr149,_fqr150,_fqr151,_fqr122,_fqr124,_fqr131,_fqr117,_fqr144],[38,(-52),20,46,10,3,2,12,14,3,(-170),141,(-85),52]⟩,⟨[_fqr159,_fqr160,_fqr161,_fqr162,_fqr163,_fqr164,_fqr165,_fqr166,_fqr133,_fqr167,_fqr168,_fqr143,_fqr169,_fqr170,_fqr171],[(-2),1,7,3,8,2,1,3,17,(-4),12,(-3),(-2),8,1]⟩,⟨[_fqr105,_fqr119,_fqr128,_fqr111,_fqr129,_fqr188,_fqr189,_fqr190,_fqr130,_fqr124,_fqr131,_fqr121,_fqr143,_fqr132,_fqr191],[4,8,3,8,1,9,9,36,16,(-8),32,28,(-32),3,1]⟩,⟨[_fqr105,_fqr119,_fqr128,_fqr111,_fqr129,_fqr188,_fqr189,_fqr190,_fqr130,_fqr124,_fqr131,_fqr121,_fqr143,_fqr132,_fqr192],[4,8,3,8,2,9,9,36,18,(-8),32,28,(-32),3,2]⟩,⟨[_fqr105,_fqr119,_fqr128,_fqr111,_fqr129,_fqr188,_fqr189,_fqr190,_fqr134,_fqr124,_fqr131,_fqr121,_fqr143,_fqr132,_fqr191],[4,8,3,8,1,9,9,36,16,(-8),16,12,(-32),3,1]⟩,⟨[_fqr105,_fqr119,_fqr128,_fqr111,_fqr129,_fqr188,_fqr189,_fqr190,_fqr134,_fqr124,_fqr131,_fqr121,_fqr143,_fqr132,_fqr192],[4,8,3,8,2,9,9,36,18,(-8),14,10,(-32),3,2]⟩,⟨[_fqr105,_fqr119,_fqr123,_fqr128,_fqr111,_fqr129,_fqr188,_fqr189,_fqr190,_fqr130,_fqr124,_fqr131,_fqr121,_fqr193,_fqr135],[4,7,1,4,8,1,9,9,36,19,(-7),32,28,36,4]⟩,⟨[_fqr105,_fqr119,_fqr123,_fqr128,_fqr111,_fqr129,_fqr188,_fqr189,_fqr190,_fqr134,_fqr124,_fqr131,_fqr121,_fqr193,_fqr135],[4,7,1,4,8,1,9,9,36,19,(-7),13,9,36,4]⟩,⟨[_fqr105,_fqr202,_fqr119,_fqr123,_fqr215,_fqr129,_fqr188,_fqr216,_fqr190,_fqr130,_fqr124,_fqr131,_fqr121,_fqr143,_fqr217],[4,9,2,6,8,5,9,9,36,33,(-11),32,28,(-20),8]⟩,⟨[_fqr105,_fqr202,_fqr119,_fqr123,_fqr215,_fqr129,_fqr188,_fqr216,_fqr190,_fqr130,_fqr124,_fqr131,_fqr121,_fqr193,_fqr217],[4,9,2,6,8,5,9,9,36,33,(-11),32,28,20,8]⟩]
private theorem _fqk6:FQ.allOk 14 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr52,_fqr53,_fqr20,_fqr21,_fqr54,_fqr39,_fqr23,_fqr40,_fqr45,_fqr26,_fqr55],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),18]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr52,_fqr53,_fqr20,_fqr21,_fqr54,_fqr39,_fqr23,_fqr40,_fqr45,_fqr31,_fqr55],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),18]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr52,_fqr18,_fqr20,_fqr21,_fqr54,_fqr48,_fqr95,_fqr26,_fqr43,_fqr32,_fqr67,_fqr55],[20,12,2,12,14,2,44,48,44,19,4,12,80,15,4,24]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr52,_fqr18,_fqr20,_fqr21,_fqr54,_fqr48,_fqr95,_fqr31,_fqr43,_fqr32,_fqr67,_fqr55],[20,12,2,12,14,2,44,48,44,19,4,12,80,15,4,24]⟩,⟨[_fqr16,_fqr18,_fqr100,_fqr20,_fqr21,_fqr101,_fqr54,_fqr23,_fqr102,_fqr26,_fqr27],[4,2,1,6,6,1,4,2,(-4),(-2),1]⟩,⟨[_fqr16,_fqr18,_fqr100,_fqr20,_fqr21,_fqr101,_fqr54,_fqr23,_fqr102,_fqr26,_fqr32],[4,2,1,6,6,1,4,2,(-4),(-2),(-1)]⟩,⟨[_fqr16,_fqr18,_fqr100,_fqr20,_fqr21,_fqr101,_fqr54,_fqr23,_fqr102,_fqr26,_fqr44],[4,2,1,6,6,1,4,2,(-4),(-2),(-1)]⟩,⟨[_fqr16,_fqr18,_fqr100,_fqr20,_fqr21,_fqr101,_fqr54,_fqr23,_fqr102,_fqr31,_fqr27],[4,2,1,6,6,1,4,2,(-4),(-2),1]⟩,⟨[_fqr16,_fqr18,_fqr100,_fqr20,_fqr21,_fqr101,_fqr54,_fqr23,_fqr102,_fqr31,_fqr32],[4,2,1,6,6,1,4,2,(-4),(-2),(-1)]⟩,⟨[_fqr16,_fqr18,_fqr100,_fqr20,_fqr21,_fqr101,_fqr54,_fqr23,_fqr102,_fqr31,_fqr44],[4,2,1,6,6,1,4,2,(-4),(-2),(-1)]⟩,⟨[_fqr105,_fqr202,_fqr21,_fqr119,_fqr123,_fqr203,_fqr204,_fqr205,_fqr206,_fqr114,_fqr207,_fqr124,_fqr131,_fqr121,_fqr208,_fqr209],[8,30,10,10,6,16,15,15,72,31,5,(-50),64,56,8,72]⟩,⟨[_fqr105,_fqr202,_fqr21,_fqr119,_fqr123,_fqr203,_fqr204,_fqr205,_fqr206,_fqr122,_fqr207,_fqr124,_fqr131,_fqr121,_fqr208,_fqr209],[8,30,10,10,6,16,15,15,72,31,5,(-50),33,25,8,72]⟩,⟨[_fqr105,_fqr202,_fqr21,_fqr119,_fqr123,_fqr203,_fqr188,_fqr221,_fqr222,_fqr223,_fqr224,_fqr124,_fqr131,_fqr121,_fqr198,_fqr225],[4,9,10,2,6,8,9,9,36,23,5,(-21),9,5,20,8]⟩,⟨[_fqr105,_fqr202,_fqr119,_fqr123,_fqr215,_fqr129,_fqr188,_fqr216,_fqr190,_fqr134,_fqr226,_fqr124,_fqr131,_fqr227,_fqr217],[8,18,4,12,16,5,18,18,72,56,5,(-32),8,(-10),16]⟩]
private theorem _fqk7:FQ.allOk 15 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr52,_fqr18,_fqr53,_fqr19,_fqr20,_fqr21,_fqr29,_fqr56,_fqr23,_fqr40,_fqr57,_fqr58,_fqr59],[9,1,5,7,1,1,6,3,14,32,3,24,3,1,6,18,15]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr75,_fqr19,_fqr20,_fqr21,_fqr29,_fqr56,_fqr39,_fqr23,_fqr40,_fqr57,_fqr103],[18,4,2,4,1,3,23,29,3,24,6,3,4,(-12),6]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr75,_fqr19,_fqr20,_fqr21,_fqr29,_fqr56,_fqr39,_fqr23,_fqr40,_fqr104,_fqr103],[18,4,2,4,1,3,23,29,3,24,6,3,4,(-12),6]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr119,_fqr110,_fqr111,_fqr138,_fqr139,_fqr140,_fqr141,_fqr142,_fqr143,_fqr124,_fqr131,_fqr117,_fqr144],[132,(-182),6,52,160,4,34,1,6,52,6,52,13,(-574),432,(-300),178]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr119,_fqr110,_fqr111,_fqr138,_fqr139,_fqr140,_fqr148,_fqr142,_fqr143,_fqr124,_fqr131,_fqr117,_fqr144],[132,(-182),6,52,160,4,34,4,3,52,3,52,16,(-574),432,(-300),178]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr110,_fqr111,_fqr82,_fqr139,_fqr183,_fqr184,_fqr151,_fqr185,_fqr124,_fqr131,_fqr121],[10,(-14),7,4,7,12,7,16,26,7,4,7,30,14,(-23),32,22]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr110,_fqr111,_fqr82,_fqr139,_fqr183,_fqr184,_fqr151,_fqr186,_fqr124,_fqr131,_fqr121],[10,(-14),7,4,7,12,7,16,26,7,4,7,30,14,(-23),18,8]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr110,_fqr111,_fqr82,_fqr139,_fqr183,_fqr187,_fqr151,_fqr185,_fqr124,_fqr131,_fqr121],[46,(-84),14,24,56,44,28,68,30,7,24,7,54,28,(-82),80,34]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr110,_fqr111,_fqr82,_fqr139,_fqr183,_fqr187,_fqr151,_fqr186,_fqr124,_fqr131,_fqr121],[46,(-84),14,24,56,44,28,68,30,7,24,7,54,28,(-82),52,6]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr108,_fqr119,_fqr111,_fqr112,_fqr211,_fqr218,_fqr219,_fqr122,_fqr199,_fqr124,_fqr131,_fqr121,_fqr185,_fqr220],[4,6,9,6,8,8,5,9,9,36,27,6,(-17),5,1,4,14]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr119,_fqr123,_fqr111,_fqr112,_fqr211,_fqr218,_fqr219,_fqr122,_fqr199,_fqr124,_fqr131,_fqr169,_fqr220],[4,5,9,7,1,8,5,9,9,36,28,5,(-16),4,(-5),13]⟩]
private theorem _fqk8:FQ.allOk 16 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr26,_fqr27,_fqr28],[2,1,1,2,3,3,1,1,(-4),1,(-2),1,2]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr22,_fqr23,_fqr24,_fqr30,_fqr26,_fqr27,_fqr28],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),1,4]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr31,_fqr27,_fqr28],[2,1,1,2,3,3,1,1,(-4),1,(-2),1,2]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr22,_fqr23,_fqr24,_fqr30,_fqr31,_fqr27,_fqr28],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),1,4]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr26,_fqr32,_fqr28],[2,1,1,2,3,3,1,1,(-4),1,(-2),(-1),2]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr22,_fqr23,_fqr24,_fqr30,_fqr26,_fqr32,_fqr28],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),(-1),4]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr31,_fqr32,_fqr28],[2,1,1,2,3,3,1,1,(-4),1,(-2),(-1),2]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr22,_fqr23,_fqr24,_fqr30,_fqr31,_fqr32,_fqr28],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),(-1),4]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr24,_fqr25,_fqr31,_fqr44,_fqr28],[2,1,1,2,3,3,1,1,(-4),1,(-2),(-1),2]⟩,⟨[_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr22,_fqr23,_fqr24,_fqr30,_fqr31,_fqr44,_fqr28],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),(-1),4]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr36,_fqr52,_fqr18,_fqr19,_fqr20,_fqr21,_fqr56,_fqr60,_fqr39,_fqr23,_fqr40,_fqr61,_fqr59],[12,2,1,2,2,2,6,16,19,12,3,3,3,2,3,12]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr18,_fqr19,_fqr20,_fqr29,_fqr56,_fqr39,_fqr72,_fqr73,_fqr26,_fqr43,_fqr74,_fqr59],[2,6,1,1,1,1,1,10,1,6,3,(-1),8,2,2]⟩,⟨[_fqr16,_fqr33,_fqr35,_fqr18,_fqr19,_fqr20,_fqr29,_fqr56,_fqr39,_fqr72,_fqr73,_fqr31,_fqr43,_fqr74,_fqr59],[2,6,1,1,1,1,1,10,1,6,3,(-1),8,2,2]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr111,_fqr194,_fqr195,_fqr196,_fqr197,_fqr198,_fqr199,_fqr124,_fqr131,_fqr121,_fqr200,_fqr201],[12,(-2),26,4,14,16,24,13,4,13,56,19,6,(-46),80,44,11,56]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr111,_fqr194,_fqr195,_fqr196,_fqr197,_fqr210,_fqr199,_fqr124,_fqr131,_fqr121,_fqr200,_fqr201],[12,(-2),26,4,14,16,24,13,4,13,56,19,6,(-46),61,25,11,56]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr123,_fqr111,_fqr211,_fqr195,_fqr187,_fqr212,_fqr185,_fqr124,_fqr131,_fqr121,_fqr213,_fqr214],[9,(-10),5,5,10,5,3,18,5,5,5,16,8,(-15),52,13,4,4]⟩,⟨[_fqr105,_fqr106,_fqr136,_fqr137,_fqr108,_fqr119,_fqr123,_fqr111,_fqr211,_fqr195,_fqr187,_fqr212,_fqr186,_fqr124,_fqr131,_fqr121,_fqr213,_fqr214],[9,(-10),5,5,10,5,3,18,5,5,5,16,8,(-15),44,5,4,4]⟩]
private theorem _fqk9:FQ.allOk 17 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37,_fqr20,_fqr21,_fqr38,_fqr39,_fqr23,_fqr40,_fqr41,_fqr42,_fqr26,_fqr43,_fqr44,_fqr45,_fqr46],[15,5,8,1,5,16,19,25,8,6,2,3,(-30),8,(-12),8,(-10),4,15]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr36,_fqr37,_fqr20,_fqr21,_fqr47,_fqr38,_fqr39,_fqr48,_fqr41,_fqr42,_fqr26,_fqr43,_fqr44,_fqr49,_fqr46],[4,4,3,1,12,6,8,3,3,2,1,(-8),6,1,16,(-1),4,4]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37,_fqr20,_fqr21,_fqr50,_fqr38,_fqr39,_fqr48,_fqr40,_fqr41,_fqr51,_fqr26,_fqr46],[6,2,4,2,2,9,8,10,1,2,2,1,2,(-12),2,(-4),6]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr52,_fqr18,_fqr37,_fqr20,_fqr21,_fqr86,_fqr96,_fqr24,_fqr88,_fqr26,_fqr43,_fqr32,_fqr74,_fqr93],[8,20,19,16,1,36,16,76,10,4,48,19,32,19,1,32,44,6,40]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr52,_fqr18,_fqr37,_fqr20,_fqr21,_fqr86,_fqr96,_fqr24,_fqr88,_fqr31,_fqr43,_fqr32,_fqr74,_fqr93],[8,20,19,16,1,36,16,76,10,4,48,19,32,19,1,32,44,6,40]⟩]
private theorem _fqk10:FQ.allOk 18 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr62,_fqr20,_fqr21,_fqr63,_fqr64,_fqr48,_fqr41,_fqr65,_fqr66,_fqr26,_fqr43,_fqr27,_fqr67,_fqr68],[48,40,7,16,40,16,28,128,160,100,7,40,(-80),7,112,(-23),192,20,32,32]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr62,_fqr20,_fqr21,_fqr63,_fqr64,_fqr48,_fqr41,_fqr65,_fqr66,_fqr31,_fqr43,_fqr27,_fqr67,_fqr68],[48,40,7,16,40,16,28,128,160,100,7,40,(-80),7,112,(-23),192,20,32,32]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr62,_fqr20,_fqr21,_fqr69,_fqr63,_fqr64,_fqr23,_fqr40,_fqr41,_fqr65,_fqr66,_fqr31,_fqr70,_fqr71],[48,4,1,32,4,28,6,68,68,2,84,1,12,16,(-32),1,24,(-29),(-96),16]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr75,_fqr20,_fqr60,_fqr48,_fqr57,_fqr76,_fqr77,_fqr26,_fqr43,_fqr27,_fqr78,_fqr79,_fqr80,_fqr74],[12,24,3,4,4,18,3,10,(-12),3,12,(-27),48,30,28,84,48,54]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr75,_fqr20,_fqr56,_fqr60,_fqr23,_fqr48,_fqr57,_fqr76,_fqr77,_fqr26,_fqr43,_fqr81,_fqr80,_fqr74,_fqr59],[100,24,3,4,34,178,148,3,30,38,(-40),3,12,(-27),160,90,48,40,60]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr82,_fqr20,_fqr21,_fqr56,_fqr47,_fqr39,_fqr57,_fqr76,_fqr83,_fqr77,_fqr26,_fqr43,_fqr27,_fqr84,_fqr80,_fqr85],[156,48,19,123,262,312,448,19,104,(-364),19,500,76,(-171),624,176,268,54,208]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr75,_fqr20,_fqr21,_fqr50,_fqr86,_fqr87,_fqr24,_fqr88,_fqr89,_fqr90,_fqr26,_fqr43,_fqr27,_fqr91],[16,40,3,32,8,32,20,32,4,156,3,(-16),3,152,16,(-35),64,4,12]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr82,_fqr18,_fqr37,_fqr20,_fqr87,_fqr24,_fqr88,_fqr89,_fqr90,_fqr31,_fqr43,_fqr27,_fqr79,_fqr80,_fqr74,_fqr92],[8,20,13,16,16,16,34,10,13,(-40),13,76,18,(-65),32,46,64,34,40,32]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr37,_fqr20,_fqr21,_fqr50,_fqr87,_fqr40,_fqr24,_fqr88,_fqr89,_fqr90,_fqr31,_fqr43,_fqr27,_fqr91],[56,28,39,80,12,48,162,62,80,14,39,32,(-56),39,100,8,(-103),(-160),14,18]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr75,_fqr37,_fqr20,_fqr87,_fqr40,_fqr24,_fqr88,_fqr89,_fqr90,_fqr31,_fqr43,_fqr81,_fqr74,_fqr93],[15,13,18,23,1,6,10,66,17,18,7,(-6),18,48,6,(-36),(-24),11,6,9]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr62,_fqr20,_fqr21,_fqr69,_fqr63,_fqr94,_fqr23,_fqr40,_fqr41,_fqr65,_fqr66,_fqr31,_fqr70,_fqr71],[43,5,1,31,4,26,6,61,61,2,80,1,10,15,(-30),1,24,(-27),(-88),13]⟩,⟨[_fqr16,_fqr33,_fqr34,_fqr35,_fqr36,_fqr18,_fqr62,_fqr97,_fqr20,_fqr21,_fqr63,_fqr94,_fqr40,_fqr41,_fqr65,_fqr66,_fqr31,_fqr70,_fqr32,_fqr71],[10,4,2,14,2,8,3,5,14,14,24,2,6,(-8),2,12,(-10),(-32),1,2]⟩]
private theorem _fqk11:FQ.allOk 19 _fqc11=true:=by decide +kernel
end _FQCerts


set_option linter.all false

section UnitFrame53Part3
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem companionFrame53_3 {k l s a d o Z i b e:ℤ}
  (m:0 ≤ i)
  (f:0≤b)
  (n:0 ≤ -i+e)
  (p:0≤1-e)
  (q:0≤1+2*d-o)
  (r:0 ≤ -a-2*d+3*o+i)
  (t:0≤1-Z)
  (g:0≤a-Z)
  (h:0 ≤ -l+2*s-o)
  (u:0 ≤ -d+o-Z+i)
  (j:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (c:0 ≤ -1-d∨0≤d)
  (v:0 ≤ -1-o∨0≤o) :
    0≤3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i ≤ -1:=by clear * - hneg; omega
 rcases c with c|c
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk2 0 hc f n p q r g h j c
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk1 0 hc m f t g h u j c
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame53Part3

section UnitFrame52Fourth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 7000000 in
theorem frame524 {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s6:H≥0)
  (s9:y≥0)
  (s10:y≤1)
  (s13:a≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s27:4*pole₀≤π₀+1-y)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s31:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H≥0)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s33:9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s36:v=R+T-4∨v=R+T)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s60:k+2*i≥4∨k+2*i=2∨k+2*i=0)
  (s85:pole₀≤0∨pole₀≥1)
  (s111:d≤2∨d≥3)
  (s121:zd≤0∨zd≥1)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s192:o-l+2*zd-2*a-4*R ≤ -8∨o-l+2*zd-2*a-4*R≥0)
  (s198:v-2*T ≤ -8∨v-2*T≥0)
  (s199:v-2*T≤0∨v-2*T≥8) :
  0≤10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H:=by
 by_contra! hneg
 have hc:10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H ≤ -1:=by clear * - hneg; omega
 rcases s199 with s199 | s199
 ·rcases s36 with s36 | s36
  ·rcases s198 with s198 | s198
   ·rcases s60 with s60 | s60 | s60
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 0 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 1 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 2 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 3 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 2 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 3 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 4 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 5 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 6 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 7 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 6 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 7 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·rcases s85 with s85 | s85
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk10 0 hc s0 s4 s6 s10 s20 s23 s24 s29 s31 s32 s35 s36 s37 s47.1 s47.2 s60 s85 s198
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk10 1 hc s0 s4 s10 s20 s23 s24 s27 s29 s31 s33 s36 s37 s47.1 s47.2 s60 s85 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk10 2 hc s0 s4 s6 s10 s20 s23 s24 s25 s29 s31 s33 s35 s36 s37 s47.1 s198
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 8 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 9 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
     ·rcases s37 with s37 | s37
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 8 hc s4 s15 s20 s23 s24 s29 s32 s36 s37 s47.1 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 9 hc s4 s15 s20 s23 s24 s25 s29 s32 s36 s37 s47.1 s60 s198
   ·rcases s38 with s38 | s38 | s38
    ·rcases s47 with s47 | s47 | s47
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 0 hc s0 s6 s10 s13 s17 s23 s24 s26 s31 s32 s35 s38 s47.1 s198
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 1 hc s0 s6 s10 s13 s17 s23 s24 s26 s31 s32 s35 s38 s47.1 s198
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 1 hc s0 s6 s10 s13 s17 s23 s24 s26 s31 s32 s35 s38 s47.1 s198
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 0 hc s0 s6 s10 s13 s15 s17 s20 s23 s24 s25 s26 s32 s35 s36 s38 s198
    ·rcases s37 with s37 | s37
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 10 hc s0 s6 s10 s13 s15 s20 s23 s24 s26 s28 s31 s32 s35 s37 s198
     ·rcases s60 with s60 | s60 | s60
      ·rcases s192 with s192 | s192
       ·rcases s47 with s47 | s47 | s47
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 0 hc s0 s4 s6 s10 s15 s19 s23 s24 s26 s28 s33 s36 s37 s38 s47.1 s47.2 s60 s192 s199
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 1 hc s0 s4 s6 s10 s15 s19 s23 s24 s26 s28 s33 s36 s37 s38 s47.1 s47.2 s60 s192 s199
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 2 hc s0 s4 s6 s10 s15 s19 s23 s24 s25 s26 s28 s32 s35 s36 s37 s38 s47.1 s47.2 s198
       ·rcases s47 with s47 | s47 | s47
        ·rcases s44 with s44 | s44
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 11 hc s0 s6 s15 s20 s23 s25 s26 s31 s38 s44 s47.1 s47.2 s192 s198
         ·rcases s181 with s181 | s181
          ·rcases s111 with s111 | s111
           ·rcases s121 with s121 | s121
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 3 hc s0 s4 s6 s16 s23 s28 s33 s36 s37 s44 s47.1 s47.2 s60 s111 s121 s181 s192
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 4 hc s0 s4 s6 s16 s23 s26 s28 s32 s33 s36 s37 s44 s47.1 s47.2 s121 s181 s192 s198
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 5 hc s0 s4 s9 s23 s24 s26 s27 s31 s36 s37 s38 s44 s47.1 s47.2 s60 s111 s181 s199
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 6 hc s0 s4 s6 s10 s16 s23 s24 s25 s26 s28 s36 s37 s38 s44 s47.1 s47.2 s60 s181
        ·rcases s44 with s44 | s44
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 12 hc s0 s6 s15 s20 s23 s25 s26 s31 s38 s44 s47.1 s47.2 s192 s198
         ·rcases s121 with s121 | s121
          ·rcases s181 with s181 | s181
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 7 hc s0 s4 s6 s9 s15 s20 s23 s28 s36 s37 s38 s44 s47.1 s47.2 s60 s121 s181 s192 s199
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 8 hc s0 s4 s6 s10 s15 s20 s23 s24 s25 s28 s35 s36 s37 s38 s44 s47.1 s47.2 s60 s181
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 9 hc s0 s4 s6 s10 s15 s16 s20 s23 s28 s35 s36 s37 s38 s44 s47.1 s47.2 s121 s192 s198
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 10 hc s0 s4 s6 s10 s15 s19 s23 s24 s25 s26 s27 s32 s35 s36 s37 s38 s47.1 s47.2 s198
      ·rcases s47 with s47 | s47 | s47
       ·rcases s192 with s192 | s192
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 2 hc s0 s6 s10 s13 s15 s23 s24 s26 s33 s36 s47.1 s47.2 s60 s192 s198
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk10 3 hc s0 s4 s6 s10 s13 s15 s20 s23 s24 s26 s27 s36 s37 s47.1 s47.2 s60 s192 s198
       ·rcases s192 with s192 | s192
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 3 hc s0 s6 s10 s13 s15 s23 s24 s26 s33 s36 s47.1 s47.2 s60 s192 s198
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk10 4 hc s0 s4 s6 s10 s13 s15 s20 s23 s24 s26 s27 s36 s37 s47.1 s47.2 s60 s192 s198
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk11 11 hc s0 s4 s6 s10 s15 s19 s20 s23 s24 s26 s27 s35 s36 s37 s38 s47.1 s47.2 s60 s198
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 0 hc s16 s23 s24 s26 s32 s60 s198
  ·rcases s47 with s47 | s47 | s47
   ·rcases s60 with s60 | s60 | s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 4 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 5 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 6 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
   ·rcases s60 with s60 | s60 | s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 7 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 8 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 9 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
   ·rcases s60 with s60 | s60 | s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 7 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 8 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 9 hc s15 s20 s23 s24 s25 s26 s32 s36 s47.1 s60
 ·rcases s36 with s36 | s36
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 1 hc s0 s6 s10 s16 s20 s23 s24 s25 s26 s31 s32 s35 s36 s199
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 2 hc s0 s6 s10 s16 s20 s23 s24 s25 s26 s31 s32 s35 s36 s199
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame52Fourth

section UnitFrame52Eighth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 7000000 in
theorem frame528 {o g a y m k l R T d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s7:H+i≤1)
  (s9:y≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s34:10*k-13*pole₀+3*a+4*d-2*(a%2)+33*i-4*b+R+H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s41:m=0∨k≥m-2*i+b)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s51:k = -2*i∨k≥2-2*i)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s64:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s127:l-y≤0∨l-y≥2)
  (s134:a-(a%2)≤2∨a-(a%2)≥4)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s199:R-T≤0∨R-T≥8) :
  0≤7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R:=by
 by_contra! hneg
 have hc:7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R ≤ -1:=by clear * - hneg; omega
 rcases s47 with s47 | s47 | s47
 ·rcases s41 with s41 | s41
  ·rcases s51 with s51 | s51
   ·rcases s134 with s134 | s134
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 0 hc s0 s7 s9 s17 s21 s23 s25 s34 s41 s47.1 s47.2 s51 s134
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 1 hc s0 s7 s9 s15 s21 s23 s25 s34 s41 s47.1 s47.2 s51 s134
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 2 hc s0 s7 s9 s15 s17 s21 s23 s25 s34 s41 s47.1 s47.2 s51
  ·rcases s134 with s134 | s134
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 3 hc s0 s7 s9 s17 s21 s23 s25 s34 s41 s47.1 s47.2 s134
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 4 hc s0 s7 s9 s15 s21 s23 s25 s34 s41 s47.1 s47.2 s134
 ·rcases s41 with s41 | s41
  ·rcases s51 with s51 | s51
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 5 hc s0 s7 s9 s15 s16 s21 s23 s25 s34 s41 s47.1 s47.2 s51
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 6 hc s0 s7 s9 s15 s16 s21 s23 s25 s34 s41 s47.1 s47.2 s51
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 7 hc s0 s7 s9 s15 s16 s21 s23 s25 s34 s41 s47.1 s47.2
 ·rcases s51 with s51 | s51
  ·rcases s62 with s62 | s62 | s62
   ·rcases s38 with s38 | s38 | s38
    ·rcases s59 with s59 | s59 | s59
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 s4 s47.1 s59
     ·rcases s41 with s41 | s41
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk3 0 hc s16 s21 s23 s25 s38 s41 s47.1 s47.2 s51 s59.2 s62
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk3 1 hc s16 s21 s23 s25 s38 s41 s47.1 s47.2 s51 s59.2 s62
     ·rcases s41 with s41 | s41
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk3 2 hc s16 s21 s23 s25 s38 s41 s47.1 s47.2 s51 s59.2 s62
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk3 3 hc s16 s21 s23 s25 s38 s41 s47.1 s47.2 s51 s59.2 s62
    ·rcases s41 with s41 | s41
     ·rcases s37 with s37 | s37
      ·rcases s127 with s127 | s127
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 3 hc s0 s4 s7 s15 s21 s23 s25 s29 s35 s37 s38 s41 s47.1 s47.2 s51 s127
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 8 hc s0 s7 s9 s21 s23 s32 s38 s47.1 s51 s62 s127
      ·rcases s127 with s127 | s127
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 4 hc s0 s4 s7 s15 s21 s23 s25 s29 s35 s37 s38 s41 s47.1 s47.2 s51 s127
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 8 hc s0 s7 s9 s21 s23 s32 s38 s47.1 s51 s62 s127
     ·rcases s127 with s127 | s127
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 1 hc s0 s7 s15 s23 s25 s32 s35 s38 s41 s47.1 s47.2 s51 s127
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 8 hc s0 s7 s9 s21 s23 s32 s38 s47.1 s51 s62 s127
    ·rcases s59 with s59 | s59 | s59
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 s4 s47.1 s59
     ·rcases s181 with s181 | s181
      ·rcases s43 with s43 | s43
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk3 4 hc s16 s21 s23 s43 s47.1 s47.2 s51 s59.1 s59.2 s62 s181
       ·rcases s199 with s199 | s199
        ·rcases s127 with s127 | s127
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk4 0 hc s15 s38 s43 s47.1 s47.2 s51 s59.1 s59.2 s127 s181 s199
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 2 s0 s7 s9 s21 s23 s26 s34 s38 s47.1 s47.2 s51 s59.1 s62 s127 s199
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk4 1 hc s16 s21 s23 s26 s38 s47.1 s47.2 s51 s59.1 s59.2 s62 s199
      ·rcases s41 with s41 | s41
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk4 2 hc s15 s16 s23 s25 s26 s38 s41 s47.1 s47.2 s59.1 s181
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk4 3 hc s15 s16 s23 s25 s26 s38 s41 s47.1 s47.2 s51 s59.1 s181
     ·rcases s41 with s41 | s41
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 9 hc s16 s21 s23 s25 s26 s38 s41 s47.1 s47.2 s51 s59.1 s59.2 s62
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 10 hc s16 s21 s23 s25 s26 s38 s41 s47.1 s47.2 s51 s59.1 s59.2 s62
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 1 s47.1 s51 s62
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 2 s47.1 s51 s62
  ·rcases s38 with s38 | s38 | s38
   ·rcases s41 with s41 | s41
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 11 hc s0 s7 s16 s21 s23 s25 s34 s38 s41 s47.1 s47.2 s51
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk5 12 hc s0 s7 s16 s21 s23 s25 s34 s38 s41 s47.1 s47.2 s51
   ·rcases s37 with s37 | s37
    ·rcases s41 with s41 | s41
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 5 hc s0 s4 s7 s9 s15 s21 s23 s24 s29 s35 s37 s38 s41 s47.1 s47.2 s51
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 6 hc s0 s4 s7 s9 s15 s21 s23 s24 s29 s35 s37 s38 s41 s47.1 s47.2 s51
    ·rcases s41 with s41 | s41
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 7 hc s0 s4 s7 s9 s15 s21 s23 s24 s29 s35 s37 s38 s41 s47.1 s47.2 s51
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 8 hc s0 s4 s7 s9 s15 s21 s23 s24 s29 s35 s37 s38 s41 s47.1 s47.2 s51
   ·rcases s37 with s37 | s37
    ·rcases s59 with s59 | s59 | s59
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 s4 s47.1 s59
     ·rcases s41 with s41 | s41
      ·rcases s64 with s64 | s64
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 3 hc s15 s21 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s59.2 s64
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 4 hc s15 s21 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s59.2 s64
      ·rcases s64 with s64 | s64
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 5 hc s15 s21 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s59.2 s64
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 6 hc s15 s21 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s59.2 s64
     ·rcases s41 with s41 | s41
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 7 hc s15 s16 s21 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s59.2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 8 hc s15 s16 s21 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s59.2
    ·rcases s64 with s64 | s64
     ·rcases s199 with s199 | s199
      ·rcases s41 with s41 | s41
       ·rcases s44 with s44 | s44
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 13 hc s0 s4 s7 s9 s15 s23 s29 s34 s37 s38 s41 s44 s47.1 s47.2 s51 s64 s199
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 10 hc s4 s9 s15 s16 s23 s29 s37 s38 s41 s44 s47.1 s47.2 s51 s64 s199
       ·rcases s44 with s44 | s44
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 14 hc s0 s4 s7 s9 s15 s23 s29 s34 s37 s38 s41 s44 s47.1 s47.2 s51 s64 s199
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 11 hc s4 s9 s15 s16 s23 s29 s37 s38 s41 s44 s47.1 s47.2 s51 s64 s199
      ·rcases s41 with s41 | s41
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 15 hc s0 s4 s7 s9 s15 s16 s23 s28 s34 s37 s38 s41 s47.1 s47.2 s51 s64 s199
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 16 hc s0 s4 s7 s9 s15 s16 s23 s28 s34 s37 s38 s41 s47.1 s47.2 s51 s64 s199
     ·rcases s59 with s59 | s59 | s59
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk0 0 s4 s47.1 s59
      ·rcases s41 with s41 | s41
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 9 hc s4 s15 s16 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s64
       ·rcases s44 with s44 | s44
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 9 hc s0 s4 s9 s15 s23 s25 s28 s37 s38 s41 s44 s47.1 s47.2 s51 s59.1 s64
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 12 hc s4 s9 s15 s16 s23 s28 s37 s38 s41 s44 s47.1 s47.2 s51 s59.1 s64
      ·rcases s41 with s41 | s41
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk6 10 hc s4 s15 s16 s23 s25 s28 s37 s38 s41 s47.1 s47.2 s51 s59.1 s64
       ·rcases s44 with s44 | s44
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 10 hc s0 s4 s15 s16 s23 s25 s28 s37 s38 s41 s44 s47.1 s47.2 s59.2 s64
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk7 13 hc s4 s15 s16 s23 s25 s28 s37 s38 s41 s44 s47.1 s47.2 s59.2 s64
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame52Eighth

section UnitFrame52Even
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 8000000 in
theorem frame523 {o g a y m k l R T d pole₀ π₀ zd i e b v H Ex:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s6:H≥0)
  (s8:Ex≥H)
  (s13:a≥0)
  (s16:(a%2)≤a)
  (s18:m≥0)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s21:2*o+y-a ≥ -i)
  (s24:zd≥0)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v≥0)
  (s36:2*v≥R+T-2)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s39:4*R≥m-2*i-2*a∨2*R≥o+2*g-m-i-a)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s46:y=0∨y=1)
  (s54:d = -1∨d=0∨d≥1)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s61:(a%2)=0∨k = -2∨k=2∨k≥6)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s65:pole₀≤0∨4*pole₀≤π₀-4*zd∨4*pole₀ ≤ -y-4*T)
  (s69:e=0∨i=1∨a=0∨Ex≥1)
  (s73:m=0∨a≥m-e+i∨m≥a+e-i+2)
  (s74:b=0∨m=0∨k≥m-2*i+1)
  (s75:v ≤ -2∨v ≥ -1)
  (s76:R ≤ -1∨R≥0)
  (s77:a-(a%2)≤2∨a-(a%2)≥4)
  (s83:v-T ≤ -2∨v-T≥0)
  (s86:2*y-o-l+2*g-2*a ≤ -8∨2*y-o-l+2*g-2*a ≥ -4)
  (s91:v-T≤0∨v-T≥2)
  (s94:a-(a%2)≤6∨a-(a%2)≥8) :
  0≤6*k-pole₀+2*a+23*i-5*b+7*v+Ex:=by
 rcases s91 with s91 | s91
 ·rcases s43 with s43 | s43
  ·rcases s37 with s37 | s37
   ·rcases s61 with s61 | s61 | s61 | s61
    ·rcases s62 with s62 | s62 | s62
     ·clear * - s61 s62; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s20 s26 s28 s29 s36 s37 s43 s61 s62 s76 s77 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s62; omega
    ·clear * - s2 s4 s6 s8 s16 s18 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s16 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s61; omega
   ·rcases s62 with s62 | s62 | s62
    ·rcases s61 with s61 | s61 | s61 | s61
     ·clear * - s61 s62; omega
     ·clear * - s1 s2 s4 s6 s8 s16 s19 s20 s28 s29 s36 s37 s39 s43 s61 s62 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s16 s19 s20 s26 s28 s29 s36 s37 s39 s43 s61 s62 s74 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s19 s20 s26 s28 s36 s37 s39 s43 s61 s91; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s29 s36 s37 s39 s43 s62 s74 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s36 s37 s39 s43 s62; omega
  ·rcases s37 with s37 | s37
   ·rcases s77 with s77 | s77
    ·rcases s65 with s65 | s65 | s65
     ·rcases s76 with s76 | s76
      ·clear * - s1 s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s61 s65 s76 s77 s83; omega
      ·clear * - s1 s2 s6 s8 s13 s16 s18 s20 s26 s28 s36 s37 s62 s65 s76 s83; omega
     ·rcases s61 with s61 | s61 | s61 | s61
      ·clear * - s1 s2 s4 s6 s8 s13 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s76 s77 s83; omega
      ·clear * - s2 s4 s6 s8 s16 s18 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65; omega
     ·rcases s83 with s83 | s83
      ·clear * - s1 s2 s4 s6 s8 s18 s20 s29 s36 s37 s46 s65 s83; omega
      ·rcases s61 with s61 | s61 | s61 | s61
       ·rcases s62 with s62 | s62 | s62
        ·clear * - s61 s62; omega
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s83; omega
       ·rcases s62 with s62 | s62 | s62
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
        ·clear * - s61 s62; omega
        ·clear * - s61 s62; omega
       ·clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
       ·clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
    ·rcases s75 with s75 | s75
     ·rcases s61 with s61 | s61 | s61 | s61
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s65 s75 s83; omega
       ·clear * - s2 s4 s6 s8 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s75 s83 s94; omega
       ·clear * - s2 s4 s6 s8 s20 s26 s28 s29 s36 s37 s46 s61 s62 s65 s75 s83; omega
      ·clear * - s2 s4 s6 s8 s18 s20 s24 s26 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75; omega
     ·rcases s61 with s61 | s61 | s61 | s61
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s1 s2 s6 s8 s61 s62 s65 s75 s77; omega
       ·clear * - s1 s2 s6 s8 s20 s24 s37 s61 s62 s65 s75 s77; omega
       ·clear * - s1 s2 s6 s8 s26 s46 s61 s62 s65 s75 s77; omega
      ·rcases s62 with s62 | s62 | s62
       ·clear * - s2 s6 s8 s18 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
       ·clear * - s61 s62; omega
       ·clear * - s61 s62; omega
      ·rcases s62 with s62 | s62 | s62
       ·clear * - s1 s2 s6 s8 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
       ·clear * - s61 s62; omega
       ·clear * - s61 s62; omega
      ·clear * - s1 s2 s6 s8 s13 s20 s24 s26 s37 s46 s61 s65 s75; omega
   ·rcases s83 with s83 | s83
    ·rcases s65 with s65 | s65 | s65
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s65 s76 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s24 s29 s36 s37 s39 s65 s76 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s46 s65 s76 s83; omega
    ·rcases s74 with s74 | s74 | s74
     ·rcases s73 with s73 | s73 | s73
      ·clear * - s1 s4 s6 s8 s13 s24 s26 s28 s37 s46 s65 s73 s74 s83; omega
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s1 s6 s8 s13 s16 s20 s26 s28 s37 s62 s65 s73 s74 s83; omega
       ·rcases s69 with s69 | s69 | s69 | s69
        ·clear * - s1 s6 s8 s24 s26 s28 s37 s65 s69 s73 s74 s83; omega
        ·clear * - s6 s8 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
        ·clear * - s1 s6 s8 s13 s16 s19 s20 s24 s26 s28 s36 s37 s39 s62 s65 s69 s73 s74 s83 s91; omega
        ·clear * - s1 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
       ·rcases s69 with s69 | s69 | s69 | s69
        ·clear * - s1 s6 s8 s26 s28 s37 s46 s65 s69 s73 s74 s83; omega
        ·clear * - s6 s8 s20 s28 s37 s46 s65 s69 s73 s74 s83; omega
        ·clear * - s1 s6 s8 s13 s16 s19 s20 s26 s28 s36 s37 s39 s46 s62 s65 s69 s73 s74 s83 s91; omega
        ·rcases s62 with s62 | s62 | s62
         ·rcases s59 with s59 | s59 | s59
          ·clear * - s1 s26 s28 s37 s46 s59 s65 s69 s73 s74 s83; omega
          ·clear * - s0 s1 s16 s20 s26 s28 s32 s36 s37 s39 s43 s59 s62 s65 s69 s73 s74 s83 s86; omega
          ·clear * - s1 s20 s28 s37 s59 s65 s69 s73 s74 s83; omega
         ·clear * - s13 s20 s26 s28 s37 s46 s62 s65 s69 s73 s74 s83; omega
         ·clear * - s0 s1 s20 s26 s28 s32 s36 s37 s39 s46 s59 s62 s65 s69 s73 s74 s83; omega
      ·rcases s39 with s39 | s39
       ·clear * - s1 s4 s6 s8 s13 s20 s24 s36 s37 s39 s46 s65 s73 s74 s91; omega
       ·rcases s61 with s61 | s61 | s61 | s61
        ·rcases s62 with s62 | s62 | s62
         ·clear * - s61 s62; omega
         ·clear * - s0 s4 s6 s8 s13 s19 s20 s26 s32 s36 s39 s59 s62 s73 s74; omega
         ·rcases s54 with s54 | s54 | s54
          ·clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s46 s54 s62 s74 s91; omega
          ·clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s43 s44 s46 s54 s61 s62 s74 s77 s86 s91; omega
          ·clear * - s0 s1 s4 s6 s8 s20 s32 s36 s39 s44 s46 s54 s62 s73 s74 s91; omega
        ·clear * - s0 s4 s6 s8 s16 s19 s20 s32 s36 s39 s59 s61 s62 s73 s74 s91; omega
        ·rcases s62 with s62 | s62 | s62
         ·clear * - s0 s4 s6 s8 s16 s19 s20 s21 s32 s36 s39 s54 s59 s61 s62 s73 s74 s91; omega
         ·clear * - s61 s62; omega
         ·clear * - s61 s62; omega
        ·clear * - s0 s1 s4 s6 s8 s19 s20 s32 s36 s39 s44 s46 s61 s73 s74 s91; omega
     ·rcases s62 with s62 | s62 | s62
      ·rcases s61 with s61 | s61 | s61 | s61
       ·clear * - s61 s62; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
      ·clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
      ·clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s19 s24 s28 s36 s37 s39 s46 s65 s74 s83; omega
 ·rcases s39 with s39 | s39
  ·clear * - s2 s4 s6 s8 s13 s18 s20 s24 s26 s28 s36 s37 s39 s46 s65 s91; omega
  ·clear * - s0 s2 s4 s6 s8 s13 s18 s19 s20 s26 s28 s32 s36 s37 s39 s44 s46 s91; omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame52Even
