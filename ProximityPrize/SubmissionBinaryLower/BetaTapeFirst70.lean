import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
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
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.k 1))
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 12))
private noncomputable def _fqr10:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 0)) (.v 1)) (.mul 6 (.v 2)))
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1))) (.k 1))
private noncomputable def _fqr17:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr18:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.add (.v 2) (.k 1))
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 3))) (.k 1))
private noncomputable def _fqr22:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 5)) (.v 2)) (.v 3))
private noncomputable def _fqr23:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr24:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def _fqr26:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 6) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr27:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 3)) (.v 2)) (.v 5))
private noncomputable def _fqr28:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 6494277)))
private noncomputable def _fqr29:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 10)))
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 16))
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.add (.v 6) (.k 1))
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr35:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def _fqr36:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr37:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def _fqr38:FQ.R:=.le (.k 0) (.add (.v 3) (.k 1))
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 13))
private noncomputable def _fqr40:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 9))
private noncomputable def _fqr41:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 20))
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 10)))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 2)) (.k 2))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 11)))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 11)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr46:FQ.R:=.lt (.v 10) (.k 0)
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 10)))
private noncomputable def _fqr48:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 10)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 11)))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 16))
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 12)))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 12)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 10)))
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.k 1))
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr58:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.k 2)) (.v 11))
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr60:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def _fqr61:FQ.R:=.lt (.v 10) (.neg (.k 1))
private noncomputable def _fqr62:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 12)))
private noncomputable def _fqr63:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def _fqr64:FQ.R:=.le (.neg (.k 1)) (.v 12)
private noncomputable def _fqr65:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.k 2)) (.v 10))
private noncomputable def _fqr66:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def _fqr69:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 10)))
private noncomputable def _fqr70:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def _fqr71:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.mul 4 (.v 1))) (.k 1))) (.k 1))
private noncomputable def _fqr72:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def _fqr73:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 3) (.mul 4 (.v 2))) (.v 1))) (.k 1))
private noncomputable def _fqr74:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr75:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.k 12))
private noncomputable def _fqr76:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 3))) (.v 4)) (.sub (.add (.add (.v 1) (.v 4)) (.v 2)) (.mul 2 (.v 3))))) (.k 1))
private noncomputable def _fqr77:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 1)) (.v 0)) (.v 4))
private noncomputable def _fqr78:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr79:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))) (.mul 2 (.v 4)))
private noncomputable def _fqr80:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr81:FQ.R:=.lt (.v 4) (.k 0)
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 0)) (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr83:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def _fqr84:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def _fqr85:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.k 2)) (.v 12))
private noncomputable def _fqr86:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr87:FQ.R:=.lt (.v 11) (.k 0)
private noncomputable def _fqr88:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 13))
private noncomputable def _fqr89:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 11)))
private noncomputable def _fqr90:FQ.R:=.le (.neg (.k 1)) (.v 11)
private noncomputable def _fqr91:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def _fqr92:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 3))
private noncomputable def _fqr93:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr94:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def _fqr95:FQ.R:=.lt (.sub (.add (.v 4) (.mul 4 (.v 5))) (.v 1)) (.k 0)
private noncomputable def _fqr96:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4))
private noncomputable def _fqr97:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def _fqr98:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def _fqr99:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr100:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def _fqr101:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 7))
private noncomputable def _fqr102:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.neg (.k 1))
private noncomputable def _fqr103:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr104:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def _fqr105:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 4))) (.mul 2 (.v 3)))
private noncomputable def _fqr106:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def _fqr107:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 3136755)))
private noncomputable def _fqr108:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.k 1))
private noncomputable def _fqr109:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 1)) (.v 2)) (.mul 6 (.v 0)))
private noncomputable def _fqr110:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def _fqr111:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 1))) (.mul 4 (.v 3))) (.k 1))) (.k 1))
private noncomputable def _fqr112:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 0)))
private noncomputable def _fqr113:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 2) (.mul 4 (.v 1))) (.v 0))) (.k 1))
private noncomputable def _fqr114:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 1) (.mul 4 (.v 0))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr115:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 0)))
private noncomputable def _fqr116:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def _fqr117:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def _fqr118:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 3) (.mul 4 (.v 0))) (.v 2))) (.k 1))
private noncomputable def _fqr119:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 2) (.mul 4 (.v 0))) (.v 3)) (.sub (.add (.add (.v 4) (.v 3)) (.v 5)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr120:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 4)) (.mul 5 (.v 5))) (.mul 2 (.v 0)))
private noncomputable def _fqr121:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 4))) (.mul 2 (.v 5)))
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def _fqr123:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def _fqr124:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1)) (.k 7)
private noncomputable def _fqr125:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 1)) (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr126:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr127:FQ.R:=.lt (.v 1) (.neg (.k 1))
private noncomputable def _fqr128:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 1)) (.v 3)) (.mul 6 (.v 4)))
private noncomputable def _fqr129:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr130:FQ.R:=.lt (.v 0) (.neg (.k 1))
private noncomputable def _fqr131:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))) (.k 1))
private noncomputable def _fqr132:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr133:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 5) (.mul 4 (.v 4))) (.v 0))) (.k 1))
private noncomputable def _fqr134:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 4))) (.v 0)) (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 4))))) (.k 1))
private noncomputable def _fqr135:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def _fqr136:FQ.R:=.lt (.v 11) (.neg (.k 1))
private noncomputable def _fqr137:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr138:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 3)) (.sub (.add (.add (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 0))))
private noncomputable def _fqr139:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 4)) (.mul 3 (.v 2))) (.mul 4 (.v 5))) (.k 1))
private noncomputable def _fqr140:FQ.R:=.lt (.v 3) (.neg (.k 1))
private noncomputable def _fqr141:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def _fqr142:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 0))
private noncomputable def _fqr143:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr144:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 5))
private noncomputable def _fqr145:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def _fqr146:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 11)))
private noncomputable def _fqr147:FQ.R:=.le (.k 3) (.v 10)
private noncomputable def _fqr148:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 2))
private noncomputable def _fqr149:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr150:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 12)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 13))
private noncomputable def _fqr151:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 13)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr152:FQ.R:=.lt (.v 12) (.k 0)
private noncomputable def _fqr153:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 13)) (.mul 2 (.v 14)))
private noncomputable def _fqr154:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 13)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr155:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr156:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr157:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr158:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def _fqr159:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def _fqr160:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 10))))
private noncomputable def _fqr161:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 11)))
private noncomputable def _fqr162:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr163:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def _fqr164:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def _fqr165:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def _fqr166:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr167:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3))))
private noncomputable def _fqr168:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 2)) (.v 4)) (.mul 6 (.v 0)))
private noncomputable def _fqr169:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 4))) (.mul 2 (.v 0)))
private noncomputable def _fqr170:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 1))) (.mul 4 (.v 5))) (.k 1))) (.k 1))
private noncomputable def _fqr171:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 5))) (.mul 2 (.v 0)))
private noncomputable def _fqr172:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def _fqr173:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 2) (.v 5)) (.v 6)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr174:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 6))) (.mul 2 (.v 0)))
private noncomputable def _fqr175:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 12))
private noncomputable def _fqr176:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr177:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 13)))
private noncomputable def _fqr178:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 13)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr179:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def _fqr180:FQ.R:=.lt (.v 13) (.k 1)
private noncomputable def _fqr181:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def _fqr182:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul 2 (.v 11)))
private noncomputable def _fqr183:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10))) (.mul 2 (.v 12)))
private noncomputable def _fqr184:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.v 12) (.v 10))) (.mul 2 (.v 13)))
private noncomputable def _fqr185:FQ.R:=.lt (.v 13) (.k 2)
private noncomputable def _fqr186:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 3)))
private noncomputable def _fqr187:FQ.R:=.le (.k 0) (.sub (.v 4) (.mul 2 (.v 5)))
private noncomputable def _fqr188:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 6)) (.sub (.add (.add (.v 2) (.v 6)) (.v 7)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr189:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 7))) (.mul 2 (.v 0)))
private noncomputable def _fqr190:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr191:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11))) (.mul 2 (.v 12)))
private noncomputable def _fqr192:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.v 12) (.v 11))) (.mul 2 (.v 13)))
private noncomputable def _fqr193:FQ.R:=.le (.k 0) (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr194:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul 2 (.v 12)))
private noncomputable def _fqr195:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.mul 4 (.v 6)) (.mul 4 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 4)) (.add (.mul 3 (.v 0)) (.k 1))) (.k 1))
private noncomputable def _fqr196:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr197:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.mul 4 (.v 6)) (.mul 4 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 4)) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))) (.k 1))
private noncomputable def _fqr198:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr199:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr200:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.v 11))
private noncomputable def _fqr201:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def _fqr202:FQ.R:=.le (.k 0) (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def _fqr203:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 0))) (.mul 2 (.v 5)))
private noncomputable def _fqr204:FQ.R:=.lt (.v 4) (.k 3)
private noncomputable def _fqr205:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.k 3)
private noncomputable def _fqr206:FQ.R:=.le (.k 3) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr207:FQ.R:=.le (.neg (.k 1)) (.v 10)
private noncomputable def _fqr208:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def _fqr209:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def _fqr210:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def _fqr211:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def _fqr212:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.v 11)) (.mul 2 (.v 13)))
private noncomputable def _fqr213:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))) (.k 1))
private noncomputable def _fqr214:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def _fqr215:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 3) (.v 0)) (.v 5)) (.mul 2 (.v 1))) (.v 6)) (.mul 2 (.v 7)))
private noncomputable def _fqr216:FQ.R:=.le (.k 0) (.sub (.add (.v 7) (.v 6)) (.mul 2 (.v 8)))
private noncomputable def _fqr217:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 6) (.mul 4 (.v 1))) (.v 0)) (.sub (.add (.add (.v 3) (.v 0)) (.v 5)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr218:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 5))) (.mul 2 (.v 1)))
private noncomputable def _fqr219:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def _fqr220:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 3) (.v 4)) (.mul 2 (.v 5))))
private noncomputable def _fqr221:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 4) (.v 1)) (.v 6)) (.mul 2 (.v 2))) (.v 7))) (.mul 2 (.v 8)))
private noncomputable def _fqr222:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr223:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 4)) (.mul 5 (.v 6))) (.mul 2 (.v 2)))
private noncomputable def _fqr224:FQ.R:=.lt (.v 8) (.k 3)
private noncomputable def _fqr225:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def _fqr226:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 12))
private noncomputable def _fqr227:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 11))
private noncomputable def _fqr228:FQ.R:=.lt (.v 12) (.k 3)
private noncomputable def _fqr229:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 15))
private noncomputable def _fqr230:FQ.R:=.le (.k 3) (.v 11)
private noncomputable def _fqr231:FQ.R:=.lt (.v 10) (.k 3)
private noncomputable def _fqr232:FQ.R:=.lt (.v 10) (.k 4)
private noncomputable def _fqr233:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def _fqr234:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 1))) (.neg (.k 3)))
private noncomputable def _fqr235:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 4) (.v 2)) (.mul 2 (.v 5))))
private noncomputable def _fqr236:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1)))) (.mul 2 (.v 6)))
private noncomputable def _fqr237:FQ.R:=.lt (.v 6) (.k 2)
private noncomputable def _fqr238:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.neg (.k 3)))
private noncomputable def _fqr239:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def _fqr240:FQ.R:=.le (.k 0) (.sub (.neg (.k 5)) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))))
private noncomputable def _fqr241:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def _fqr242:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 8))
private noncomputable def _fqr243:FQ.R:=.le (.k 0) (.add (.sub (.v 1) (.v 0)) (.mul 2 (.v 2)))
private noncomputable def _fqr244:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def _fqr245:FQ.R:=.le (.k 0) (.sub (.k 6) (.v 0))
private noncomputable def _fqr246:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 1) (.v 0)) (.mul 2 (.v 2))))
private noncomputable def _fqr247:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr248:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 5))
private noncomputable def _fqr249:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 11))
private noncomputable def _fqr250:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 3) (.v 0)) (.mul 2 (.v 4))))
private noncomputable def _fqr251:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 0)
private noncomputable def _fqr252:FQ.R:=.le (.k 4) (.v 4)
private noncomputable def _fqr253:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr254:FQ.R:=.le (.k 4) (.v 10)
private noncomputable def _fqr255:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def _fqr256:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.k 1))
private noncomputable def _fqr257:FQ.R:=.le (.k 0) (.sub (.neg (.v 3)) (.k 1))
private noncomputable def _fqr258:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0))
private noncomputable def _fqr259:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 8))
private noncomputable def _fqr260:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 3))) (.v 0))) (.k 1))
private noncomputable def _fqr261:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 2)) (.v 1)) (.v 0))
private noncomputable def _fqr262:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 0)) (.k 1))
private noncomputable def _fqr263:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 2))) (.v 3)) (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr264:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 0)) (.v 4)) (.v 3))
private noncomputable def _fqr265:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 0)) (.k 1))
private noncomputable def _fqr266:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr267:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr268:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.v 10))
private noncomputable def _fqr269:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr270:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2)))) (.mul 2 (.v 4)))
private noncomputable def _fqr271:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 1))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.neg (.k 4)))
private noncomputable def _fqr272:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr273:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 0)) (.v 2))
private noncomputable def _fqr274:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 1))) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.neg (.k 4)))
private noncomputable def _fqr275:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 4)) (.sub (.add (.add (.v 2) (.v 5)) (.v 3)) (.mul 2 (.v 1))))
private noncomputable def _fqr276:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 6) (.mul 4 (.v 1))) (.v 5))) (.k 1))
private noncomputable def _fqr277:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 2)) (.v 0)) (.v 5))
private noncomputable def _fqr278:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.mul 218210 (.v 10))) (.k 0)))
private noncomputable def _fqr279:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.neg (.k 4)))
private noncomputable def _fqr280:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def _fqr281:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 5)) (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4)))) (.k 2)) (.v 6))
private noncomputable def _fqr282:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 4)) (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr283:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def _fqr284:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 3))
private noncomputable def _fqr285:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 5))
private noncomputable def _fqr286:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr287:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def _fqr288:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.mul 4 (.v 4))) (.mul 4 (.v 1))) (.neg (.k 4)))
private noncomputable def _fqr289:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 3))) (.v 0)) (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))))) (.k 1))
private noncomputable def _fqr290:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 1)) (.v 4)) (.v 0))
private noncomputable def _fqr291:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 11)))
private noncomputable def _fqr292:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def _fqr293:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.sub (.add (.v 12) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr294:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.add (.sub (.add (.v 12) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr295:FQ.R:=.le (.k 0) (.sub (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 2)) (.v 12))
private noncomputable def _fqr296:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def _fqr297:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 0))
private noncomputable def _fqr298:FQ.R:=.le (.k 0) (.add (.sub (.v 3) (.v 0)) (.mul 2 (.v 4)))
private noncomputable def _fqr299:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def _fqr300:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def _fqr301:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 0))) (.v 1)) (.k 0))
private noncomputable def _fqr302:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.v 2)) (.k 0))
private noncomputable def _fqr303:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.mul 4 (.v 4))) (.mul 4 (.v 2))) (.neg (.k 4)))
private noncomputable def _fqr304:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 0))) (.v 1)) (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr305:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 2)) (.v 4)) (.v 1))
private noncomputable def _fqr306:FQ.R:=.le (.k 0) (.add (.sub (.v 4) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def _fqr307:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 1)
private noncomputable def _fqr308:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 11))))
private noncomputable def _fqr309:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def _fqr310:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr311:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def _fqr312:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 4145881)))
private noncomputable def _fqr313:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 16))
private noncomputable def _fqr314:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.k 1)))
private noncomputable def _fqr315:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 2))) (.v 1))) (.k 1))
private noncomputable def _fqr316:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr317:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.k 16))
private noncomputable def _fqr318:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.k 16))
private noncomputable def _fqr319:FQ.R:=.lt (.add (.sub (.add (.v 6) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.v 0)))) (.k 8)
private noncomputable def _fqr320:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 3)) (.mul 2 (.v 4)))
private noncomputable def _fqr321:FQ.R:=.le (.k 8) (.add (.sub (.add (.v 3) (.mul 4 (.v 2))) (.v 5)) (.sub (.add (.add (.v 0) (.v 5)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr322:FQ.R:=.le (.k 8) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr323:FQ.R:=.le (.k 8) (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr324:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4))) (.k 1))
private noncomputable def _fqr325:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr326:FQ.R:=.le (.k 8) (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr327:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3)))
private noncomputable def _fqr328:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 1) (.v 4)) (.v 2)) (.mul 2 (.v 3)))) (.mul 2 (.v 5)))
private noncomputable def _fqr329:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 6) (.mul 4 (.v 3))) (.v 4))) (.k 1))
private noncomputable def _fqr330:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 1)) (.v 0)) (.v 4))
private noncomputable def _fqr331:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 6) (.mul 4 (.v 3))) (.v 4)) (.sub (.add (.add (.v 1) (.v 4)) (.v 2)) (.mul 2 (.v 3))))) (.k 1))
private noncomputable def _fqr332:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def _fqr333:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr334:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def _fqr335:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 2) (.mul 4 (.v 3))) (.v 1))) (.k 1))
private noncomputable def _fqr336:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr337:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def _fqr338:FQ.R:=.le (.k 0) (.add (.add (.v 5) (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4)))) (.k 1))
private noncomputable def _fqr339:FQ.R:=.lt (.v 5) (.k 3)
private noncomputable def _fqr340:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 0)))
private noncomputable def _fqr341:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def _fqr342:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 10)))
private noncomputable def _fqr343:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def _fqr344:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0)))
private noncomputable def _fqr345:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 5)) (.sub (.add (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.v 0))))
private noncomputable def _fqr346:FQ.R:=.lt (.v 5) (.neg (.k 1))
private noncomputable def _fqr347:FQ.R:=.lt (.v 6) (.k 3)
private noncomputable def _fqr348:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 4))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def _fqr349:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.mul 5 (.v 0))) (.mul 3 (.v 1))) (.mul 32 (.v 3)))
private noncomputable def _fqr350:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3)))) (.mul 2 (.v 4)))
private noncomputable def _fqr351:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 0))) (.mul 8 (.v 3)))
private noncomputable def _fqr352:FQ.R:=.lt (.sub (.add (.v 2) (.mul 4 (.v 4))) (.v 1)) (.k 0)
private noncomputable def _fqr353:FQ.R:=.le (.k 0) (.sub (.add (.v 12) (.mul 4 (.v 2))) (.v 4))
private noncomputable def _fqr354:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 3 (.v 4)))
private noncomputable def _fqr355:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 4))) (.v 2)) (.mul 3 (.v 1)))
private noncomputable def _fqr356:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 5) (.v 2)) (.mul 2 (.v 6))))
private noncomputable def _fqr357:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 7)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr358:FQ.R:=.lt (.add (.sub (.add (.v 7) (.mul 4 (.v 4))) (.v 1)) (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 4)))) (.k 3)
private noncomputable def _fqr359:FQ.R:=.le (.k 3) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr360:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def _fqr361:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 5 (.v 4))) (.mul 3 (.v 0))) (.mul 32 (.v 2)))
private noncomputable def _fqr362:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 1))
private noncomputable def _fqr363:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr364:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def _fqr365:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def _fqr366:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3)))
private noncomputable def _fqr367:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 2)
private noncomputable def _fqr368:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr369:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.neg (.mul 83 (.v 0)))) (.mul 256670 (.v 4))) (.neg (.mul 1003978 (.v 2)))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.k 6494277)) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr370:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 6494277))
private noncomputable def _fqr371:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.neg (.mul 83 (.v 0)))) (.mul 256670 (.v 4))) (.neg (.mul 1003978 (.v 2)))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.k 3136755)) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr372:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 3136755))
private noncomputable def _fqr373:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.neg (.mul 83 (.v 0)))) (.mul 256670 (.v 4))) (.neg (.mul 1003978 (.v 2)))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.neg (.k 4145881))) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr374:FQ.R:=.le (.k 4145881) (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9)))
private noncomputable def _fqr375:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.neg (.mul 83 (.v 0)))) (.mul 256670 (.v 4))) (.neg (.mul 1003978 (.v 2)))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr376:FQ.R:=.le (.mul 953121 (.v 9)) (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 382204 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 942451 (.v 3))) (.mul 83 (.v 0))) (.mul 256670 (.v 4))) (.mul 1003978 (.v 2))) (.mul 1004038 (.v 5))) (.mul 771322 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr0,_fqr1],[1,1]⟩,⟨[_fqr1,_fqr0],[1,1]⟩,⟨[_fqr108,_fqr12],[1,1]⟩,⟨[_fqr108,_fqr166],[1,1]⟩,⟨[_fqr241,_fqr12],[1,1]⟩,⟨[_fqr0,_fqr333],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr2,_fqr1,_fqr3],[1,1,2]⟩,⟨[_fqr13,_fqr0,_fqr18],[1,1,2]⟩,⟨[_fqr13,_fqr142,_fqr143],[1,1,2]⟩,⟨[_fqr2,_fqr144,_fqr145],[1,1,2]⟩,⟨[_fqr13,_fqr108,_fqr18],[1,1,2]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr9,_fqr10,_fqr11,_fqr12],[1,128,20,12]⟩,⟨[_fqr101,_fqr102],[1,4]⟩,⟨[_fqr1,_fqr109,_fqr78,_fqr110],[32,5,3,1]⟩,⟨[_fqr104,_fqr5,_fqr113,_fqr17],[1,4,1,1]⟩,⟨[_fqr131,_fqr132],[1,1]⟩,⟨[_fqr104,_fqr5,_fqr113,_fqr172],[1,4,1,1]⟩,⟨[_fqr240,_fqr137],[1,4]⟩,⟨[_fqr242,_fqr243,_fqr72,_fqr244],[1,1,1,2]⟩,⟨[_fqr245,_fqr246,_fqr247,_fqr18],[1,1,2,1]⟩,⟨[_fqr259,_fqr10,_fqr11,_fqr12],[1,128,20,12]⟩,⟨[_fqr269,_fqr10,_fqr11,_fqr12],[1,128,20,12]⟩,⟨[_fqr269,_fqr10,_fqr1,_fqr11],[1,128,12,20]⟩,⟨[_fqr1,_fqr301,_fqr5,_fqr109],[128,1,13,20]⟩,⟨[_fqr313,_fqr10,_fqr1,_fqr11],[1,128,12,20]⟩,⟨[_fqr269,_fqr11,_fqr12,_fqr334],[1,20,12,128]⟩,⟨[_fqr362,_fqr307],[1,4]⟩,⟨[_fqr363,_fqr233,_fqr12,_fqr172],[1,1,1,2]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr6,_fqr7,_fqr8],[1,1,2,1,1]⟩,⟨[_fqr9,_fqr10,_fqr70,_fqr71,_fqr12],[1,8,15,5,12]⟩,⟨[_fqr4,_fqr78,_fqr7,_fqr8,_fqr100],[1,1,1,1,2]⟩,⟨[_fqr1,_fqr5,_fqr111,_fqr17,_fqr112],[8,15,5,12,4]⟩,⟨[_fqr13,_fqr117,_fqr118,_fqr8,_fqr18],[4,1,1,1,8]⟩,⟨[_fqr104,_fqr5,_fqr186,_fqr113,_fqr94],[1,4,1,1,2]⟩,⟨[_fqr1,_fqr256,_fqr257,_fqr258,_fqr17],[1,1,2,1,2]⟩,⟨[_fqr259,_fqr70,_fqr10,_fqr71,_fqr12],[1,15,8,5,12]⟩,⟨[_fqr12,_fqr5,_fqr6,_fqr7,_fqr8],[1,1,2,1,1]⟩,⟨[_fqr269,_fqr10,_fqr70,_fqr71,_fqr12],[1,8,15,5,12]⟩,⟨[_fqr12,_fqr5,_fqr7,_fqr8,_fqr106],[1,1,1,1,2]⟩,⟨[_fqr12,_fqr78,_fqr10,_fqr286,_fqr287],[1,1,1,1,2]⟩,⟨[_fqr269,_fqr70,_fqr10,_fqr1,_fqr71],[1,15,8,12,5]⟩,⟨[_fqr1,_fqr5,_fqr302,_fqr10,_fqr111],[8,15,1,13,5]⟩,⟨[_fqr12,_fqr5,_fqr10,_fqr257,_fqr286],[1,1,1,2,1]⟩,⟨[_fqr313,_fqr10,_fqr70,_fqr1,_fqr71],[1,8,15,12,5]⟩,⟨[_fqr12,_fqr78,_fqr6,_fqr7,_fqr8],[1,1,2,1,1]⟩,⟨[_fqr269,_fqr8,_fqr71,_fqr12,_fqr334],[1,15,5,12,8]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr13,_fqr14,_fqr15,_fqr16,_fqr17,_fqr18],[8,1,15,5,12,16]⟩,⟨[_fqr4,_fqr72,_fqr10,_fqr73,_fqr74,_fqr67],[1,1,8,2,1,1]⟩,⟨[_fqr79,_fqr80,_fqr81],[1,1,2]⟩,⟨[_fqr82,_fqr83,_fqr84],[1,1,2]⟩,⟨[_fqr103,_fqr104,_fqr8,_fqr105,_fqr106,_fqr81],[2,2,2,1,4,5]⟩,⟨[_fqr1,_fqr114,_fqr8,_fqr78,_fqr115],[12,5,3,5,1]⟩,⟨[_fqr13,_fqr10,_fqr8,_fqr124,_fqr115,_fqr18],[8,15,12,5,4,16]⟩,⟨[_fqr1,_fqr125,_fqr98,_fqr126,_fqr127],[1,4,8,1,8]⟩,⟨[_fqr82,_fqr128,_fqr129,_fqr130],[3,1,1,6]⟩,⟨[_fqr82,_fqr83,_fqr130],[1,1,2]⟩,⟨[_fqr1,_fqr167,_fqr78,_fqr168,_fqr169,_fqr94],[32,3,3,5,1,6]⟩,⟨[_fqr249,_fqr250,_fqr8,_fqr251,_fqr252],[1,1,1,4,2]⟩,⟨[_fqr104,_fqr256,_fqr70,_fqr260,_fqr261,_fqr17],[1,1,8,2,1,2]⟩,⟨[_fqr269,_fqr8,_fqr68,_fqr270,_fqr12,_fqr81],[1,20,32,20,12,40]⟩,⟨[_fqr12,_fqr72,_fqr10,_fqr73,_fqr74,_fqr67],[1,1,8,2,1,1]⟩,⟨[_fqr269,_fqr70,_fqr0,_fqr282,_fqr3,_fqr81],[1,4,4,4,16,8]⟩,⟨[_fqr297,_fqr298,_fqr20,_fqr17,_fqr299,_fqr300],[1,7,7,8,14,20]⟩,⟨[_fqr297,_fqr250,_fqr8,_fqr158,_fqr307],[1,1,1,2,4]⟩,⟨[_fqr12,_fqr72,_fqr10,_fqr70,_fqr315,_fqr316],[1,1,8,1,2,1]⟩,⟨[_fqr325,_fqr326],[1,1]⟩,⟨[_fqr269,_fqr8,_fqr270,_fqr68,_fqr12,_fqr81],[1,20,20,32,12,40]⟩,⟨[_fqr269,_fqr8,_fqr270,_fqr11,_fqr12,_fqr81],[1,16,16,4,12,32]⟩,⟨[_fqr269,_fqr8,_fqr270,_fqr71,_fqr12,_fqr81],[1,16,4,4,12,8]⟩,⟨[_fqr269,_fqr8,_fqr282,_fqr12,_fqr81,_fqr332],[1,20,20,12,40,32]⟩,⟨[_fqr12,_fqr72,_fqr335,_fqr336,_fqr67,_fqr337],[1,1,2,1,1,8]⟩,⟨[_fqr12,_fqr349,_fqr350,_fqr78,_fqr81],[15,1,20,15,40]⟩,⟨[_fqr12,_fqr72,_fqr7,_fqr8,_fqr67,_fqr352],[1,1,1,1,8,2]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr13,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23,_fqr18],[8,1,1,2,1,1,16]⟩,⟨[_fqr4,_fqr75,_fqr70,_fqr15,_fqr76,_fqr77,_fqr78],[10,1,48,10,20,10,22]⟩,⟨[_fqr4,_fqr72,_fqr92,_fqr93,_fqr23,_fqr94,_fqr95],[1,1,1,1,8,1,2]⟩,⟨[_fqr13,_fqr119,_fqr67,_fqr17,_fqr120,_fqr18],[12,5,3,5,1,24]⟩,⟨[_fqr121,_fqr122,_fqr123],[1,1,2]⟩,⟨[_fqr104,_fqr125,_fqr133,_fqr23,_fqr126,_fqr127],[1,4,2,2,1,8]⟩,⟨[_fqr104,_fqr125,_fqr134,_fqr23,_fqr126,_fqr127],[1,2,2,2,1,4]⟩,⟨[_fqr2,_fqr10,_fqr138,_fqr139,_fqr140,_fqr141],[8,1,4,1,8,16]⟩,⟨[_fqr4,_fqr78,_fqr156,_fqr17,_fqr157,_fqr158,_fqr159],[1,1,1,1,1,2,2]⟩,⟨[_fqr1,_fqr5,_fqr156,_fqr17,_fqr170,_fqr171,_fqr158],[8,15,12,12,5,4,24]⟩,⟨[_fqr201,_fqr202,_fqr117,_fqr23,_fqr203,_fqr204,_fqr127],[5,2,2,2,1,4,10]⟩,⟨[_fqr259,_fqr70,_fqr262,_fqr10,_fqr263,_fqr264,_fqr12],[1,10,10,48,20,10,32]⟩,⟨[_fqr12,_fqr5,_fqr10,_fqr271,_fqr272,_fqr273,_fqr8],[6,48,10,1,20,10,26]⟩,⟨[_fqr1,_fqr288,_fqr70,_fqr5,_fqr289,_fqr290,_fqr190],[4,1,48,20,20,4,12]⟩,⟨[_fqr1,_fqr5,_fqr303,_fqr10,_fqr304,_fqr305,_fqr190],[48,4,1,20,20,4,12]⟩,⟨[_fqr13,_fqr302,_fqr306,_fqr31,_fqr287,_fqr159,_fqr18],[8,1,7,7,20,14,16]⟩,⟨[_fqr12,_fqr5,_fqr156,_fqr17,_fqr157,_fqr158,_fqr311],[1,1,1,1,1,2,2]⟩,⟨[_fqr12,_fqr317,_fqr70,_fqr15,_fqr5,_fqr76,_fqr77],[10,1,48,10,22,20,10]⟩,⟨[_fqr313,_fqr314,_fqr320,_fqr321,_fqr299,_fqr141],[1,12,4,4,8,24]⟩,⟨[_fqr12,_fqr327,_fqr67,_fqr76,_fqr77,_fqr78,_fqr337],[10,1,10,20,10,22,48]⟩,⟨[_fqr82,_fqr338,_fqr339,_fqr130],[1,1,1,2]⟩,⟨[_fqr2,_fqr344,_fqr67,_fqr345,_fqr17,_fqr141,_fqr346],[32,1,20,20,12,64,40]⟩,⟨[_fqr201,_fqr351,_fqr306,_fqr31,_fqr8,_fqr159,_fqr300],[20,1,8,8,8,16,40]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr13,_fqr19,_fqr24,_fqr25,_fqr26,_fqr27,_fqr8,_fqr18],[48,10,1,10,20,10,22,96]⟩,⟨[_fqr1,_fqr167,_fqr78,_fqr173,_fqr174,_fqr94,_fqr158],[12,3,3,5,1,6,5]⟩,⟨[_fqr12,_fqr233,_fqr234,_fqr235,_fqr236,_fqr225,_fqr237,_fqr158],[20,32,1,12,20,24,40,12]⟩,⟨[_fqr12,_fqr5,_fqr274,_fqr275,_fqr276,_fqr277,_fqr17,_fqr81],[16,128,1,20,40,20,36,40]⟩,⟨[_fqr82,_fqr281,_fqr159,_fqr84,_fqr63],[1,1,2,2,1]⟩,⟨[_fqr13,_fqr17,_fqr318,_fqr25,_fqr70,_fqr27,_fqr18,_fqr319],[48,10,1,10,22,10,96,20]⟩,⟨[_fqr12,_fqr327,_fqr67,_fqr328,_fqr329,_fqr330,_fqr78,_fqr123],[4,1,16,20,8,4,16,40]⟩,⟨[_fqr12,_fqr327,_fqr67,_fqr328,_fqr331,_fqr330,_fqr78,_fqr123],[4,1,16,12,8,4,16,24]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr1,_fqr167,_fqr187,_fqr78,_fqr188,_fqr189,_fqr94,_fqr190],[12,3,5,3,5,1,6,10]⟩,⟨[_fqr12,_fqr78,_fqr355,_fqr356,_fqr23,_fqr357,_fqr67,_fqr63,_fqr358],[10,7,1,23,23,10,48,46,20]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr104,_fqr5,_fqr156,_fqr215,_fqr216,_fqr17,_fqr217,_fqr218,_fqr158,_fqr219],[5,44,6,5,10,6,15,2,12,20]⟩,⟨[_fqr4,_fqr78,_fqr68,_fqr220,_fqr221,_fqr8,_fqr222,_fqr223,_fqr224,_fqr225],[5,15,16,11,10,11,5,2,20,22]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr15,_fqr41,_fqr10,_fqr33,_fqr40,_fqr12,_fqr36],[1,24774,942451,1004038,256670,382204,11226550,771322,953121,193408,9229]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr43,_fqr15,_fqr49,_fqr33,_fqr35,_fqr40,_fqr36],[1,24774,942451,60,1003978,256670,382204,771322,571000,382121,9229]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr67,_fqr68,_fqr249,_fqr33,_fqr35,_fqr36,_fqr253],[1,24774,942451,1004038,256670,1003978,83,771322,953121,9229,1528484]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr10,_fqr33,_fqr35,_fqr34,_fqr36],[3,74322,911020,3012114,3941830,2827353,4527010,2313966,2859363,4711840,27687]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr10,_fqr35,_fqr193,_fqr40,_fqr36],[10,247740,3436379,10040380,5146520,9424510,2301372,4735462,7713220,4795748,92290]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr10,_fqr195,_fqr40,_fqr12,_fqr36],[10,247740,3436379,10040380,5146520,9424510,2301372,1928305,9531210,1049453,92290]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr10,_fqr15,_fqr265,_fqr35,_fqr197,_fqr40,_fqr36],[2,49548,764408,2008076,1077332,127679,1884902,21506,385661,1884736,18458]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr43,_fqr15,_fqr265,_fqr35,_fqr40,_fqr36,_fqr63],[1,24774,382204,60,1003978,256670,942451,10753,942368,9229,771322]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr23,_fqr67,_fqr68,_fqr314,_fqr33,_fqr35,_fqr36],[1,24774,942451,382204,1004038,256670,1003978,83,771322,953121,9229]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr43,_fqr31,_fqr193,_fqr35,_fqr40,_fqr36,_fqr143],[1,24774,942451,189366,1004038,514652,771322,181822,771299,9229,3085438]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr43,_fqr31,_fqr1,_fqr195,_fqr40,_fqr36,_fqr143],[2,49548,1884902,378732,2008076,1029304,793339,385661,1906242,18458,6170876]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr43,_fqr15,_fqr1,_fqr197,_fqr40,_fqr36,_fqr143],[2,49548,1884902,378732,2008076,127679,1179000,385661,1906242,18458,7713520]⟩,⟨[_fqr340,_fqr29,_fqr269,_fqr23,_fqr43,_fqr67,_fqr341,_fqr35,_fqr40,_fqr36,_fqr343],[4,99096,586365,240,4015912,4796484,942451,43012,3769472,36916,3085288]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr68,_fqr354,_fqr33,_fqr35,_fqr36,_fqr158,_fqr310],[1,24774,942451,1004038,1003978,83,771322,953121,9229,256421,1528484]⟩,⟨[_fqr369,_fqr370],[1,1]⟩,⟨[_fqr371,_fqr372],[1,1]⟩,⟨[_fqr373,_fqr374],[1,1]⟩,⟨[_fqr375,_fqr376],[1,1]⟩]
private theorem _fqk9:FQ.allOk 10 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr28,_fqr29,_fqr30,_fqr9,_fqr23,_fqr31,_fqr32,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37],[12,297288,18108040,816727,12048456,15767320,2827353,9255864,18847360,11437452,110748,36216080]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr38,_fqr23,_fqr15,_fqr39,_fqr33,_fqr35,_fqr40,_fqr36,_fqr37],[1,24774,5111286,2089063,1004038,256670,382204,771322,571000,382121,9229,10222572]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr15,_fqr41,_fqr10,_fqr47,_fqr48,_fqr40,_fqr12,_fqr36],[1,24774,942451,1004038,256670,382204,11226550,771322,771322,953121,193408,9229]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr43,_fqr15,_fqr49,_fqr47,_fqr48,_fqr35,_fqr40,_fqr36],[1,24774,942451,60,1003978,256670,382204,771322,771322,571000,382121,9229]⟩,⟨[_fqr28,_fqr29,_fqr55,_fqr9,_fqr23,_fqr43,_fqr31,_fqr51,_fqr56,_fqr40,_fqr36,_fqr57],[8,198192,9470924,390655,6085032,1947272,4117216,1884902,6170576,7624968,73832,18941848]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr9,_fqr43,_fqr15,_fqr51,_fqr65,_fqr40,_fqr66,_fqr36,_fqr18],[8,198192,6085032,1536945,8032304,510716,749305,3085288,7624968,1542644,73832,12342352]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr9,_fqr23,_fqr67,_fqr68,_fqr69,_fqr33,_fqr40,_fqr36,_fqr46],[3,74322,2827353,1384913,3012114,5536030,10637566,4766020,2313966,2859363,27687,9532040]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr9,_fqr23,_fqr31,_fqr51,_fqr35,_fqr56,_fqr40,_fqr36,_fqr37],[20,495480,4602744,2160503,20080760,10293040,4712255,9470924,15426440,9591496,184580,9205488]⟩,⟨[_fqr28,_fqr29,_fqr9,_fqr43,_fqr15,_fqr51,_fqr65,_fqr40,_fqr66,_fqr12,_fqr36,_fqr18],[8,198192,15687,8032304,510716,2270563,3085288,7624968,1542644,6085032,73832,12342352]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr43,_fqr31,_fqr88,_fqr47,_fqr33,_fqr36,_fqr57,_fqr91],[13,322062,12251863,12228652,823842,4305710,4586531,7642420,2384766,119977,15284840,12390573]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr68,_fqr98,_fqr88,_fqr33,_fqr35,_fqr99,_fqr36,_fqr37],[1,24774,560330,1004038,1003978,125451,382204,771322,953121,382121,9229,764242]⟩,⟨[_fqr28,_fqr29,_fqr9,_fqr23,_fqr31,_fqr10,_fqr32,_fqr47,_fqr35,_fqr40,_fqr36,_fqr57],[20,495480,2160503,20080760,10293040,4602744,4712255,15426440,9470924,9591496,184580,30852880]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr10,_fqr39,_fqr33,_fqr35,_fqr40,_fqr99,_fqr36,_fqr37],[1,24774,1832393,1004038,5111286,382204,771322,827670,125451,256670,9229,513340]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr23,_fqr10,_fqr41,_fqr33,_fqr35,_fqr40,_fqr99,_fqr36,_fqr37],[1,24774,685781,1004038,11226550,382204,771322,63262,889859,256670,9229,513340]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr68,_fqr98,_fqr33,_fqr40,_fqr99,_fqr12,_fqr36,_fqr57,_fqr78],[1,24774,1004038,4061610,685781,771322,953121,942451,1161977,9229,1884902,7644080]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr31,_fqr10,_fqr33,_fqr34,_fqr40,_fqr66,_fqr36,_fqr116],[1,24774,6482103,1004038,1847758,11226550,771322,7644080,953121,5539652,9229,11079304]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr33,_fqr35,_fqr34,_fqr40,_fqr99,_fqr36,_fqr78,_fqr37],[1,24774,1004038,2716586,771322,868828,2030805,84293,942451,9229,5613275,1884902]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr10,_fqr15,_fqr175,_fqr160,_fqr35,_fqr197,_fqr36,_fqr137,_fqr37],[4,99096,4016152,2154664,255358,942451,3769472,43012,771322,36916,2345460,7538944]⟩,⟨[_fqr107,_fqr29,_fqr55,_fqr38,_fqr23,_fqr98,_fqr33,_fqr35,_fqr17,_fqr36,_fqr206,_fqr207],[1,24774,4586531,942451,1004038,2800879,771322,953121,2053488,9229,3057549,9173062]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr175,_fqr160,_fqr33,_fqr35,_fqr193,_fqr36,_fqr137,_fqr37],[4,99096,4016152,1483265,942451,2263505,575343,1548979,2509945,36916,1843471,4527010]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr43,_fqr67,_fqr226,_fqr160,_fqr33,_fqr35,_fqr36,_fqr137,_fqr147],[4,99096,240,4015912,1026680,942451,3769472,3085288,43012,36916,2345460,7538944]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr67,_fqr229,_fqr160,_fqr33,_fqr176,_fqr17,_fqr36,_fqr147],[1,24774,942451,1004038,256670,382204,1146529,771322,193408,11226550,9229,2293058]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr67,_fqr68,_fqr248,_fqr135,_fqr33,_fqr35,_fqr36,_fqr137,_fqr232],[1,24774,1004038,256670,1003978,942451,83,771322,953204,9229,1528816,166]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr31,_fqr10,_fqr227,_fqr33,_fqr35,_fqr99,_fqr36,_fqr147],[1,24774,1706942,1004038,125451,5111286,382204,771322,953121,382121,9229,764242]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr43,_fqr67,_fqr49,_fqr160,_fqr33,_fqr35,_fqr36,_fqr254],[1,24774,942451,60,1003978,256670,382204,382121,771322,571000,9229,764242]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr43,_fqr67,_fqr175,_fqr101,_fqr160,_fqr33,_fqr35,_fqr36,_fqr254],[4,99096,240,4015912,1026680,942451,586365,3769472,3085288,43012,36916,7538944]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr10,_fqr35,_fqr266,_fqr40,_fqr66,_fqr36],[10,247740,3436379,10040380,7074825,11352815,17727812,878852,3856610,8652358,1928305,92290]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr10,_fqr267,_fqr40,_fqr66,_fqr12,_fqr36],[20,495480,7258419,20080760,6436430,22705630,23114472,7713220,19062420,3856610,2870228,184580]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr10,_fqr35,_fqr268,_fqr40,_fqr66,_fqr36],[10,247740,3436379,10040380,3218215,11352815,2301372,878852,3856610,8652358,1928305,92290]⟩,⟨[_fqr107,_fqr29,_fqr259,_fqr23,_fqr31,_fqr265,_fqr65,_fqr40,_fqr66,_fqr12,_fqr36,_fqr60],[16,396384,5613275,16064608,913170,20099106,10039780,15249936,5019890,3843864,147664,7738408]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr284,_fqr0,_fqr280,_fqr33,_fqr40,_fqr36],[1,24774,2089063,1004038,5111286,256670,382204,571000,218210,771322,953121,9229]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr285,_fqr280,_fqr33,_fqr40,_fqr12,_fqr36],[1,24774,942451,1004038,11226550,256670,382204,218210,771322,953121,193408,9229]⟩]
private theorem _fqk10:FQ.allOk 11 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr284,_fqr292,_fqr33,_fqr35,_fqr40,_fqr36],[1,24774,2089063,1004038,5111286,256670,382204,218210,771322,571000,382121,9229]⟩,⟨[_fqr312,_fqr29,_fqr30,_fqr8,_fqr23,_fqr31,_fqr314,_fqr33,_fqr34,_fqr35,_fqr36,_fqr37],[1,24774,11226550,942451,1004038,7387410,4586531,771322,7644080,953121,9229,22453100]⟩,⟨[_fqr312,_fqr29,_fqr313,_fqr23,_fqr31,_fqr33,_fqr11,_fqr40,_fqr99,_fqr36,_fqr323,_fqr143],[7,173418,436733,7028266,4800467,5399254,8554339,6671847,6597157,64603,13194314,40133925]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr23,_fqr31,_fqr33,_fqr324,_fqr35,_fqr99,_fqr36,_fqr323,_fqr143],[5,123870,3685511,5020190,11950907,3856610,12207513,4765605,1026744,46145,14261001,23959399]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr43,_fqr31,_fqr1,_fqr266,_fqr40,_fqr66,_fqr36,_fqr323,_fqr143],[2,49548,2256705,2008076,1428823,3010299,771322,1906242,371803,18458,27716,13717800]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr43,_fqr31,_fqr267,_fqr40,_fqr66,_fqr36,_fqr323,_fqr143],[7,173418,6778979,1234651,7028266,3420742,2699627,6671847,181822,64603,2335983,23779930]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr43,_fqr31,_fqr1,_fqr268,_fqr40,_fqr66,_fqr36,_fqr143],[2,49548,2270563,378732,2008076,643643,22017,771322,1906242,385661,18458,6170876]⟩,⟨[_fqr312,_fqr29,_fqr8,_fqr313,_fqr43,_fqr15,_fqr65,_fqr35,_fqr40,_fqr66,_fqr36,_fqr143],[4,99096,4541126,1143125,4016152,255358,1542644,1498610,2313874,771322,36916,6171176]⟩,⟨[_fqr340,_fqr29,_fqr23,_fqr98,_fqr341,_fqr342,_fqr35,_fqr56,_fqr36,_fqr334,_fqr207,_fqr287],[16,396384,16064608,8121816,4586531,18233508,15249936,12341152,147664,32855808,36467016,3266908]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr67,_fqr348,_fqr69,_fqr33,_fqr40,_fqr12,_fqr36,_fqr46],[8,198192,24379433,8032304,36326395,5613275,51112860,6170576,7624968,28655359,73832,102225720]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr31,_fqr135,_fqr33,_fqr35,_fqr17,_fqr36,_fqr206,_fqr360],[1,24774,942451,1004038,7387410,4586531,771322,5539652,11226550,9229,7644080,9173062]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr68,_fqr354,_fqr160,_fqr33,_fqr35,_fqr36,_fqr299,_fqr149],[1,24774,942451,1004038,1003978,382204,382121,771322,571000,9229,889942,764242]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr67,_fqr348,_fqr69,_fqr33,_fqr35,_fqr36,_fqr365,_fqr116],[8,198192,24379433,8032304,36326395,5613275,51112860,6170576,7624968,73832,36280327,102225720]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr98,_fqr354,_fqr348,_fqr47,_fqr33,_fqr35,_fqr36,_fqr37],[104,2576496,99250667,104419952,144522424,36280327,411921,61139360,19078128,99124584,959816,122278720]⟩,⟨[_fqr340,_fqr29,_fqr269,_fqr23,_fqr67,_fqr366,_fqr47,_fqr40,_fqr17,_fqr36,_fqr57,_fqr367],[12,297288,1769848,12048456,927369,2827353,9255864,11437452,6550016,110748,18511728,2367731]⟩]
private theorem _fqk11:FQ.allOk 11 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr28,_fqr29,_fqr42,_fqr9,_fqr23,_fqr43,_fqr15,_fqr32,_fqr44,_fqr45,_fqr35,_fqr36,_fqr46],[4,99096,9423680,1057549,3769712,246440,1026680,942451,3085288,3085288,3812484,36916,18847360]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr38,_fqr23,_fqr15,_fqr39,_fqr44,_fqr45,_fqr35,_fqr40,_fqr36,_fqr37],[1,24774,5111286,2089063,1004038,256670,382204,771322,771322,571000,382121,9229,10222572]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr38,_fqr23,_fqr31,_fqr51,_fqr35,_fqr58,_fqr59,_fqr36,_fqr37,_fqr60],[6,148644,42895588,17884072,6024228,13747310,764491,5718726,30574660,15287330,55374,85791176,56521388]⟩,⟨[_fqr28,_fqr29,_fqr9,_fqr43,_fqr15,_fqr51,_fqr48,_fqr35,_fqr58,_fqr59,_fqr36,_fqr3,_fqr61],[8,198192,3443187,8032304,14220716,2270563,13710000,7624968,3085288,1542644,73832,42497648,27420000]⟩,⟨[_fqr28,_fqr29,_fqr43,_fqr15,_fqr88,_fqr51,_fqr48,_fqr35,_fqr58,_fqr59,_fqr36,_fqr3,_fqr61],[8,198192,8032304,18811632,4590916,2270563,18300916,7624968,3085288,1542644,73832,60861312,36601832]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr23,_fqr31,_fqr88,_fqr51,_fqr89,_fqr35,_fqr36,_fqr37,_fqr63,_fqr90],[52,1288248,87179928,52209976,73769900,3266908,12251863,87116740,49562292,479908,174359856,40108744,174233480]⟩,⟨[_fqr28,_fqr29,_fqr38,_fqr9,_fqr23,_fqr88,_fqr47,_fqr35,_fqr59,_fqr36,_fqr57,_fqr96,_fqr97],[10,247740,13995687,3378794,10040380,57585,7713220,9531210,4571177,92290,15426440,575343,9717697]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr43,_fqr15,_fqr135,_fqr35,_fqr45,_fqr56,_fqr36,_fqr136,_fqr137,_fqr116],[2,49548,1884902,2008076,513415,121,1906363,1542719,1542644,18458,3085438,3057647,242]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr43,_fqr31,_fqr49,_fqr182,_fqr33,_fqr35,_fqr99,_fqr36,_fqr181],[1,24774,560330,60,1003978,125451,382204,764242,771322,953121,382121,9229,1528484]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr35,_fqr198,_fqr59,_fqr36,_fqr137,_fqr37],[40,990960,40161520,28299300,70911248,11352815,34609432,3515408,15426440,7713220,369160,9570804,69218864]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr67,_fqr68,_fqr182,_fqr33,_fqr35,_fqr99,_fqr36,_fqr205,_fqr137,_fqr181],[1,24774,1004038,885109,3517402,1884902,771322,953121,942451,9229,1570890,1842994,3769804]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr35,_fqr200,_fqr59,_fqr36,_fqr137,_fqr37],[40,990960,40161520,12872860,9205488,11352815,34609432,3515408,15426440,7713220,369160,9570804,69218864]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr31,_fqr33,_fqr208,_fqr35,_fqr66,_fqr17,_fqr36,_fqr230,_fqr231],[1,24774,5528982,1004038,2800879,771322,7644080,953121,4586531,11226550,9229,15288160,16817142]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr68,_fqr98,_fqr135,_fqr33,_fqr196,_fqr36,_fqr137,_fqr230,_fqr232,_fqr91],[1,24774,1004038,1003978,685781,942534,771322,942451,9229,1528816,1884902,1885068,1895655]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr68,_fqr98,_fqr135,_fqr33,_fqr35,_fqr196,_fqr36,_fqr231,_fqr137,_fqr230],[1,24774,1004038,1003978,685781,942534,771322,1895655,942451,9229,1885068,1528816,1884902]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr98,_fqr238,_fqr135,_fqr44,_fqr35,_fqr17,_fqr36,_fqr239,_fqr232],[10,247740,9424510,10040380,5146520,3436379,4628762,7713220,14159972,2301372,92290,15426440,9257524]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr43,_fqr31,_fqr226,_fqr33,_fqr208,_fqr35,_fqr99,_fqr36,_fqr137,_fqr230],[4,99096,3769712,246440,2507200,647961,3085288,2355920,3812484,1177960,36916,3052236,4711840]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr229,_fqr160,_fqr33,_fqr35,_fqr196,_fqr36,_fqr37,_fqr230],[1,24774,1004038,685781,11226550,382204,204078,771322,749043,942451,9229,408156,1884902]⟩,⟨[_fqr278,_fqr29,_fqr269,_fqr23,_fqr31,_fqr279,_fqr0,_fqr280,_fqr45,_fqr40,_fqr56,_fqr36,_fqr87],[16,396384,1843471,16064608,5933060,3769804,6195916,3491360,2301372,15249936,12341152,147664,4602744]⟩,⟨[_fqr278,_fqr29,_fqr43,_fqr31,_fqr280,_fqr40,_fqr196,_fqr12,_fqr36,_fqr63,_fqr18,_fqr283,_fqr181],[1,24774,1004038,685781,218210,953121,942451,1161977,9229,771322,7644080,3057572,1884902]⟩,⟨[_fqr278,_fqr29,_fqr269,_fqr43,_fqr31,_fqr279,_fqr280,_fqr40,_fqr58,_fqr59,_fqr36,_fqr247,_fqr181],[20,495480,1940790,20080760,158324,5317629,4364200,19062420,7713220,2421496,184580,12342352,2870228]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr269,_fqr23,_fqr98,_fqr0,_fqr280,_fqr44,_fqr40,_fqr17,_fqr36,_fqr54],[10,247740,9424510,3436379,10040380,5146520,14159972,2182100,7713220,9531210,2301372,92290,15426440]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr31,_fqr10,_fqr0,_fqr280,_fqr89,_fqr44,_fqr40,_fqr36,_fqr54],[1,24774,942451,1004038,7387410,11226550,5539652,218210,6872758,771322,953121,9229,15288160]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr31,_fqr279,_fqr292,_fqr35,_fqr193,_fqr40,_fqr36,_fqr181],[20,495480,4602744,2160503,20080760,10293040,4712255,4364200,9470924,15426440,9591496,184580,9205488]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr31,_fqr279,_fqr1,_fqr292,_fqr195,_fqr40,_fqr36,_fqr181],[20,495480,4602744,2160503,20080760,10293040,4712255,2098906,4364200,3856610,19062420,184580,9205488]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr15,_fqr279,_fqr292,_fqr35,_fqr197,_fqr40,_fqr36,_fqr181],[4,99096,2154664,586365,4016152,255358,942451,872840,43012,771322,3769472,36916,4309328]⟩,⟨[_fqr278,_fqr29,_fqr23,_fqr43,_fqr15,_fqr279,_fqr1,_fqr292,_fqr58,_fqr40,_fqr59,_fqr36,_fqr296],[20,495480,12342352,7738408,7604836,7258419,15526320,4364200,7713220,19062420,10184656,184580,12656092]⟩,⟨[_fqr278,_fqr29,_fqr269,_fqr43,_fqr31,_fqr279,_fqr1,_fqr292,_fqr58,_fqr40,_fqr36,_fqr18,_fqr239],[4,99096,200674,4016152,515964,942451,1499872,872840,1542644,3812484,36916,6171176,1542644]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr15,_fqr285,_fqr10,_fqr292,_fqr33,_fqr40,_fqr196,_fqr36,_fqr181],[1,24774,749043,1004038,63262,382204,11226550,218210,771322,953121,193408,9229,386816]⟩,⟨[_fqr278,_fqr29,_fqr23,_fqr68,_fqr98,_fqr1,_fqr292,_fqr33,_fqr40,_fqr196,_fqr36,_fqr181,_fqr78],[1,24774,1004038,4061610,685781,1161977,218210,771322,953121,942451,9229,1884902,7644080]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr23,_fqr31,_fqr279,_fqr297,_fqr292,_fqr35,_fqr193,_fqr40,_fqr36,_fqr181],[20,495480,4602744,20080760,10293040,4712255,2160503,4364200,7310421,15426440,11751999,184580,9205488]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr23,_fqr31,_fqr279,_fqr297,_fqr1,_fqr292,_fqr195,_fqr40,_fqr36,_fqr181],[20,495480,4602744,20080760,10293040,4712255,2160503,4259409,4364200,3856610,19062420,184580,9205488]⟩]
private theorem _fqk12:FQ.allOk 12 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr278,_fqr29,_fqr291,_fqr23,_fqr15,_fqr279,_fqr297,_fqr1,_fqr292,_fqr197,_fqr40,_fqr36,_fqr181],[4,99096,2154664,4016152,255358,942451,586365,543353,872840,771322,3812484,36916,4309328]⟩,⟨[_fqr278,_fqr29,_fqr43,_fqr15,_fqr279,_fqr297,_fqr1,_fqr292,_fqr58,_fqr40,_fqr59,_fqr36,_fqr18],[8,198192,8032304,510716,2270563,15687,6100719,1745680,3085288,7624968,1542644,73832,12342352]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr8,_fqr23,_fqr15,_fqr284,_fqr292,_fqr33,_fqr35,_fqr40,_fqr36,_fqr181],[1,24774,5111286,2089063,1004038,256670,382204,218210,771322,571000,382121,9229,10222572]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr285,_fqr292,_fqr33,_fqr40,_fqr196,_fqr36,_fqr181],[1,24774,749043,1004038,11226550,63262,382204,218210,771322,953121,193408,9229,386816]⟩,⟨[_fqr278,_fqr29,_fqr23,_fqr43,_fqr15,_fqr279,_fqr297,_fqr292,_fqr308,_fqr33,_fqr176,_fqr36,_fqr181],[4,99096,240,4015912,1026680,942451,586365,872840,4355837,3085288,543353,36916,8711674]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr284,_fqr292,_fqr308,_fqr33,_fqr35,_fqr36,_fqr181],[1,24774,2089063,1004038,5111286,256670,382204,218210,382121,771322,571000,9229,764242]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr68,_fqr98,_fqr297,_fqr292,_fqr33,_fqr35,_fqr196,_fqr36,_fqr230],[1,24774,560330,1004038,1003978,125451,382204,218210,771322,953121,382121,9229,764242]⟩,⟨[_fqr278,_fqr29,_fqr23,_fqr43,_fqr15,_fqr279,_fqr297,_fqr292,_fqr308,_fqr33,_fqr176,_fqr36,_fqr239],[4,99096,240,4015912,1026680,942451,586365,872840,4355837,3085288,543353,36916,8711674]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr284,_fqr292,_fqr308,_fqr33,_fqr35,_fqr36,_fqr239],[1,24774,2089063,1004038,5111286,256670,382204,218210,382121,771322,571000,9229,764242]⟩,⟨[_fqr312,_fqr29,_fqr23,_fqr31,_fqr47,_fqr48,_fqr68,_fqr35,_fqr40,_fqr196,_fqr36,_fqr322,_fqr143],[1,24774,1004038,685781,771322,771322,7831414,722925,230196,942451,9229,1884902,5759178]⟩,⟨[_fqr340,_fqr29,_fqr23,_fqr98,_fqr135,_fqr89,_fqr35,_fqr56,_fqr36,_fqr334,_fqr90,_fqr94,_fqr116],[1,24774,1004038,7387410,4586531,6872758,5539652,771322,9229,11226550,13745516,942451,9173062]⟩,⟨[_fqr340,_fqr29,_fqr269,_fqr43,_fqr67,_fqr160,_fqr341,_fqr35,_fqr45,_fqr56,_fqr36,_fqr87,_fqr37],[8,198192,1172745,8032304,9593268,7539124,1884902,85844,6170876,6170576,73832,12341752,15078248]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr98,_fqr35,_fqr48,_fqr58,_fqr59,_fqr36,_fqr46,_fqr334,_fqr60],[1,24774,5528982,1004038,2800879,953121,1528982,9173062,4586531,9229,3057964,11226550,17574802]⟩,⟨[_fqr340,_fqr29,_fqr30,_fqr8,_fqr43,_fqr67,_fqr341,_fqr58,_fqr40,_fqr59,_fqr36,_fqr149,_fqr347],[3,74322,9209972,2270189,3012114,1327174,858806,5756120,2859363,2878060,27687,18419944,9198274]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr98,_fqr135,_fqr89,_fqr35,_fqr36,_fqr334,_fqr116,_fqr63,_fqr90],[1,24774,942451,1004038,7387410,4586531,7644080,5539652,9229,11226550,9173062,771322,15288160]⟩,⟨[_fqr340,_fqr29,_fqr269,_fqr23,_fqr43,_fqr67,_fqr160,_fqr341,_fqr176,_fqr58,_fqr59,_fqr36,_fqr37],[40,990960,3164023,24684704,15476816,47964840,43865296,11352815,5740456,15426440,7713220,369160,87730592]⟩,⟨[_fqr340,_fqr29,_fqr55,_fqr8,_fqr23,_fqr98,_fqr354,_fqr89,_fqr44,_fqr40,_fqr36,_fqr54,_fqr57],[1,24774,5220619,942451,1004038,1749594,24541,1161319,771322,953121,9229,3865282,10441238]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr67,_fqr68,_fqr160,_fqr33,_fqr59,_fqr36,_fqr37,_fqr359,_fqr296],[1,24774,6482103,1004038,5796322,19349770,953121,771322,5539652,9229,1906242,7644080,18723384]⟩,⟨[_fqr340,_fqr29,_fqr23,_fqr67,_fqr68,_fqr354,_fqr160,_fqr341,_fqr33,_fqr196,_fqr36,_fqr37,_fqr239],[7,173418,7028266,3821210,7027846,1161977,6671847,1513451,5399254,543353,64603,13343694,1086706]⟩,⟨[_fqr340,_fqr29,_fqr23,_fqr160,_fqr348,_fqr33,_fqr35,_fqr196,_fqr17,_fqr36,_fqr205,_fqr37,_fqr239],[14,346836,14056532,5892862,8329861,10798508,7450832,38183897,23893924,129206,59580100,11785724,76367794]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr31,_fqr160,_fqr361,_fqr33,_fqr196,_fqr17,_fqr36,_fqr37,_fqr239],[1,24774,749043,1004038,1847758,953121,382204,771322,193408,11226550,9229,1906242,386816]⟩,⟨[_fqr340,_fqr29,_fqr23,_fqr67,_fqr354,_fqr160,_fqr341,_fqr44,_fqr33,_fqr35,_fqr36,_fqr54,_fqr37],[16,396384,16064608,3615743,1843471,10897491,3769804,10039780,2301372,4352445,147664,20079560,21794982]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr98,_fqr160,_fqr348,_fqr33,_fqr196,_fqr36,_fqr37,_fqr359,_fqr364],[32,792768,33626657,32129216,46367645,30499872,9674885,24682304,25556430,295328,60999744,51112860,77051789]⟩,⟨[_fqr340,_fqr29,_fqr8,_fqr23,_fqr98,_fqr160,_fqr361,_fqr33,_fqr196,_fqr17,_fqr36,_fqr37,_fqr359],[25,619350,21627195,25100950,42325790,23828025,9361692,19283050,1934080,265191110,230725,47656050,3868160]⟩,⟨[_fqr340,_fqr29,_fqr42,_fqr269,_fqr23,_fqr67,_fqr366,_fqr44,_fqr33,_fqr35,_fqr36,_fqr54,_fqr46],[4,99096,9054020,1026744,4016152,780240,942451,246440,2838848,3812484,36916,492880,18108040]⟩,⟨[_fqr340,_fqr29,_fqr55,_fqr23,_fqr98,_fqr366,_fqr89,_fqr44,_fqr40,_fqr36,_fqr54,_fqr57,_fqr368],[4,99096,7079392,4016152,3547605,942451,1268128,3085288,3812484,36916,8706832,14158784,73623]⟩]
private theorem _fqk13:FQ.allOk 12 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr28,_fqr29,_fqr30,_fqr50,_fqr23,_fqr31,_fqr51,_fqr52,_fqr53,_fqr35,_fqr34,_fqr36,_fqr37,_fqr54],[4,99096,8213952,3266908,4016152,7433712,942451,3085288,3085288,3812484,8460392,36916,16427904,6533816]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr50,_fqr23,_fqr31,_fqr51,_fqr62,_fqr40,_fqr36,_fqr37,_fqr54,_fqr63,_fqr64],[4,99096,588984,7079392,4016152,3621228,942451,4647908,3812484,36916,1177968,14158784,3085288,9295816]⟩,⟨[_fqr28,_fqr29,_fqr30,_fqr38,_fqr23,_fqr31,_fqr45,_fqr85,_fqr40,_fqr86,_fqr36,_fqr87,_fqr37,_fqr60],[1,24774,11226550,6482103,1004038,1847758,3435224,11079304,953121,5539652,9229,6870448,22453100,21387286]⟩,⟨[_fqr107,_fqr29,_fqr30,_fqr38,_fqr43,_fqr15,_fqr146,_fqr35,_fqr85,_fqr86,_fqr36,_fqr147,_fqr137,_fqr97],[10,247740,6171176,11352815,10040380,638395,386491,9917701,3856610,1928305,92290,12342352,14516838,772982]⟩,⟨[_fqr107,_fqr29,_fqr30,_fqr38,_fqr148,_fqr15,_fqr146,_fqr35,_fqr85,_fqr86,_fqr36,_fqr149,_fqr137,_fqr97],[10,247740,6171176,11352815,10040380,638395,386491,9917701,3856610,1928305,92290,12342352,14516838,772982]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr67,_fqr68,_fqr160,_fqr161,_fqr33,_fqr162,_fqr36,_fqr137,_fqr37,_fqr163,_fqr97],[1,24774,1004038,2473644,6059058,953121,3159425,771322,942451,9229,2160701,1906242,1884902,6318850]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr43,_fqr15,_fqr49,_fqr160,_fqr164,_fqr33,_fqr59,_fqr36,_fqr37,_fqr165],[1,24774,1513451,60,1003978,827670,382204,953121,1142000,771322,571000,9229,1906242,2284000]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr15,_fqr175,_fqr160,_fqr164,_fqr33,_fqr176,_fqr34,_fqr59,_fqr36,_fqr37,_fqr165],[16,396384,16064608,1440824,5613275,23801788,14747768,12341152,8551852,10039780,7373884,147664,47603576,29495536]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr194,_fqr195,_fqr196,_fqr36,_fqr137,_fqr37,_fqr163],[80,1981920,80323040,45369972,18410976,17799567,76249680,8395624,15426440,4197812,738320,38765860,152499360,16791248]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr194,_fqr199,_fqr59,_fqr36,_fqr137,_fqr37,_fqr163],[20,495480,20080760,7871544,23114472,5317629,19062420,2870228,7713220,2421496,184580,7763160,38124840,5740456]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr43,_fqr31,_fqr175,_fqr160,_fqr194,_fqr58,_fqr59,_fqr36,_fqr137,_fqr37,_fqr163],[20,495480,12342352,7738408,158324,5317629,19062420,2870228,7713220,2421496,184580,7763160,38124840,5740456]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr43,_fqr31,_fqr49,_fqr33,_fqr208,_fqr209,_fqr35,_fqr99,_fqr36,_fqr210],[43,1065282,29061763,12230452,30943182,8069240,16052651,33166846,7642420,15284840,40984203,11463630,396847,30569680]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr67,_fqr227,_fqr160,_fqr33,_fqr191,_fqr176,_fqr59,_fqr36,_fqr228,_fqr147],[8,198192,49935863,8032304,78722650,5613275,61836757,6170576,51112860,54211789,25556430,73832,102225720,123673514]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr43,_fqr67,_fqr175,_fqr249,_fqr160,_fqr33,_fqr211,_fqr196,_fqr36,_fqr255,_fqr254],[122,3022428,17394616,105098020,15013150,27386373,18699162,116280762,94101284,10867060,5433530,1125938,21734120,232561524]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr31,_fqr279,_fqr292,_fqr35,_fqr293,_fqr40,_fqr86,_fqr36,_fqr181],[40,990960,70911248,2392701,40161520,28299300,11352815,8728400,3515408,15426440,34609432,7713220,369160,141822496]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr31,_fqr279,_fqr1,_fqr292,_fqr294,_fqr40,_fqr86,_fqr36,_fqr181],[40,990960,46228944,3164023,40161520,12872860,11352815,5740456,8728400,15426440,38124840,7713220,369160,92457888]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr31,_fqr279,_fqr292,_fqr35,_fqr295,_fqr40,_fqr86,_fqr36,_fqr181],[40,990960,9205488,2392701,40161520,12872860,11352815,8728400,3515408,15426440,34609432,7713220,369160,18410976]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr269,_fqr23,_fqr15,_fqr279,_fqr292,_fqr35,_fqr85,_fqr86,_fqr36,_fqr3,_fqr181],[8,198192,5677696,1729437,8032304,510716,2270563,1745680,7624968,3085288,1542644,73832,21932648,11355392]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr23,_fqr31,_fqr279,_fqr297,_fqr292,_fqr35,_fqr293,_fqr40,_fqr86,_fqr36,_fqr181],[40,990960,70911248,40161520,28299300,11352815,2392701,8728400,1122707,15426440,37002133,7713220,369160,141822496]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr23,_fqr31,_fqr279,_fqr297,_fqr1,_fqr292,_fqr294,_fqr40,_fqr86,_fqr36,_fqr181],[40,990960,46228944,40161520,12872860,11352815,3164023,8904479,8728400,15426440,38124840,7713220,369160,92457888]⟩,⟨[_fqr278,_fqr29,_fqr291,_fqr23,_fqr31,_fqr279,_fqr297,_fqr292,_fqr35,_fqr295,_fqr40,_fqr86,_fqr36,_fqr181],[40,990960,9205488,40161520,12872860,11352815,2392701,8728400,1122707,15426440,37002133,7713220,369160,18410976]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr67,_fqr68,_fqr292,_fqr308,_fqr33,_fqr86,_fqr36,_fqr181,_fqr309,_fqr310],[1,24774,1895655,1004038,1209874,1003978,218210,953121,771322,953204,9229,1906242,1906408,1528816]⟩,⟨[_fqr278,_fqr29,_fqr23,_fqr68,_fqr98,_fqr297,_fqr292,_fqr146,_fqr33,_fqr35,_fqr162,_fqr36,_fqr210,_fqr296],[1,24774,1004038,1003978,685781,382204,218210,560330,771322,1513451,942451,9229,1884902,1120660]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr285,_fqr292,_fqr308,_fqr33,_fqr162,_fqr36,_fqr181,_fqr210],[1,24774,749043,1004038,11226550,63262,382204,218210,953121,771322,193408,9229,1906242,386816]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr67,_fqr68,_fqr297,_fqr292,_fqr308,_fqr33,_fqr86,_fqr36,_fqr228,_fqr239],[1,24774,1513451,1004038,827670,1003978,382204,218210,953121,771322,571000,9229,1142000,1906242]⟩,⟨[_fqr278,_fqr29,_fqr8,_fqr23,_fqr10,_fqr15,_fqr285,_fqr292,_fqr308,_fqr33,_fqr162,_fqr36,_fqr210,_fqr239],[1,24774,749043,1004038,11226550,63262,382204,218210,953121,771322,193408,9229,386816,1906242]⟩,⟨[_fqr312,_fqr29,_fqr313,_fqr23,_fqr43,_fqr31,_fqr314,_fqr182,_fqr52,_fqr53,_fqr35,_fqr99,_fqr36,_fqr181],[1,24774,382204,60,1003978,685781,942534,1884902,771322,771322,953121,942451,9229,3769804]⟩,⟨[_fqr340,_fqr29,_fqr55,_fqr8,_fqr269,_fqr23,_fqr68,_fqr44,_fqr40,_fqr162,_fqr36,_fqr54,_fqr57,_fqr353],[4,99096,19306492,1711196,409227,4016152,23270912,3085288,3812484,2058608,36916,6170576,38612984,4117216]⟩,⟨[_fqr340,_fqr29,_fqr55,_fqr8,_fqr23,_fqr68,_fqr44,_fqr40,_fqr162,_fqr36,_fqr54,_fqr57,_fqr368,_fqr353],[1,24774,6405070,77033,1004038,9442310,771322,953121,865418,9229,1542644,12810140,116922,1730836]⟩]
private theorem _fqk14:FQ.allOk 13 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr107,_fqr29,_fqr30,_fqr38,_fqr23,_fqr31,_fqr89,_fqr44,_fqr150,_fqr40,_fqr151,_fqr36,_fqr90,_fqr37,_fqr152],[1,24774,11226550,6482103,1004038,1847758,17952062,771322,11079304,953121,5539652,9229,37446768,22453100,22158608]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr43,_fqr15,_fqr175,_fqr160,_fqr164,_fqr177,_fqr176,_fqr178,_fqr59,_fqr36,_fqr37,_fqr165],[1,24774,60,1003978,843035,382204,2115098,1172730,771322,1161977,771322,586365,9229,4230196,2345460]⟩,⟨[_fqr107,_fqr29,_fqr38,_fqr23,_fqr160,_fqr89,_fqr179,_fqr44,_fqr86,_fqr17,_fqr36,_fqr137,_fqr37,_fqr180,_fqr181],[1,24774,3710466,1004038,953121,2253363,5536030,771322,2768015,3835518,9229,923879,1906242,11072060,6049370]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr67,_fqr68,_fqr182,_fqr33,_fqr183,_fqr184,_fqr35,_fqr99,_fqr36,_fqr137,_fqr181,_fqr185],[1,24774,1004038,885109,3517402,6597572,771322,1570890,3141780,953121,942451,9229,1842994,13195144,6283560]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr191,_fqr192,_fqr193,_fqr59,_fqr36,_fqr137,_fqr37,_fqr185],[144,3567456,144581472,26755268,2832800,41031429,137249424,18941848,37883696,111070368,28412772,1328976,37598084,274498848,75767392]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr191,_fqr192,_fqr200,_fqr59,_fqr36,_fqr137,_fqr37,_fqr185],[36,891864,36145368,9388444,6878776,10547103,34312356,878852,1757704,13883796,8260176,332244,7471216,68624712,3515408]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr10,_fqr15,_fqr160,_fqr33,_fqr211,_fqr212,_fqr213,_fqr196,_fqr36,_fqr137,_fqr37,_fqr214],[12,297288,12048456,18196720,18320551,11437452,9255864,7539608,15079216,11363177,11309412,110748,25928412,22874904,30158432]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr211,_fqr212,_fqr195,_fqr196,_fqr36,_fqr137,_fqr37,_fqr214],[288,7134912,289162944,169208836,79712512,64708113,274498848,8395624,16791248,55535184,12593436,2657952,135359284,548997696,33582496]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr10,_fqr175,_fqr160,_fqr211,_fqr212,_fqr199,_fqr59,_fqr36,_fqr137,_fqr37,_fqr214],[144,3567456,144581472,60693436,175608928,38717463,137249424,5740456,11480912,55535184,19156908,1328976,53024524,274498848,22961824]⟩,⟨[_fqr107,_fqr29,_fqr23,_fqr31,_fqr175,_fqr160,_fqr211,_fqr212,_fqr35,_fqr58,_fqr196,_fqr36,_fqr137,_fqr37,_fqr214],[32,792768,32129216,17303156,6180349,7233968,7738408,15476816,23265904,12341152,5437036,295328,20184804,14467936,30953632]⟩]
private theorem _fqk15:FQ.allOk 14 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr107,_fqr29,_fqr30,_fqr23,_fqr31,_fqr146,_fqr52,_fqr153,_fqr35,_fqr53,_fqr154,_fqr36,_fqr137,_fqr97,_fqr37,_fqr155],[5,123870,10059326,5020190,12853415,10367376,3856610,9424510,15132981,3856610,4712255,46145,5759178,20734752,20118652,18849020]⟩]
private theorem _fqk16:FQ.allOk 15 _fqc16=true:=by decide +kernel
end _FQCerts


set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowFirst68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))+6494277:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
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
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f25 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f27 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f40 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))+6494277) := by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f22 hh2
   ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f22 f37
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f37 f6.1 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f22 f37 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f11.1 f14 f20.2 f37 f7 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f11.1 f13 f19.2 f37 f6.1 f7 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f11.1 f13 f14 f20.2 f37 f6.1 f7 hh2
    ·rcases f21 with f21|f21|f21|f21
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f21 f22
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 0 bad f10 f11.1 f14 f15 f19.2 f21 f28 f37 f4.2 f9 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 1 bad f10 f11.1 f13 f15 f20.2 f21 f28 f4.2 f5 f9 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 bad f10 f13 f15 f20.2 f21 f22 f28 f5 f7 f9
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·rcases f21 with f21|f21|f21|f21
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f21 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 0 bad f10 f12.2 f14 f15 f16 f20.2 f21 f27 f37 f4.2 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 1 bad f10 f11.1 f13 f15 f20.2 f21 f27 f37 f4.2 f5 f9 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 2 bad f10 f13 f15 f20.2 f21 f22 f27 f37 f5 f7 f9
     ·rcases f23 with f23|f23|f23
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f23 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 3 bad f10 f13 f15 f16 f20.2 f23 f27 f37 f4.2 f5 f9
      ·rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f22 f40
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f40 f6.1 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f22 f40 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f11.1 f14 f20.2 f40 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f11.1 f13 f19.2 f40 f6.1 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f11.1 f13 f14 f20.2 f40 f6.1 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 0 bad f10 f11.1 f12.1 f15 f19.2 f23 f27 f37 f4.2 f40 f9 hh2 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 4 bad f10 f12.1 f14 f15 f16 f19.2 f23 f40 f5 f9 hh4
       ·rcases lt_or_ge φ (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 2 bad f10 f11.1 f13 f15 f19.2 f23 f4.2 f40 f6.1 f9 hh2 hh7
        ·rcases lt_or_ge (ρ) (1) with ht0|ht0
         ·rcases lt_or_ge ((a + y + ρ - 2*τ)/2) (-1) with ht1|ht1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 3 bad f10 f14 f16 f20.2 f23 f37 f4.2 f40 f6.1 f9 ht0 ht1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 1 bad f10 f11.1 f12.1 f15 f19.2 f23 f25.1 f5 f9 hh2 hh4 hh7 ht1
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 5 bad f10 f13 f14 f16 f20.2 f23 f40 f5 f6.1 f9 ht0
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh1|hh1
  ·rcases f20 with f20|f20
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 6 bad f10 f13 f14 f15 f19.1 f20.1 f25.2 f28 f5 f9 hh1
   ·rcases f23 with f23|f23|f23
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f23
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 1 bad f10 f13 f15 f16 f20.2 f23 f28 f4.2 f5 f9
    ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f37
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f37 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f20.1 f37 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 1 f14 f20.1 f20.2 f37 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f13 f19.2 f20.1 f37 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 f13 f14 f20.1 f20.2 f37 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f25.2 f37 hh1
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh5
      ·rcases f40 with f40|f40|f40|f40|f40|f40|f40|f40|f40
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f40
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f40 f6.1 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f20.1 f40 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f11.1 f14 f20.2 f40 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f11.1 f13 f19.2 f40 f6.1 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f11.1 f13 f14 f20.2 f40 f6.1 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f37 f40 hh1
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 7 bad f10 f11.1 f14 f15 f19.2 f23 f4.2 f40 f5 f9 hh5
       ·rcases lt_or_ge φ (1) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 2 bad f10 f11.1 f13 f15 f19.2 f37 f40 f5 f6.1 f9 hh1 hh5 hh8
        ·rcases lt_or_ge (ρ) (1) with ht0|ht0
         ·rcases lt_or_ge ((a + y + ρ - 2*τ)/2) (-1) with ht1|ht1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 4 bad f10 f16 f20.2 f22 f23 f37 f4.2 f40 f6.1 f9 ht0 ht1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 5 bad f10 f11.1 f15 f19.2 f22 f23 f25.1 f4.2 f9 hh5 hh8 ht1
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 8 bad f10 f14 f16 f20.2 f23 f40 f5 f6.1 f7 f9 ht0
  ·rcases lt_or_ge (a%2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 9 bad f10 f13 f15 f16 f19.2 f22 f27 f28 f9 hh1 hh2
   ·rcases lt_or_ge (t+4*τ-y) (0) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 f13 f19.2 f5 f6.1 f8 hh2 hh3
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 6 bad f10 f13 f14 f15 f22 f27 f4.2 f6.1 f9 hh1 hh3 hh4
     ·rcases f20 with f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 10 bad f10 f13 f15 f20.1 f20.2 f22 f28 f4.2 f6.2 f9 hh4
      ·rcases f21 with f21|f21|f21|f21
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 11 bad f10 f14 f15 f19.2 f20.1 f21 f27 f4.2 f5 f9 hh1
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 12 bad f10 f13 f15 f20.1 f21 f28 f4.2 f5 f6.2 f9 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 13 bad f10 f13 f15 f20.1 f21 f28 f4.2 f5 f6.2 f9 hh4

private theorem rowFirst68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))+3136755:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f38 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f46 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))+3136755) := by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 f13 f19.1 f6.1 f7 hh0
 ·rcases f26 with f26|f26
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f26 hh2
   ·rcases lt_or_ge (a/2) (1) with hh3|hh3
    ·rcases lt_or_ge ρ (0) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 4 f3.1 f4.2 f8 hh2 hh3 hh4
     ·rcases f20 with f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 14 bad f10 f15 f20.1 f20.2 f34 f5 f6.2 f7 f9 hh0 hh4
      ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f43
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f43 hh0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f20.1 f43 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f20.1 f20.2 f43 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f19.2 f20.1 f43 hh0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 5 f20.1 f43 f7 hh0 hh2
       ·rcases lt_or_ge t (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 15 bad f10 f13 f15 f19.2 f20.1 f34 f43 f5 f6.1 f9 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 16 bad f10 f15 f19.2 f34 f4.2 f43 f5 f6.2 f9 hh4 hh7
       ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh9|hh9
         ·rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f44
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f44 hh0
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f20.1 f44 f7 hh2
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f20.1 f20.2 f44 f7 hh2
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 4 f11.1 f19.2 f44 hh0 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 f11.1 f44 f7 hh0 hh2 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 f35.2 f44 hh9
          ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (7) with hh12|hh12
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 6 f11.1 f20.2 f7 hh12 hh2 hh7
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh13|hh13
            ·rcases f46 with f46|f46|f46|f46|f46|f46|f46|f46|f46
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 7 f20.2 f43 f46 hh12 hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f46 hh0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 8 f43 f46 hh12 hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 f46 hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 f19.2 f43 f46 hh0 hh12 hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 f19.2 f43 f46 hh0 hh12 hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 9 f43 f46 hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 7 bad f10 f13 f16 f20.2 f3.1 f4.2 f43 f46 f9 hh13 hh2 hh3
             ·rcases lt_or_ge (τ/2) (2) with hh15|hh15
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 7 f11.2 f20.2 f43 hh12 hh13 hh15
              ·rcases f17 with f17|f17|f17
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f11.1 f17 hh15
               ·rcases lt_or_ge (τ/2) (3) with hh17|hh17
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh17
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 3 bad f10 f11.1 f13 f16 f20.2 f3.1 f4.2 f46 f6.1 f9 hh17 hh2 hh3
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 4 bad f10 f11.1 f13 f17 f20.2 f3.1 f4.2 f46 f6.1 f9 hh15 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 0 bad f10 f11.1 f13 f15 f19.2 f31.1 f33 f44 f5 f6.1 f9 hh13 hh7 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk16 0 bad f10 f11.1 f15 f19.2 f3.1 f33 f35.1 f4.2 f43 f6.2 f9 hh2 hh3 hh7 hh9
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·rcases lt_or_ge t (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 8 f13 f19.1 f3.2 f4.1 f6.1 hh3 hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh9|hh9
       ·rcases f20 with f20|f20
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 5 bad f10 f15 f19.1 f20.1 f3.2 f31.2 f34 f6.2 f9 hh2 hh3 hh5 hh9
        ·rcases f23 with f23|f23|f23
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f23
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 6 bad f10 f13 f15 f16 f20.2 f23 f3.2 f32.2 f34 f6.1 f9 hh3 hh4
         ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f43
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f43 hh5
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f20.1 f3.2 f4.1 f43 hh2 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 9 f20.1 f20.2 f3.2 f4.1 f43 hh2 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f19.2 f20.1 f43 hh5
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 f20.1 f3.2 f4.1 f43 hh2 hh3 hh5
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 7 bad f10 f15 f20.2 f23 f3.2 f32.2 f34 f4.1 f43 f6.1 f9 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 1 bad f10 f15 f16 f20.2 f23 f3.2 f32.2 f33 f4.1 f43 f6.1 f9 hh3 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 2 bad f10 f13 f15 f3.2 f31.1 f32.2 f33 f6.1 f8 f9 hh2 hh3 hh4 hh9
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (3) with hh5|hh5
      ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (2) with hh6|hh6
       ·rcases f20 with f20|f20
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 3 bad f10 f15 f19.1 f20.1 f32.1 f34 f35.2 f38.2 f4.2 f6.2 f9 hh2 hh4 hh6
        ·rcases f23 with f23|f23|f23
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f23
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 8 bad f10 f13 f15 f16 f19.2 f23 f32.1 f34 f4.2 f6.2 f9 hh4
         ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f45
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 f32.1 f45 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f20.1 f3.2 f4.1 f45 hh2 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 9 f20.1 f20.2 f3.2 f4.1 f45 hh2 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f19.2 f20.1 f32.1 f45 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 f20.1 f3.2 f32.1 f4.1 f45 hh2 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 4 bad f10 f15 f19.2 f20.1 f23 f3.2 f35.2 f38.2 f45 f6.1 f9 hh2 hh3 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 8 bad f10 f15 f19.2 f20.1 f23 f3.2 f32.1 f45 f6.2 f9 hh2 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 17 bad f10 f15 f20.1 f20.2 f23 f3.2 f4.2 f45 f9 hh2 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 9 bad f10 f15 f19.2 f20.1 f23 f3.2 f4.2 f45 f6.1 f9 hh2 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 9 bad f10 f15 f19.2 f20.1 f23 f3.2 f32.1 f45 f6.1 f9 hh2 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 5 bad f10 f15 f19.2 f20.1 f23 f3.2 f35.2 f38.2 f45 f6.1 f9 hh2 hh3 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 10 bad f10 f15 f16 f19.2 f23 f3.2 f32.1 f45 f6.1 f9 hh2 hh3 hh4
       ·rcases lt_or_ge (a/2) (3) with hh7|hh7
        ·rcases lt_or_ge (ρ/2) (-1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 10 f12.2 f3.1 f4.2 f8 hh2 hh7 hh8
         ·rcases f20 with f20|f20
          ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 10 bad f10 f15 f19.1 f20.1 f32.1 f34 f4.2 f6.2 f9 hh10 hh2 hh4
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 18 bad f10 f12.1 f13 f15 f20.2 f34 f4.2 f8 f9 hh10 hh8
          ·rcases f23 with f23|f23|f23
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f23
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 11 bad f10 f13 f15 f16 f19.2 f23 f34 f35.1 f38.1 f4.2 f6.2 f9 hh6
           ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f45
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 f32.1 f45 hh4
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f20.1 f3.2 f4.1 f45 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 6 bad f10 f15 f20.1 f20.2 f3.2 f34 f35.1 f38.1 f45 f6.2 f9 hh2 hh3 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f19.2 f20.1 f32.1 f45 hh4
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 f19.2 f20.1 f3.2 f35.1 f38.1 f4.1 f45 hh2 hh3 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 19 bad f10 f15 f19.2 f23 f3.2 f34 f4.2 f45 f9 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 7 bad f10 f15 f19.2 f20.1 f23 f3.2 f35.1 f38.1 f45 f6.2 f9 hh2 hh3 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 17 bad f10 f15 f20.1 f20.2 f23 f3.2 f4.2 f45 f9 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 9 bad f10 f15 f19.2 f20.1 f23 f3.2 f4.2 f45 f6.1 f9 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 8 bad f10 f15 f19.2 f20.1 f23 f3.2 f35.1 f38.1 f45 f6.1 f9 hh2 hh3 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 11 bad f10 f15 f19.2 f20.1 f23 f3.2 f4.2 f45 f6.1 f9 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 9 bad f10 f15 f19.2 f23 f3.2 f35.1 f38.1 f4.2 f45 f6.2 f9 hh2 hh3 hh6
        ·rcases f21 with f21|f21|f21|f21
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 f13 f19.1 f21 f3.2 f35.2 f4.1 f6.1 hh2 hh5 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 20 bad f10 f15 f16 f19.1 f21 f3.2 f34 f4.2 f9 hh2 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 12 bad f10 f13 f15 f19.1 f21 f3.2 f34 f35.2 f4.1 f6.1 f9 hh5 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 21 bad f10 f13 f15 f19.1 f21 f3.2 f34 f4.1 f8 f9 hh7
      ·rcases lt_or_ge t (3) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 12 bad f10 f13 f15 f19.2 f34 f35.1 f4.2 f6.1 f8 f9 hh5 hh6
       ·rcases lt_or_ge (a/2) (4) with hh7|hh7
        ·rcases f20 with f20|f20
         ·rcases lt_or_ge (a%2) (1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 13 bad f10 f15 f20.1 f20.2 f3.1 f34 f6.2 f9 hh2 hh6 hh7 hh9
          ·rcases lt_or_ge (a/2) (3) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 14 bad f10 f15 f20.1 f20.2 f3.1 f34 f4.2 f6.2 f9 hh11 hh2 hh6
           ·rcases f27 with f27|f27|f27|f27|f27|f27|f27
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh13|hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 2 f19.1 f20.1 f27 f3.2 f31.2 hh11 hh13 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 15 bad f10 f13 f15 f20.2 f27 f3.1 f33 f4.2 f8 f9 hh13 hh7
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 f27 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f27
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f27 f8
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f27 f3.1 f4.2 hh7
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 f27 f3.2 hh11 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 22 bad f10 f15 f19.1 f20.1 f27 f3.1 f34 f4.2 f9 hh2 hh7
         ·rcases f21 with f21|f21|f21|f21
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 16 bad f10 f15 f16 f19.2 f21 f34 f35.1 f4.2 f6.2 f9 hh2 hh5
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 23 bad f10 f13 f15 f19.2 f20.1 f21 f34 f4.2 f6.2 f9 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 17 bad f10 f15 f19.2 f20.1 f21 f3.2 f34 f4.2 f6.2 f9 hh3 hh6
        ·rcases f24 with f24|f24
         ·rcases f23 with f23|f23|f23
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 11 f24 f3.2 f4.1 hh10 hh7
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 2 bad f10 f13 f15 f19.1 f23 f24 f34 f4.2 f9 hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 24 bad f10 f13 f15 f16 f19.1 f23 f3.2 f34 f4.2 f9 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 13 bad f10 f15 f16 f19.1 f23 f24 f3.2 f34 f35.1 f6.2 f9 hh5 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 25 bad f10 f15 f16 f19.1 f24 f26 f3.2 f34 f4.2 f9 hh7
  ·rcases f20 with f20|f20
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f26.2
   ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f26.2 f43
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 6 f20.2 f26.1 f43 f6.1 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 f14 f26.2 f43 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 7 f14 f20.2 f26.2 f43 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 12 f19.2 f26.1 f26.2 f43 f6.1 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 11 f14 f20.2 f26.1 f26.2 f43 f6.1 f7
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 3 bad f10 f14 f15 f19.2 f26.1 f26.2 f34 f4.2 f43 f9
    ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f26.2 f45
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 6 f20.2 f26.1 f45 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 f14 f26.2 f45 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 7 f14 f20.2 f26.2 f45 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 12 f19.2 f26.1 f26.2 f45 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 11 f14 f20.2 f26.1 f26.2 f45 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 4 bad f10 f14 f15 f19.2 f26.1 f26.2 f4.2 f45 f5 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 5 bad f10 f14 f15 f19.2 f26.1 f26.2 f45 f5 f7 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 6 bad f10 f14 f15 f20.1 f20.2 f26.1 f4.2 f45 f5 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 26 bad f10 f14 f15 f19.2 f26.1 f26.2 f4.2 f45 f5 f6.1 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 27 bad f10 f14 f15 f19.2 f26.1 f26.2 f45 f5 f6.1 f7 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 28 bad f10 f14 f15 f19.2 f26.1 f26.2 f4.2 f45 f5 f6.1 f9
     ·rcases lt_or_ge φ (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 29 bad f10 f14 f15 f19.2 f26.1 f45 f5 f6.1 f7 f9 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 7 bad f10 f14 f15 f16 f20.2 f26.1 f4.2 f5 f9 hh5

private theorem rowFirst68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f37 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f50 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh3|hh3
  ·rcases f20 with f20|f20
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 13 f14 f19.1 f20.1 f35.2 f7 hh3
   ·rcases f21 with f21|f21|f21|f21
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
    ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f47
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 8 f13 f20.2 f47 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 f14 f20.1 f47 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 9 f14 f20.1 f20.2 f47 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 14 f13 f19.2 f20.1 f47 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 12 f13 f20.1 f20.2 f21 f47 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f35.2 f47 hh3
     ·rcases f50 with f50|f50|f50|f50|f50|f50|f50|f50|f50
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f50
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 8 f13 f20.2 f50 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 f14 f20.1 f50 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 9 f14 f20.1 f20.2 f50 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 3 f13 f20.1 f21 f47 f50 f6.1 f7 hh3
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 12 f13 f20.1 f20.2 f21 f50 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f47 f50 hh3
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 18 bad f10 f14 f15 f19.2 f21 f26.1 f26.2 f47 f5 f50 f9 hh3
      ·rcases lt_or_ge t (1) with hh9|hh9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 10 f13 f20.2 f6.1 f7 hh9
       ·rcases lt_or_ge φ (1) with hh10|hh10
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 4 f47 f50 hh10 hh3 hh9
        ·rcases lt_or_ge ρ (1) with hh11|hh11
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 15 f14 f20.2 f26.1 f47 hh11 hh3
         ·rcases lt_or_ge τ (3) with hh12|hh12
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 19 bad f10 f16 f19.2 f26.2 f5 f6.2 f7 f9 hh10 hh11 hh12 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 20 bad f10 f14 f16 f19.2 f21 f26.2 f5 f50 f6.1 f9 hh12 hh9
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 30 bad f10 f13 f15 f20.1 f20.2 f21 f26.1 f26.2 f38 f5 f9
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk10 31 bad f10 f13 f15 f20.1 f20.2 f21 f26.2 f38 f5 f7 f9
  ·rcases f20 with f20|f20
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 21 bad f10 f13 f14 f15 f20.2 f26.1 f26.2 f37 f5 f8 f9 hh3
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 22 bad f10 f13 f15 f19.2 f20.1 f26.1 f26.2 f35.1 f37 f5 f9 hh3
 ·rcases lt_or_ge t (1) with hh2|hh2
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 11 f13 f19.1 f26.1 f6.1 hh2
  ·rcases f22 with f22|f22
   ·rcases f20 with f20|f20
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
    ·rcases f21 with f21|f21|f21|f21
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f21 f22
     ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f22 hh6
      ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f49 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f49 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 f14 f22 f26.1 f49
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 12 f14 f20.2 f22 f26.1 f49
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f19.2 f22 f49 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 13 f20.2 f21 f22 f26.1 f49 f6.1 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 23 bad f10 f11.1 f14 f15 f19.2 f21 f27 f4.2 f49 f5 f9 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 24 bad f10 f11.1 f14 f15 f19.2 f21 f26.1 f26.2.2 f49 f5 f9 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 25 bad f10 f11.1 f14 f15 f20.2 f21 f27 f4.2 f49 f5 f9 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 14 bad f10 f11.1 f14 f15 f19.2 f21 f27 f4.2 f49 f5 f6.1 f9 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 15 bad f10 f11.1 f14 f15 f19.2 f21 f26.1 f26.2.2 f49 f5 f6.1 f9 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 16 bad f10 f11.1 f14 f15 f19.2 f21 f27 f4.2 f49 f5 f6.1 f9 hh6
       ·rcases lt_or_ge t (2) with hh9|hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 26 bad f10 f15 f16 f20.2 f21 f26.1 f26.2.2 f49 f5 f6.1 f9 hh9
        ·rcases lt_or_ge ρ (1) with hh10|hh10
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 17 bad f10 f11.1 f14 f15 f20.2 f21 f27 f4.2 f49 f6.1 f9 hh10 hh6
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 27 bad f10 f14 f16 f19.2 f21 f26.1 f26.2.2 f49 f5 f9 hh10 hh9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 0 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f4.2 f5 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 28 bad f10 f13 f15 f20.2 f21 f22 f27 f38 f5 f6.2 f9 hh2
   ·rcases lt_or_ge (a/2) (1) with hh4|hh4
    ·rcases lt_or_ge ρ (0) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 16 f22 f3.1 f4.2 f8 hh4 hh5
     ·rcases f20 with f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 29 bad f10 f15 f20.1 f20.2 f26.1 f26.2.2 f38 f5 f6.2 f9 hh2 hh5
      ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh7
       ·rcases f21 with f21|f21|f21|f21
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f21 hh7
        ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f49
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f49 hh2
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 f20.1 f22 f26.1 f49
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 13 f20.1 f20.2 f22 f26.1 f49
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f19.2 f20.1 f49 hh2
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 14 f20.1 f20.2 f21 f26.1 f49 f6.1 hh2
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 30 bad f10 f11.1 f15 f19.2 f21 f22 f27 f4.2 f49 f5 f9 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk12 31 bad f10 f11.1 f15 f19.2 f21 f22 f26.1 f26.2.2 f49 f5 f9 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 0 bad f10 f11.1 f15 f20.2 f21 f22 f26.1 f26.2.2 f49 f5 f9 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 18 bad f10 f11.1 f15 f19.2 f21 f22 f27 f4.2 f49 f5 f6.1 f9 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 19 bad f10 f11.1 f15 f19.2 f21 f22 f26.1 f26.2.2 f49 f5 f6.1 f9 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 20 bad f10 f11.1 f15 f19.2 f21 f22 f27 f4.2 f49 f5 f6.1 f9 hh7
         ·rcases lt_or_ge ρ (1) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 15 f11.1 f22 f3.1 f4.2 hh11 hh4 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 1 bad f10 f16 f20.2 f21 f22 f26.1 f26.2.2 f49 f5 f6.1 f9 hh11
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 2 bad f10 f11.1 f13 f15 f20.2 f21 f27 f38 f4.2 f5 f9 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 3 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f5 f6.2 f9 hh2
    ·rcases lt_or_ge t (2) with hh5|hh5
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 17 f22 f3.2 f4.1 hh4 hh6
      ·rcases f20 with f20|f20
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 21 bad f10 f13 f15 f19.1 f20.1 f27 f3.2 f38 f6.1 f9 hh4 hh5 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 16 f13 f20.2 f3.2 f4.1 f6.1 hh4 hh5
     ·rcases lt_or_ge (a/2) (2) with hh7|hh7
      ·rcases f20 with f20|f20
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 22 bad f10 f15 f20.1 f20.2 f22 f27 f3.1 f38 f4.2 f6.2 f9 hh5 hh7
       ·rcases f21 with f21|f21|f21|f21
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 4 bad f10 f15 f16 f20.2 f21 f22 f27 f3.2 f38 f4.1 f9 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 5 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f4.2 f9 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 23 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f6.2 f9 hh4 hh5
      ·rcases f20 with f20|f20
       ·rcases lt_or_ge t (3) with hh10|hh10
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 24 bad f10 f13 f15 f19.1 f20.1 f22 f27 f3.2 f38 f6.1 f9 hh10 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 6 bad f10 f13 f15 f20.1 f20.2 f22 f27 f38 f4.2 f6.2 f9 hh10
       ·rcases f21 with f21|f21|f21|f21
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 7 bad f10 f15 f16 f20.2 f21 f22 f27 f3.2 f38 f4.1 f9 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 8 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f4.2 f9 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 25 bad f10 f13 f15 f20.1 f20.2 f21 f27 f3.2 f38 f6.2 f9 hh5 hh7

private theorem rowFirst68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))-4145881:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 have f25 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f26 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ φ+(a+y+ρ-2*τ) ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(3*a+1)+1 ∨ 0 ≤ 4*φ+4*(a+y+ρ-2*τ)+4-(4*a+3*y+4*ρ+1)+1 ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2-t ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))-4145881) := by clear * - bad64;omega
 rcases f20 with f20|f20
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 8 bad f10 f13 f14 f15 f19.1 f20.1 f22.2 f27 f4.2 f9
 ·rcases lt_or_ge (τ/2) (1) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh1
  ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f36 hh1
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 14 f13 f20.2 f22.1 f36 f6.1
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 f14 f20.1 f22.1 f36
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 15 f14 f20.1 f20.2 f22.1 f36
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 18 f13 f19.2 f20.1 f22.1 f36 f6.1
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 17 f13 f14 f20.1 f20.2 f22.1 f36 f6.1
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 1 bad f10 f11.1 f13 f15 f19.2 f22.2 f27 f36 f4.2 f9 hh1
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (8) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 5 f11.1 f13 f14 f20.2 f22.1 f6.1 hh1 hh3
    ·rcases lt_or_ge (t/2) (1) with hh4|hh4
     ·rcases lt_or_ge ρ (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 18 f14 f22.2 f25.2 hh3 hh4 hh5
      ·rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 9 bad f10 f15 f19.2 f26 f36 f38 f4.2 f5 f6.2 f9 hh3 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 14 f13 f20.2 f22.1 f38 f6.1
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 2 bad f10 f14 f15 f19.2 f27 f38 f5 f6.2 f9 hh3 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 15 f14 f20.1 f20.2 f22.1 f38
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 3 bad f10 f13 f15 f19.2 f27 f38 f4.2 f6.2 f9 hh3 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 19 f38 hh3
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 9 bad f10 f13 f14 f16 f19.2 f38 f4.2 f5 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 10 bad f10 f13 f14 f16 f19.2 f22.1 f38 f5 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 11 bad f10 f13 f14 f16 f20.2 f22.1 f38 f5 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 4 bad f10 f13 f16 f19.2 f22.1 f38 f5 f6.1 f9 hh3 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 5 bad f10 f13 f14 f16 f19.2 f38 f5 f6.1 f9 hh3 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 6 bad f10 f13 f14 f16 f19.2 f22.1 f38 f5 f6.1 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 7 bad f10 f13 f14 f16 f20.2 f38 f4.2 f5 f6.1 f9 hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 26 bad f10 f14 f15 f16 f19.2 f22.2 f25.1 f26 f36 f4.2 f6.2 f9 hh4

private theorem rowFirst68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0) :
 0  ≤  382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.first lev
 unfold zz at floor0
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ))-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ))+2*((a+y+ρ-2*τ)/2) := by omega
 have f35 : 0 ≤ φ+(a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+1 ∨ 0 ≤ 2*φ+(a+y+ρ-2*τ)+2-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).first lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(382204*((8*a+20*ρ-8*τ))+942451*(H)-83*(a)+256670*(y)-1003978*(τ)+1004038*((excess65 2 τ))+771322*(φ)+9229*(i)+24774*(m)-953121*((a%2))+0) := by clear * - bad64;omega
 rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh0|hh0
 ·rcases f31 with f31|f31|f31
  ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 20 f14 f19.1 f33.2 f45 f7 hh0
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 16 f13 f19.1 f45 f6.1 f7
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 21 f14 f19.1 f33.2 f45 f7 hh0
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 22 f14 f19.1 f33.2 f45 f7 hh0
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 6 f13 f14 f19.1 f33.2 f45 f6.1 f7 hh0
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 7 f13 f14 f19.1 f33.2 f45 f6.1 f7 hh0
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f33.2 f45 hh0
   ·rcases lt_or_ge τ (2) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 23 f14 f19.1 f45 f7 hh0 hh3
    ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48|f48
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 5 f48 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 16 f13 f19.1 f48 f6.1 f7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 14 f14 f48 f7 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 17 f14 f19.1 f48 f7 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 24 f13 f19.2 f48 f6.1 f7 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 19 f13 f14 f19.1 f48 f6.1 f7 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f45 f48 hh0
     ·rcases lt_or_ge φ (3) with hh5|hh5
      ·rcases f20 with f20|f20
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 5 f20 hh3
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 20 f45 f48 hh5 hh7
        ·rcases lt_or_ge H (1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 8 bad f10 f15 f20 f31 f33.1 f4.2 f48 f9 hh3 hh7 hh8
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 10 bad f10 f15 f20 f3.1 f33.1 f4.2 f48 f9 hh3 hh7 hh8 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 11 bad f10 f14 f16 f19.1 f3.2 f31 f4.2 f45 f48 f9 hh0 hh9
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 12 bad f10 f14 f15 f16 f19.1 f31 f4.2 f5 f9 hh5
     ·rcases lt_or_ge (a/2) (1) with hh5|hh5
      ·rcases lt_or_ge φ (3) with hh6|hh6
       ·rcases f20 with f20|f20
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 5 f20 hh3
        ·rcases lt_or_ge φ (1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 12 bad f10 f13 f15 f20 f4.2 f45 f48 f6.1 f9 hh0 hh3 hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh9|hh9
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 21 f11.2 f14 f19.1 f45 f7 hh10 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 13 bad f10 f11.1 f13 f16 f19.1 f31 f48 f5 f6.1 f9 hh10 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 14 bad f10 f13 f15 f20 f3.1 f33.1 f4.2 f9 hh3 hh5 hh8 hh9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 12 bad f10 f14 f15 f16 f19.1 f31 f4.2 f5 f9 hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 15 bad f10 f14 f15 f16 f19.1 f3.2 f31 f4.1 f48 f6.1 f9 hh5
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 9 bad f10 f13 f15 f19.1 f31 f33.2 f36 f5 f7 f9 hh0
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 25 f19.1 f31 f33.2 f7 hh0
 ·rcases f22 with f22|f22
  ·rcases lt_or_ge (a/2) (1) with hh3|hh3
   ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 22 f12.2 f14 f3.1 f4.2 f8 hh3 hh4
    ·rcases lt_or_ge (t+4*τ-y) (0) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 26 f13 f19.2 f6.1 f7 f8 hh5
     ·rcases f20 with f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 27 bad f10 f12.1 f13 f14 f15 f20 f35 f5 f6.2 f9 hh0 hh4 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 16 bad f10 f12.1 f13 f15 f20 f22 f33.1 f35 f5 f9 hh0 hh4
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (3) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 f13 f19.1 f22 f3.2 f4.1 f6.1 f8 hh3 hh4
    ·rcases f20 with f20|f20
     ·rcases f30 with f30|f30|f30
      ·rcases lt_or_ge t (2) with hh7|hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 17 bad f10 f13 f15 f19.1 f20 f3.2 f36 f6.1 f9 hh3 hh4 hh7
       ·rcases lt_or_ge (a/2) (2) with hh8|hh8
        ·rcases f31 with f31|f31|f31
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 18 bad f10 f15 f19.1 f20 f22 f3.2 f31 f36 f6.2 f9 hh3 hh7
         ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 19 bad f10 f15 f3.2 f31 f36 f4.2 f6.2 f8 f9 hh10 hh3 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 10 bad f10 f13 f15 f19.2 f3.1 f36 f4.2 f8 f9 hh10 hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 20 bad f10 f13 f15 f19.2 f3.2 f31 f36 f6.2 f8 f9 hh3 hh7
        ·rcases lt_or_ge y (1) with hh10|hh10
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 11 bad f10 f13 f15 f20 f22 f3.2 f36 f4.2 f9 hh10 hh8
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 15 f30 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 13 bad f10 f13 f15 f20 f22 f36 f4.2 f9 hh10 hh11
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20 f30
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 16 f3.2 f30 f4.1 hh3
     ·rcases f31 with f31|f31|f31
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 21 bad f10 f15 f19.1 f22 f3.2 f31 f35 f36 f4.2 f9 hh0 hh3
      ·rcases lt_or_ge a (3) with hh8|hh8
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 22 bad f10 f13 f15 f20 f3.2 f31 f36 f6.2 f9 hh3 hh4 hh8
       ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh9|hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 12 bad f10 f13 f15 f19.1 f31 f33.2 f36 f4.2 f9 hh8 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 13 bad f10 f13 f15 f20 f22 f31 f35 f36 f4.2 f9 hh9
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 23 bad f10 f13 f15 f20 f3.2 f31 f36 f6.2 f8 f9 hh3 hh4
  ·rcases lt_or_ge (ρ/2) (0) with hh3|hh3
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 24 bad f10 f12.2 f14 f15 f19.1 f22 f35 f36 f4.2 f9 hh0 hh3
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk11 14 bad f10 f14 f15 f19.1 f22 f35 f5 f8 f9 hh0 hh4
    ·rcases lt_or_ge (t+4*τ-y) (0) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 26 f13 f19.2 f6.1 f7 f8 hh5
     ·rcases f20 with f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 28 bad f10 f12.1 f13 f15 f20 f35 f5 f6.2 f9 hh0 hh3 hh4 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 25 bad f10 f12.1 f15 f20 f22 f33.1 f35 f5 f9 hh0 hh3 hh4

theorem certFirst68 {j:ℕ} (lev:j=0) :
 CheckTape68 ⟨382204,942451,-83,256670,-1003978,1004038,771322⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowFirst68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 14 ζ v)
 ·have v:=rowFirst68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 15 ζ v)
 ·have v:=rowFirst68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowFirst68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 16 ζ v)
 ·have v:=rowFirst68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 17 ζ v)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
