import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.le (.k 0) (.neg (.v 0))
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 1))
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr6:FQ.R:=.lt (.v 1) (.k 1)
private noncomputable def _fqr7:FQ.R:=.lt (.sub (.add (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.v 0))) (.neg (.k 1))
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 6494277)))
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr10:FQ.R:=.le (.k 0) (.add (.v 3) (.k 1))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 2)) (.k 1))
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0))
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 8))
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr17:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 9)))
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 12))
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 16))
private noncomputable def _fqr20:FQ.R:=.lt (.v 9) (.k 0)
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 9)))
private noncomputable def _fqr22:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def _fqr23:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr24:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 9)))
private noncomputable def _fqr26:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 16))
private noncomputable def _fqr27:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr28:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def _fqr29:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 13))
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 20))
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 13))
private noncomputable def _fqr35:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def _fqr36:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def _fqr37:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 7))
private noncomputable def _fqr38:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.neg (.k 1))
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr40:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 0)))
private noncomputable def _fqr41:FQ.R:=.lt (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))) (.k 0)
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 3136755)))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 9)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr45:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def _fqr46:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 9)))
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr48:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 12))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 9))))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 11))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 15))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def _fqr56:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 3))
private noncomputable def _fqr58:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 3))
private noncomputable def _fqr59:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr60:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 12))
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 2))
private noncomputable def _fqr62:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.neg (.k 3)))
private noncomputable def _fqr63:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 0)
private noncomputable def _fqr64:FQ.R:=.lt (.v 9) (.k 4)
private noncomputable def _fqr65:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr66:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 9)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr69:FQ.R:=.le (.k 0) (.sub (.neg (.k 5)) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))))
private noncomputable def _fqr70:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def _fqr71:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def _fqr72:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr73:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 4)) (.mul 5 (.v 5))) (.mul 2 (.v 2)))
private noncomputable def _fqr74:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def _fqr75:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def _fqr76:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def _fqr77:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def _fqr78:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr79:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def _fqr80:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 8))
private noncomputable def _fqr81:FQ.R:=.le (.k 0) (.add (.sub (.v 1) (.v 0)) (.mul 2 (.v 2)))
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def _fqr83:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def _fqr84:FQ.R:=.le (.k 0) (.sub (.k 6) (.v 0))
private noncomputable def _fqr85:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 2))) (.mul 2 (.v 1)))
private noncomputable def _fqr86:FQ.R:=.lt (.v 2) (.neg (.k 2))
private noncomputable def _fqr87:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def _fqr88:FQ.R:=.lt (.v 1) (.k 5)
private noncomputable def _fqr89:FQ.R:=.lt (.v 2) (.neg (.k 1))
private noncomputable def _fqr90:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr91:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def _fqr92:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def _fqr93:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 5))) (.mul 2 (.v 4)))
private noncomputable def _fqr94:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.v 0)) (.v 2))
private noncomputable def _fqr95:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 4)) (.mul 5 (.v 5))) (.mul 2 (.v 1)))
private noncomputable def _fqr96:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def _fqr97:FQ.R:=.le (.neg (.k 1)) (.v 1)
private noncomputable def _fqr98:FQ.R:=.le (.neg (.k 2)) (.v 1)
private noncomputable def _fqr99:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def _fqr100:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 11))
private noncomputable def _fqr101:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 5))
private noncomputable def _fqr102:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 3) (.v 0)) (.mul 2 (.v 4))))
private noncomputable def _fqr103:FQ.R:=.le (.k 4) (.v 4)
private noncomputable def _fqr104:FQ.R:=.le (.k 4) (.v 9)
private noncomputable def _fqr105:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 8))
private noncomputable def _fqr106:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 0)) (.k 1))
private noncomputable def _fqr107:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.mul 218210 (.v 9))) (.k 0)))
private noncomputable def _fqr108:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr109:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def _fqr110:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.neg (.k 4)))
private noncomputable def _fqr111:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 3))
private noncomputable def _fqr112:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 5))
private noncomputable def _fqr113:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 0))
private noncomputable def _fqr114:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 1)
private noncomputable def _fqr115:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def _fqr116:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def _fqr117:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr118:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def _fqr119:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 10))))
private noncomputable def _fqr120:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr121:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.neg (.k 4)))
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 4145881)))
private noncomputable def _fqr123:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 16))
private noncomputable def _fqr124:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.k 1)))
private noncomputable def _fqr125:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def _fqr126:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr127:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.v 1)) (.mul 3 (.v 0)))
private noncomputable def _fqr128:FQ.R:=.lt (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.k 0)
private noncomputable def _fqr129:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def _fqr130:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def _fqr131:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 0)))
private noncomputable def _fqr132:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 0))) (.mul 8 (.v 3)))
private noncomputable def _fqr133:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 3))
private noncomputable def _fqr134:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 3 (.v 4)))
private noncomputable def _fqr135:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def _fqr136:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 1))
private noncomputable def _fqr137:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def _fqr138:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 4))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def _fqr139:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 5 (.v 4))) (.mul 3 (.v 0))) (.mul 32 (.v 2)))
private noncomputable def _fqr140:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.k 1)
private noncomputable def _fqr141:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr142:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3)))
private noncomputable def _fqr143:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))) (.k 0)
private noncomputable def _fqr144:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0)))
private noncomputable def _fqr145:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.k 1))
private noncomputable def _fqr146:FQ.R:=.le (.k 0) (.add (.sub (.v 4) (.v 1)) (.mul 2 (.v 5)))
private noncomputable def _fqr147:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def _fqr148:FQ.R:=.le (.k 0) (.sub (.neg (.v 1)) (.k 2))
private noncomputable def _fqr149:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 4)) (.mul 20 (.v 0))) (.mul 8 (.v 2))) (.mul 4 (.v 4))) (.mul 4 (.v 5)))
private noncomputable def _fqr150:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 4)) (.v 5)) (.v 3))
private noncomputable def _fqr151:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def _fqr152:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.neg (.mul 53911 (.v 0)))) (.mul 24192 (.v 4))) (.neg (.mul 1426135 (.v 2)))) (.mul 1961892 (.v 5))) (.k 6494277)) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr153:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 6494277))
private noncomputable def _fqr154:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.neg (.mul 53911 (.v 0)))) (.mul 24192 (.v 4))) (.neg (.mul 1426135 (.v 2)))) (.mul 1961892 (.v 5))) (.k 3136755)) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr155:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 3136755))
private noncomputable def _fqr156:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.neg (.mul 53911 (.v 0)))) (.mul 24192 (.v 4))) (.neg (.mul 1426135 (.v 2)))) (.mul 1961892 (.v 5))) (.neg (.k 4145881))) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr157:FQ.R:=.le (.k 4145881) (.sub (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8)))
private noncomputable def _fqr158:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.neg (.mul 53911 (.v 0)))) (.mul 24192 (.v 4))) (.neg (.mul 1426135 (.v 2)))) (.mul 1961892 (.v 5))) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr159:FQ.R:=.le (.mul 953121 (.v 8)) (.add (.add (.add (.sub (.add (.sub (.add (.mul 336405 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1362671 (.v 3))) (.mul 53911 (.v 0))) (.mul 24192 (.v 4))) (.mul 1426135 (.v 2))) (.mul 1961892 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr0,_fqr1],[1,1]⟩,⟨[_fqr1,_fqr0],[1,1]⟩,⟨[_fqr57,_fqr0],[1,1]⟩,⟨[_fqr79,_fqr27],[1,1]⟩,⟨[_fqr0,_fqr141],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr54,_fqr55,_fqr56],[1,1,2]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr37,_fqr38],[1,4]⟩,⟨[_fqr62,_fqr63],[1,4]⟩,⟨[_fqr69,_fqr59],[1,4]⟩,⟨[_fqr80,_fqr81,_fqr82,_fqr83],[1,1,1,2]⟩,⟨[_fqr84,_fqr68,_fqr85,_fqr86],[2,2,1,5]⟩,⟨[_fqr27,_fqr87,_fqr88,_fqr89],[2,1,2,5]⟩,⟨[_fqr108,_fqr31,_fqr0,_fqr6],[1,8,8,20]⟩,⟨[_fqr113,_fqr1,_fqr114],[1,1,4]⟩,⟨[_fqr123,_fqr31,_fqr124,_fqr6],[1,8,8,20]⟩,⟨[_fqr123,_fqr58,_fqr124,_fqr125],[1,8,8,20]⟩,⟨[_fqr108,_fqr129,_fqr130,_fqr6],[1,8,8,20]⟩,⟨[_fqr136,_fqr114],[1,4]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr27,_fqr127,_fqr68,_fqr128,_fqr74],[17,1,13,20,32]⟩,⟨[_fqr2,_fqr132,_fqr133,_fqr91,_fqr6],[20,1,8,8,40]⟩,⟨[_fqr27,_fqr68,_fqr90,_fqr135,_fqr91],[1,1,1,1,2]⟩,⟨[_fqr0,_fqr127,_fqr56,_fqr140],[3,1,1,4]⟩,⟨[_fqr108,_fqr39,_fqr27,_fqr143,_fqr91],[1,20,12,20,32]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7],[32,1,20,12,64,20]⟩,⟨[_fqr2,_fqr31,_fqr39,_fqr40,_fqr6,_fqr41],[8,5,3,1,16,5]⟩,⟨[_fqr100,_fqr102,_fqr39,_fqr103,_fqr63],[1,1,1,2,4]⟩,⟨[_fqr2,_fqr144,_fqr32,_fqr5,_fqr6,_fqr7],[32,1,20,12,64,20]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr70,_fqr71,_fqr31,_fqr72,_fqr73,_fqr74,_fqr75],[2,2,2,2,1,4,5]⟩,⟨[_fqr70,_fqr68,_fqr90,_fqr32,_fqr91,_fqr92,_fqr93],[2,2,2,2,4,5,1]⟩,⟨[_fqr70,_fqr71,_fqr31,_fqr94,_fqr74,_fqr75,_fqr95],[2,2,2,2,4,5,1]⟩,⟨[_fqr27,_fqr145,_fqr146,_fqr22,_fqr91,_fqr128,_fqr75],[4,1,4,4,16,4,8]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr58,_fqr39,_fqr149,_fqr150,_fqr6,_fqr151],[20,8,4,1,4,40,8]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr4,_fqr13,_fqr14,_fqr15,_fqr16],[1,24774,1362671,535757,1426135,24192,336405,670627,282494,9229]⟩,⟨[_fqr8,_fqr9,_fqr10,_fqr11,_fqr4,_fqr30,_fqr31,_fqr15,_fqr27,_fqr16],[1,24774,1362671,1961892,24192,336405,9338825,953121,2183,9229]⟩,⟨[_fqr8,_fqr9,_fqr10,_fqr11,_fqr32,_fqr33,_fqr34,_fqr14,_fqr15,_fqr16],[1,24774,1362671,1961892,24192,1426135,336405,670627,282494,9229]⟩,⟨[_fqr8,_fqr9,_fqr10,_fqr18,_fqr12,_fqr4,_fqr19,_fqr15,_fqr16,_fqr36],[1,24774,355639,84647,1961892,24192,251758,953121,9229,535757]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr31,_fqr4,_fqr52,_fqr14,_fqr15,_fqr16],[1,24774,2371886,1961892,3956345,24192,336405,670627,282494,9229]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr4,_fqr53,_fqr31,_fqr15,_fqr27,_fqr16],[1,24774,1362671,1961892,24192,336405,9338825,953121,2183,9229]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr58,_fqr4,_fqr13,_fqr14,_fqr15,_fqr16],[1,24774,1362671,1961892,535757,24192,336405,670627,282494,9229]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr61,_fqr4,_fqr53,_fqr31,_fqr15,_fqr27,_fqr16],[1,24774,1362671,1961892,24192,336405,11300717,953121,2183,9229]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr4,_fqr13,_fqr14,_fqr16,_fqr66],[7,173418,9538697,6010251,7722993,169344,2637329,6671847,64603,5649880]⟩,⟨[_fqr42,_fqr9,_fqr11,_fqr12,_fqr4,_fqr60,_fqr14,_fqr16,_fqr59,_fqr66],[4,99096,7378068,469500,96768,1362671,3812484,36916,2549316,13087600]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr32,_fqr33,_fqr15,_fqr27,_fqr16,_fqr68],[1,24774,1362671,1961892,24192,4117375,953121,1684208,9229,6728100]⟩,⟨[_fqr42,_fqr9,_fqr11,_fqr12,_fqr4,_fqr60,_fqr14,_fqr16,_fqr66,_fqr59],[4,99096,7378068,469500,96768,1362671,3812484,36916,13087600,2549316]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr58,_fqr4,_fqr60,_fqr14,_fqr16,_fqr78],[1,24774,17051,1961892,535757,24192,336405,953121,9229,1291709]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr32,_fqr33,_fqr14,_fqr16,_fqr98,_fqr99],[1,24774,1362671,1961892,24192,4117375,953121,9229,6728100,2637329]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr32,_fqr13,_fqr14,_fqr16,_fqr99],[1,24774,1362671,535757,1426135,24192,336405,953121,9229,282494]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr32,_fqr60,_fqr14,_fqr16,_fqr99],[1,24774,17051,535757,1426135,24192,336405,953121,9229,1291709]⟩,⟨[_fqr42,_fqr9,_fqr11,_fqr12,_fqr32,_fqr100,_fqr37,_fqr101,_fqr14,_fqr16],[1,24774,535757,1426135,24192,53911,282494,1362671,953121,9229]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr32,_fqr100,_fqr33,_fqr14,_fqr16,_fqr65],[1,24774,1362671,1961892,24192,53911,1426135,953121,9229,1129976]⟩,⟨[_fqr42,_fqr9,_fqr105,_fqr11,_fqr12,_fqr32,_fqr106,_fqr15,_fqr27,_fqr16],[1,24774,336405,535757,1426135,24192,1362671,953121,355639,9229]⟩,⟨[_fqr122,_fqr9,_fqr39,_fqr123,_fqr11,_fqr32,_fqr33,_fqr124,_fqr14,_fqr16],[1,24774,1362671,336405,1961892,24192,1426135,53911,953121,9229]⟩,⟨[_fqr122,_fqr9,_fqr39,_fqr12,_fqr76,_fqr4,_fqr1,_fqr15,_fqr16,_fqr56],[1,24774,1362671,1961892,2155483,24192,1684208,953121,9229,6728100]⟩,⟨[_fqr122,_fqr9,_fqr39,_fqr123,_fqr12,_fqr4,_fqr14,_fqr15,_fqr16,_fqr126],[8,198192,10901368,2155483,15695136,193536,3770200,3854768,73832,10715140]⟩,⟨[_fqr122,_fqr9,_fqr39,_fqr123,_fqr61,_fqr4,_fqr14,_fqr15,_fqr16,_fqr56],[8,198192,10901368,2155483,15695136,193536,3770200,3854768,73832,10715140]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr12,_fqr76,_fqr32,_fqr15,_fqr27,_fqr16,_fqr56],[1,24774,1362671,1961892,2155483,24192,953121,1684208,9229,6728100]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr108,_fqr61,_fqr134,_fqr15,_fqr16,_fqr129,_fqr56],[8,198192,10901368,2090971,15695136,64512,7624968,73832,3705688,10715140]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr108,_fqr11,_fqr33,_fqr134,_fqr15,_fqr16,_fqr129],[1,24774,1362671,328341,1961892,1426135,8064,953121,9229,998968]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr22,_fqr33,_fqr134,_fqr14,_fqr16,_fqr117],[1,24774,1362671,1961892,137541,1426135,53911,953121,9229,1129976]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr31,_fqr139,_fqr15,_fqr16,_fqr141],[1,24774,1362671,1961892,1657833,9338825,336405,953121,9229,2183]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr12,_fqr96,_fqr15,_fqr27,_fqr16,_fqr56,_fqr23],[2,49548,2725342,3923784,2107099,1906242,1212933,18458,11300717,2155483]⟩,⟨[_fqr131,_fqr9,_fqr108,_fqr11,_fqr12,_fqr32,_fqr142,_fqr148,_fqr14,_fqr16],[4,99096,637329,7378068,469500,96768,1362671,13087600,3812484,36916]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr108,_fqr11,_fqr33,_fqr142,_fqr15,_fqr16,_fqr44],[5,123870,1705619,399043,9809460,6937139,1276934,4765605,46145,120960]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr31,_fqr142,_fqr14,_fqr16,_fqr44],[16,396384,5439652,31390272,25447108,18516528,4090771,15249936,147664,25834180]⟩]
private theorem _fqk7:FQ.allOk 9 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr152,_fqr153],[1,1]⟩,⟨[_fqr154,_fqr155],[1,1]⟩,⟨[_fqr156,_fqr157],[1,1]⟩,⟨[_fqr158,_fqr159],[1,1]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr131,_fqr9,_fqr39,_fqr108,_fqr11,_fqr96,_fqr15,_fqr16,_fqr129,_fqr44],[32,792768,43605472,9338825,62780544,27748556,30499872,295328,49338644,28522700]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr147,_fqr142,_fqr15,_fqr16,_fqr44],[32,792768,6250172,62780544,27748556,11983344,9338825,18516528,295328,28522700]⟩]
private theorem _fqk9:FQ.allOkB 4294967296 9 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr8,_fqr9,_fqr17,_fqr18,_fqr11,_fqr12,_fqr4,_fqr19,_fqr14,_fqr16,_fqr20],[4,99096,13087600,637329,7378068,469500,96768,1362671,3812484,36916,26175200]⟩,⟨[_fqr8,_fqr9,_fqr21,_fqr10,_fqr11,_fqr12,_fqr22,_fqr15,_fqr16,_fqr23,_fqr24],[1,24774,5043892,1362671,1212933,748959,1660016,953121,9229,1684208,10087784]⟩,⟨[_fqr8,_fqr9,_fqr25,_fqr10,_fqr12,_fqr4,_fqr26,_fqr15,_fqr27,_fqr16,_fqr28],[1,24774,535757,17051,1961892,24192,336405,953121,338588,9229,1071514]⟩,⟨[_fqr8,_fqr9,_fqr25,_fqr10,_fqr11,_fqr4,_fqr29,_fqr14,_fqr15,_fqr16,_fqr28],[1,24774,3956345,2371886,1961892,24192,336405,670627,282494,9229,7912690]⟩,⟨[_fqr8,_fqr9,_fqr17,_fqr11,_fqr31,_fqr4,_fqr34,_fqr19,_fqr14,_fqr16,_fqr20],[4,99096,14908540,7847568,258876,96768,728376,1362671,3812484,36916,29817080]⟩,⟨[_fqr8,_fqr9,_fqr21,_fqr10,_fqr12,_fqr4,_fqr15,_fqr27,_fqr16,_fqr24,_fqr35],[1,24774,6728100,1362671,1961892,24192,953121,1684208,9229,13456200,2155483]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr22,_fqr31,_fqr15,_fqr43,_fqr16,_fqr44,_fqr45],[1,24774,6406563,1961892,1660016,9338825,953121,5043892,9229,6728100,10087784]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr4,_fqr49,_fqr50,_fqr51,_fqr16,_fqr28],[1,24774,17051,535757,1426135,24192,336405,1291709,338588,9229,2583418]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr58,_fqr4,_fqr15,_fqr43,_fqr16,_fqr59,_fqr45],[1,24774,2369703,1961892,535757,1031224,953121,1007032,9229,1345620,2014064]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr58,_fqr4,_fqr60,_fqr50,_fqr51,_fqr16,_fqr28],[1,24774,17051,1961892,535757,24192,336405,1291709,338588,9229,2583418]⟩,⟨[_fqr42,_fqr9,_fqr25,_fqr10,_fqr61,_fqr4,_fqr49,_fqr15,_fqr16,_fqr59,_fqr28],[1,24774,535757,355639,1961892,24192,251758,953121,9229,338588,1071514]⟩,⟨[_fqr42,_fqr9,_fqr25,_fqr10,_fqr61,_fqr4,_fqr52,_fqr14,_fqr15,_fqr16,_fqr28],[1,24774,5918237,2371886,1961892,24192,336405,670627,282494,9229,11836474]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr32,_fqr33,_fqr46,_fqr14,_fqr16,_fqr64,_fqr65],[1,24774,1362671,1961892,24192,1426135,53911,1007032,9229,107822,1345620]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr4,_fqr15,_fqr43,_fqr16,_fqr65,_fqr45],[1,24774,2369703,535757,1426135,1031224,953121,1007032,9229,1345620,2014064]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr22,_fqr13,_fqr14,_fqr67,_fqr16,_fqr28,_fqr68],[8,198192,4891117,15695136,5816715,2155483,7624968,6010251,73832,12020502,10715140]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr4,_fqr15,_fqr43,_fqr16,_fqr59,_fqr45,_fqr56],[2,49548,3667892,3923784,990934,1906242,942550,18458,2155483,1885100,2678785]⟩,⟨[_fqr42,_fqr9,_fqr12,_fqr76,_fqr22,_fqr15,_fqr67,_fqr16,_fqr59,_fqr28,_fqr68],[2,49548,3923784,3667892,2676958,1906242,2725342,18458,321537,5450684,11848515]⟩,⟨[_fqr42,_fqr9,_fqr12,_fqr58,_fqr22,_fqr14,_fqr67,_fqr16,_fqr77,_fqr59,_fqr28],[1,24774,1961892,535757,1338479,953121,1362671,9229,1416582,1345620,2725342]⟩,⟨[_fqr42,_fqr9,_fqr12,_fqr58,_fqr4,_fqr60,_fqr14,_fqr67,_fqr16,_fqr78,_fqr28],[1,24774,1961892,535757,7141,336405,953121,17051,9229,1274658,34102]⟩,⟨[_fqr42,_fqr9,_fqr61,_fqr22,_fqr60,_fqr14,_fqr67,_fqr16,_fqr59,_fqr28,_fqr68],[8,198192,15695136,7184532,880825,7624968,7378068,73832,5098632,14756136,10715140]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr12,_fqr4,_fqr15,_fqr43,_fqr16,_fqr45,_fqr56,_fqr59],[2,49548,3667892,3923784,990934,1906242,942550,18458,1885100,2678785,2155483]⟩,⟨[_fqr42,_fqr9,_fqr11,_fqr33,_fqr96,_fqr14,_fqr67,_fqr16,_fqr28,_fqr59,_fqr97],[1,24774,1961892,2842717,1338479,953121,1362671,9229,2725342,637329,3541455]⟩,⟨[_fqr42,_fqr9,_fqr12,_fqr76,_fqr22,_fqr15,_fqr67,_fqr16,_fqr28,_fqr68,_fqr59],[2,49548,3923784,3667892,2676958,1906242,2725342,18458,5450684,11848515,321537]⟩,⟨[_fqr42,_fqr9,_fqr12,_fqr58,_fqr22,_fqr14,_fqr67,_fqr16,_fqr28,_fqr77,_fqr59],[1,24774,1961892,535757,1338479,953121,1362671,9229,2725342,1416582,1345620]⟩,⟨[_fqr42,_fqr9,_fqr61,_fqr22,_fqr60,_fqr14,_fqr67,_fqr16,_fqr28,_fqr68,_fqr59],[8,198192,15695136,7184532,880825,7624968,7378068,73832,14756136,10715140,5098632]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr32,_fqr13,_fqr50,_fqr14,_fqr16,_fqr104],[1,24774,1362671,535757,1426135,24192,336405,282494,670627,9229,564988]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr32,_fqr60,_fqr50,_fqr51,_fqr16,_fqr104],[1,24774,17051,535757,1426135,24192,336405,1291709,338588,9229,2583418]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr108,_fqr11,_fqr32,_fqr33,_fqr0,_fqr109,_fqr15,_fqr16],[1,24774,1362671,336405,1961892,24192,1426135,1007032,218210,953121,9229]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr12,_fqr4,_fqr110,_fqr109,_fqr15,_fqr27,_fqr16,_fqr56],[8,198192,2279436,15695136,193536,2155483,1745680,7624968,4851732,73832,10715140]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr31,_fqr4,_fqr111,_fqr0,_fqr109,_fqr15,_fqr16],[1,24774,2371886,1961892,3956345,24192,336405,670627,218210,953121,9229]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr31,_fqr4,_fqr112,_fqr109,_fqr15,_fqr27,_fqr16],[1,24774,1362671,1961892,9338825,24192,336405,218210,953121,2183,9229]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr12,_fqr4,_fqr110,_fqr1,_fqr115,_fqr15,_fqr16],[1,24774,17051,535757,1426135,24192,336405,338588,218210,953121,9229]⟩]
private theorem _fqk10:FQ.allOk 10 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr31,_fqr4,_fqr111,_fqr115,_fqr14,_fqr15,_fqr16],[1,24774,2371886,1961892,3956345,24192,336405,218210,670627,282494,9229]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr31,_fqr4,_fqr112,_fqr1,_fqr115,_fqr15,_fqr16],[1,24774,1362671,1961892,9338825,24192,336405,2183,218210,953121,9229]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr12,_fqr32,_fqr121,_fqr1,_fqr115,_fqr15,_fqr16],[1,24774,17051,535757,1426135,24192,336405,338588,218210,953121,9229]⟩,⟨[_fqr131,_fqr9,_fqr21,_fqr39,_fqr108,_fqr12,_fqr134,_fqr15,_fqr16,_fqr129,_fqr28],[8,198192,10715140,10901368,2090971,15695136,64512,7624968,73832,3705688,21430280]⟩,⟨[_fqr131,_fqr9,_fqr11,_fqr12,_fqr96,_fqr14,_fqr67,_fqr16,_fqr28,_fqr117,_fqr77],[1,24774,535757,1426135,1338479,953121,1362671,9229,2725342,1345620,1416582]⟩,⟨[_fqr131,_fqr9,_fqr11,_fqr12,_fqr32,_fqr137,_fqr14,_fqr67,_fqr16,_fqr28,_fqr78],[1,24774,535757,1426135,1352761,336405,953121,17051,9229,34102,1274658]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr138,_fqr14,_fqr67,_fqr16,_fqr28,_fqr117],[16,396384,25517582,31390272,4454892,1426135,15249936,563559,147664,1127118,15825380]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr31,_fqr138,_fqr14,_fqr67,_fqr16,_fqr28],[1,24774,2089392,1961892,1267517,3956345,336405,953121,282494,9229,564988]⟩,⟨[_fqr131,_fqr9,_fqr17,_fqr108,_fqr11,_fqr12,_fqr32,_fqr142,_fqr14,_fqr16,_fqr20],[4,99096,13087600,637329,7378068,469500,96768,1362671,3812484,36916,26175200]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr147,_fqr46,_fqr16,_fqr130,_fqr23,_fqr45],[1,24774,1362671,1961892,6703908,5043892,4090771,9229,9338825,6728100,8181542]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr12,_fqr32,_fqr142,_fqr50,_fqr51,_fqr16,_fqr28],[1,24774,17051,535757,1426135,24192,336405,1291709,338588,9229,2583418]⟩,⟨[_fqr131,_fqr9,_fqr108,_fqr12,_fqr58,_fqr96,_fqr142,_fqr15,_fqr67,_fqr16,_fqr28],[8,198192,321537,15695136,4286056,1229020,2369703,7624968,1422556,73832,2845112]⟩,⟨[_fqr131,_fqr9,_fqr25,_fqr39,_fqr108,_fqr61,_fqr32,_fqr142,_fqr15,_fqr16,_fqr28],[1,24774,535757,355639,84647,1961892,24192,251758,953121,9229,1071514]⟩,⟨[_fqr131,_fqr9,_fqr21,_fqr39,_fqr12,_fqr32,_fqr142,_fqr15,_fqr27,_fqr16,_fqr28],[8,198192,10715140,2279436,15695136,193536,2155483,7624968,4851732,73832,21430280]⟩]
private theorem _fqk11:FQ.allOk 10 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr96,_fqr139,_fqr14,_fqr67,_fqr16,_fqr28,_fqr117],[32,792768,41052219,62780544,8909784,1426135,30499872,2553253,295328,5106506,37355300]⟩,⟨[_fqr131,_fqr9,_fqr39,_fqr11,_fqr32,_fqr136,_fqr15,_fqr43,_fqr16,_fqr44,_fqr45],[32,792768,92944116,62780544,21590088,9338825,30499872,49338644,295328,28522700,98677288]⟩]
private theorem _fqk12:FQ.allOkB 4294967296 10 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr42,_fqr9,_fqr11,_fqr22,_fqr31,_fqr46,_fqr14,_fqr47,_fqr16,_fqr44,_fqr45,_fqr48],[1,24774,1961892,8066579,9338825,5453442,6406563,1362671,9229,6728100,10906884,2725342]⟩,⟨[_fqr42,_fqr9,_fqr12,_fqr58,_fqr22,_fqr46,_fqr14,_fqr47,_fqr16,_fqr59,_fqr45,_fqr48],[1,24774,1961892,535757,1338479,1416582,2369703,1362671,9229,1345620,2833164,2725342]⟩,⟨[_fqr42,_fqr9,_fqr11,_fqr12,_fqr22,_fqr46,_fqr14,_fqr47,_fqr16,_fqr45,_fqr65,_fqr48],[1,24774,535757,1426135,1338479,1416582,2369703,1362671,9229,2833164,1345620,2725342]⟩,⟨[_fqr42,_fqr9,_fqr10,_fqr11,_fqr12,_fqr60,_fqr50,_fqr47,_fqr16,_fqr28,_fqr65,_fqr48],[1,24774,307255,535757,1426135,257806,953121,24192,9229,1906242,314396,48384]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr32,_fqr33,_fqr115,_fqr116,_fqr14,_fqr16,_fqr117,_fqr118],[1,24774,1362671,1961892,24192,1426135,218210,53911,1007032,9229,1345620,107822]⟩,⟨[_fqr107,_fqr9,_fqr39,_fqr11,_fqr32,_fqr33,_fqr113,_fqr115,_fqr119,_fqr14,_fqr16,_fqr120],[1,24774,1362671,1961892,24192,1426135,336405,218210,282494,670627,9229,564988]⟩,⟨[_fqr131,_fqr9,_fqr21,_fqr11,_fqr96,_fqr142,_fqr14,_fqr47,_fqr16,_fqr24,_fqr44,_fqr48],[8,198192,12266356,15695136,14632860,1568059,7624968,4629132,73832,24532712,10197264,9258264]⟩]
private theorem _fqk13:FQ.allOk 11 _fqc13=true:=by decide +kernel
end _FQCerts


set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowOne68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))+6494277:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.polar63 (by decide) h
 norm_num [B6407NativePlace.betaWronskianConstant,B6407NativePlace.betaContactConstant] at hp
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))+6494277) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f21
  ·rcases lt_or_ge (τ/2) (1) with hh3|hh3
   ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f11.2 f14 f19.2 f7 hh3 hh4
    ·rcases f22 with f22|f22|f22
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f21 f22
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 0 bad f10 f13 f15 f16 f19.2 f22 f4.2 f5 f9
     ·rcases lt_or_ge (ρ/2) (0) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 0 bad f10 f12.2 f14 f15 f16 f19.2 f22 f4.2 f9 hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 1 bad f10 f12.1 f13 f15 f16 f18.2 f5 f9 hh4 hh6
   ·rcases f20 with f20|f20|f20|f20
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20 f21
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 2 bad f10 f11.1 f13 f16 f19.2 f20 f5 f7 f9 hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 3 bad f10 f11.1 f13 f15 f19.2 f20 f4.2 f5 f9 hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 1 bad f10 f13 f15 f19.2 f20 f21 f5 f7 f9
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 2 bad f10 f13 f15 f18.1 f19.1 f21 f4.2 f5 f9
  ·rcases f22 with f22|f22|f22
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f22
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 0 bad f10 f13 f15 f16 f19.2 f22 f4.2 f5 f9
   ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 4 bad f10 f12.2 f15 f19.1 f19.2 f21 f22 f4.2 f9 hh4
    ·rcases lt_or_ge (τ) (2) with ht0|ht0
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 5 bad f10 f12.1 f13 f16 f19.2 f5 f7 f9 hh4 ht0
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 3 bad f10 f13 f14 f16 f19.2 f22 f5 f9 ht0

private theorem rowOne68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))+3136755:=by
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
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (excess65 1 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f21 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f22 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f25 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))+3136755) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh2|hh2
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f25 hh2
  ·rcases f21 with f21|f21
   ·rcases f19 with f19|f19
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f21
    ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
     ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f11.2 f19.2 f7 hh2 hh5 hh6
      ·rcases f20 with f20|f20|f20|f20
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20 f21
       ·rcases lt_or_ge (a/2) (1) with hh8|hh8
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 6 bad f10 f13 f15 f18.2 f21 f5 f6.1 f9 hh6 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 0 bad f10 f15 f18.2 f21 f3.1 f4.2 f6.2 f9 hh6 hh8 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 7 bad f10 f13 f15 f16 f19.2 f20 f3.2 f4.1 f9 hh8
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 4 bad f10 f13 f15 f19.1 f19.2 f20 f4.2 f5 f9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 5 bad f10 f13 f15 f19.2 f20 f21 f5 f7 f9
     ·rcases f17 with f17|f17|f17
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.1 f17 hh5
      ·rcases f22 with f22|f22|f22
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f17 f22
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 6 bad f10 f13 f16 f17 f19.2 f22 f4.2 f5 f9
       ·rcases lt_or_ge (a/2) (1) with hh8|hh8
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 8 bad f10 f13 f16 f17 f19.2 f5 f6.1 f9 hh2 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 1 bad f10 f16 f17 f18.2 f3.1 f4.2 f6.2 f9 hh2 hh8 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 9 bad f10 f13 f16 f17 f19.2 f22 f3.2 f4.1 f9 hh8
      ·rcases f20 with f20|f20|f20|f20
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20 f21
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 10 bad f10 f11.1 f13 f17 f19.2 f20 f5 f9 hh2 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 11 bad f10 f11.1 f13 f17 f19.2 f20 f4.2 f5 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 7 bad f10 f13 f17 f19.2 f20 f21 f5 f7 f9
   ·rcases lt_or_ge (a/2) (4) with hh4|hh4
    ·rcases f26 with f26|f26|f26|f26|f26|f26|f26
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f26 hh6
      ·rcases f19 with f19|f19
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 12 bad f10 f13 f15 f18.1 f19.1 f3.1 f4.2 f9 hh4 hh6
       ·rcases lt_or_ge t (1) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 13 bad f10 f13 f15 f16 f19.2 f5 f6.1 f9 hh6 hh8
        ·rcases f22 with f22|f22|f22
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f22
         ·rcases lt_or_ge (ρ) (0) with ht0|ht0
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 8 bad f10 f13 f15 f16 f19.2 f22 f4.2 f9 ht0
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 14 bad f10 f13 f16 f18.2 f22 f4.2 f6.2 f9 hh8 ht0
         ·rcases lt_or_ge (a/2) (1) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 2 bad f10 f15 f16 f18.2 f3.1 f4.2 f6.2 f9 hh10 hh6 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 3 bad f10 f13 f15 f16 f22 f3.2 f6.2 f9 hh10 hh6 hh8
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f26 hh2
     ·rcases f19 with f19|f19
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19.1 f26
      ·rcases lt_or_ge t (1) with hh7|hh7
       ·rcases lt_or_ge ρ (1) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f13 f19.2 f26 f6.1 hh2 hh7 hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 15 bad f10 f13 f16 f19.2 f5 f6.1 f9 hh2 hh7 hh8
       ·rcases f22 with f22|f22|f22
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f22 f26
        ·rcases lt_or_ge (ρ) (0) with ht0|ht0
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 8 bad f10 f13 f15 f16 f19.2 f22 f4.2 f9 ht0
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 14 bad f10 f13 f16 f18.2 f22 f4.2 f6.2 f9 hh7 ht0
        ·rcases lt_or_ge ρ (0) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 9 bad f10 f15 f16 f19.2 f22 f4.2 f9 hh2 hh9
         ·rcases f17 with f17|f17|f17
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 16 bad f10 f16 f17 f18.2 f5 f6.2 f9 hh2 hh7 hh9
          ·rcases lt_or_ge a (2) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 17 bad f10 f16 f17 f18.2 f4.2 f6.2 f9 hh11 hh2 hh7
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 18 bad f10 f16 f17 f19.2 f22 f4.2 f6.2 f9 hh11 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 19 bad f10 f17 f18.2 f22 f4.2 f6.2 f9 hh2 hh7 hh9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f26 f8
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f26 f3.1 f4.2 hh4
     ·rcases lt_or_ge ρ (-2) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 f26 f8 hh2 hh6
      ·rcases lt_or_ge a (5) with hh8|hh8
       ·rcases lt_or_ge ρ (-1) with hh9|hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f8 hh2 hh8 hh9
        ·rcases lt_or_ge t (1) with hh10|hh10
         ·rcases lt_or_ge ρ (0) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 f13 f18.1 f6.1 f8 hh10 hh11 hh2
          ·rcases f19 with f19|f19
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 10 bad f10 f13 f15 f18.1 f19.1 f5 f7 f9 hh11
           ·rcases lt_or_ge ρ (1) with hh13|hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 f13 f19.1 f19.2 f6.1 hh10 hh13 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 20 bad f10 f13 f16 f19.2 f5 f6.1 f9 hh10 hh13 hh2
         ·rcases f19 with f19|f19
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 21 bad f10 f15 f19.1 f19.2 f4.2 f6.2 f9 hh10 hh2 hh9
          ·rcases f22 with f22|f22|f22
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f22
           ·rcases lt_or_ge (ρ) (0) with ht0|ht0
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 8 bad f10 f13 f15 f16 f19.2 f22 f4.2 f9 ht0
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 14 bad f10 f13 f16 f18.2 f22 f4.2 f6.2 f9 hh10 ht0
           ·rcases lt_or_ge ρ (0) with hh13|hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 11 bad f10 f15 f16 f19.2 f22 f4.2 f9 hh13 hh2
            ·rcases f17 with f17|f17|f17
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 22 bad f10 f16 f17 f18.2 f5 f6.2 f9 hh10 hh13 hh2
             ·rcases lt_or_ge a (2) with hh15|hh15
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 23 bad f10 f16 f17 f18.2 f4.2 f6.2 f9 hh10 hh15 hh2
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 12 bad f10 f13 f16 f17 f19.2 f22 f4.2 f9 hh15
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 24 bad f10 f17 f18.2 f22 f4.2 f6.2 f9 hh10 hh13 hh2
       ·rcases f22 with f22|f22|f22
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 13 bad f10 f13 f15 f18.1 f22 f4.2 f9 hh6 hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 14 bad f10 f13 f15 f16 f18.1 f22 f4.2 f9 hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 15 bad f10 f13 f15 f16 f18.1 f22 f4.2 f9 hh8
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 16 bad f10 f15 f16 f18.1 f21 f25 f26 f4.2 f9
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f21 f3.2 f4.1 hh4 hh5
     ·rcases f22 with f22|f22|f22
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 17 bad f10 f13 f15 f18.1 f21 f22 f4.2 f9 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 25 bad f10 f13 f15 f16 f18.1 f22 f3.2 f4.2 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 26 bad f10 f13 f15 f16 f18.1 f22 f3.2 f4.1 f9 hh4
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 18 bad f10 f14 f15 f16 f18.1 f25.1 f5 f7 f9

private theorem rowOne68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f23 : 0 ≤ (8*a+20*ρ-8*τ)-a+0 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(-4) := by clear * - pol;omega
 have f25 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f26 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 by_contra! bad64
 have bad : 0 ≤ -1-(336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f25 with f25|f25
 ·rcases f19 with f19|f19
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 27 bad f10 f13 f14 f15 f18.1 f19.1 f25.1 f25.2 f5 f9
  ·rcases f20 with f20|f20|f20|f20
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f20
   ·rcases lt_or_ge ρ (1) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 f14 f19.1 f25.1 hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 28 bad f10 f13 f16 f19.2 f20 f25.2 f5 f7 f9 hh4
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 29 bad f10 f13 f15 f19.1 f19.2 f20 f25.1 f25.2 f5 f9
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 30 bad f10 f13 f15 f19.1 f19.2 f20 f25.2 f5 f7 f9
 ·rcases f23 with f23|f23
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh3|hh3
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f23 f25.1 hh3
   ·rcases f19 with f19|f19
    ·rcases lt_or_ge (a/2) (2) with hh6|hh6
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 4 bad f10 f13 f15 f18.1 f19.1 f26 f3.1 f4.2 f9 hh3 hh6
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 5 bad f10 f13 f15 f18.1 f19.1 f23 f26 f3.2 f4.2 f9 hh6
    ·rcases f20 with f20|f20|f20|f20
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f19.1 f20
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 31 bad f10 f13 f15 f16 f19.2 f20 f25.1 f25.2.2 f5 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 0 bad f10 f13 f15 f19.1 f19.2 f20 f26 f4.2 f5 f9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 1 bad f10 f13 f15 f19.1 f19.2 f20 f25.1 f25.2.2 f5 f9
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 2 bad f10 f13 f15 f16 f18.1 f23 f25.1 f25.2.2 f5 f9

private theorem rowOne68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))-4145881:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)-16 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (excess65 1 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f19 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ a-1 ∧ 0 ≤ -(a-1) := by clear * - sim;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))-4145881) := by clear * - bad64;omega
 rcases f19 with f19|f19
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 19 bad f10 f13 f14 f15 f18.1 f19.1 f21.2 f4.2 f9
 ·rcases lt_or_ge ρ (1) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 f14 f19.1 f21.2 hh1
  ·rcases f17 with f17|f17|f17
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 20 bad f10 f13 f16 f17 f19.2 f21.1 f5 f9 hh1
   ·rcases lt_or_ge ρ (2) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 f14 f17 f21.2 hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 21 bad f10 f13 f14 f16 f19.2 f4.2 f5 f9 hh3
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 22 bad f10 f13 f14 f17 f19.2 f4.2 f5 f9 hh1

private theorem rowOne68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:True) :
 0  ≤  336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ (τ)-2*(τ/2) ∧ 0 ≤ 1-(τ)+2*(τ/2) := by omega
 have f12 : 0 ≤ (ρ)-2*(ρ/2) ∧ 0 ≤ 1-(ρ)+2*(ρ/2) := by omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 1 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 1 τ)-τ+1 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 1-τ ∨ 0 ≤ τ-3 ∨ 0 ≤ (excess65 1 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f19 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f20 : 0 ≤ τ-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 := by have hn70:=s.ht;clear * - do0 hn70;omega
 have f21 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f29 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(336405*((8*a+20*ρ-8*τ))+1362671*(H)-53911*(a)+24192*(y)-1426135*(τ)+1961892*((excess65 1 τ))+9229*(i)+24774*(m)-953121*((a%2))+0) := by clear * - bad64;omega
 rcases f21 with f21|f21
 ·rcases lt_or_ge a (1) with hh2|hh2
  ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh4|hh4
   ·rcases lt_or_ge τ (1) with hh5|hh5
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f18.1 f21 f7 hh4 hh5
    ·rcases lt_or_ge ρ (1) with hh6|hh6
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 f14 hh2 hh5 hh6
     ·rcases f17 with f17|f17|f17
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 23 bad f10 f13 f16 f17 f18.1 f5 f7 f9 hh6
      ·rcases lt_or_ge (ρ/2) (1) with hh9|hh9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 1 f12.2 f14 f17 hh2 hh9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 3 bad f10 f12.1 f13 f14 f16 f21 f5 f9 hh2 hh9
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 24 bad f10 f13 f14 f17 f21 f5 f9 hh2 hh6
   ·rcases f19 with f19|f19
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 25 bad f10 f13 f14 f15 f19 f21 f5 f9 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB9 _fqk9 0 bad f10 f13 f14 f15 f19 f5 f9 hh2 hh4
  ·rcases lt_or_ge t (1) with hh3|hh3
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 f13 f18.1 f6.1 hh2 hh3
   ·rcases f29 with f29|f29|f29
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh5|hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 f29 hh5
     ·rcases f19 with f19|f19
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 26 bad f10 f13 f15 f18.2 f19 f21 f4.2 f9 hh5
      ·rcases f30 with f30|f30|f30
       ·rcases lt_or_ge a (2) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 4 bad f10 f15 f16 f19 f4.2 f6.2 f9 hh3 hh5 hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 5 bad f10 f15 f16 f18.1 f30 f4.2 f6.2 f9 hh3 hh8
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 6 bad f10 f13 f15 f19 f30 f4.2 f6.2 f9 hh3 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk12 0 bad f10 f13 f15 f19 f30 f4.2 f6.2 f9 hh3 hh5
    ·rcases f19 with f19|f19
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f19 f29
     ·rcases f30 with f30|f30|f30
      ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f19 f21 hh2 hh7
       ·rcases lt_or_ge a (2) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 4 bad f10 f15 f16 f19 f4.2 f6.2 f9 hh3 hh7 hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 5 bad f10 f15 f16 f18.1 f30 f4.2 f6.2 f9 hh3 hh8
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 7 bad f10 f13 f15 f19 f29 f30 f4.2 f6.2 f9 hh3
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 27 bad f10 f13 f15 f19 f29 f30 f5 f9 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f29 hh2
 ·rcases lt_or_ge (ρ/2) (0) with hh2|hh2
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 8 bad f10 f12.2 f14 f15 f16 f18.1 f21 f4.2 f9 hh2
  ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh3|hh3
   ·rcases lt_or_ge τ (1) with hh4|hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 4 f14 f18.1 f7 hh3 hh4
    ·rcases lt_or_ge (ρ/2) (1) with hh5|hh5
     ·rcases f19 with f19|f19
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f19 hh4
      ·rcases lt_or_ge (τ/2) (1) with hh7|hh7
       ·rcases lt_or_ge (a+y+ρ-2*τ) (-1) with hh8|hh8
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f11.2 f14 f18.1 f7 hh7 hh8
        ·rcases lt_or_ge (a/2) (1) with hh9|hh9
         ·rcases f23 with f23|f23|f23|f23
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f23 hh4
          ·rcases lt_or_ge ρ (1) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 f18.1 f23 f3.1 f4.2 hh11 hh3 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 28 bad f10 f13 f16 f19 f5 f7 f9 hh11 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 9 bad f10 f13 f15 f19 f23 f3.1 f9 hh4 hh8 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 29 bad f10 f14 f15 f16 f18.1 f21 f23.1 f4.2 f9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 10 bad f10 f13 f15 f16 f18.1 f21 f3.2 f4.1 f9 hh9
       ·rcases f17 with f17|f17|f17
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.1 f17 hh7
        ·rcases lt_or_ge t (1) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f12.2 f17 f18.1 f21 f6.1 hh5 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 11 bad f10 f14 f16 f17 f19 f21 f5 f6.2 f9 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 12 bad f10 f11.1 f13 f14 f17 f18.1 f21 f5 f9 hh7
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk11 13 bad f10 f12.1 f13 f16 f18.1 f21 f5 f7 f9 hh5
   ·rcases f19 with f19|f19
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 30 bad f10 f13 f14 f15 f19 f21 f5 f9 hh3
    ·rcases f20 with f20|f20|f20
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk7 31 bad f10 f13 f15 f19 f20 f21 f4.2 f9 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB9 _fqk9 1 bad f10 f13 f15 f19 f20 f21 f5 f9 hh3
     ·rcases lt_or_ge t (1) with hh6|hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk12 1 bad f10 f13 f15 f18.1 f20 f5 f6.1 f9 hh3 hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 6 bad f10 f12.1 f15 f19 f21 f4.2 f6.2 f9 hh2 hh3 hh6

theorem certOne68 {j:ℕ} (lev:True) :
 CheckTape68 ⟨336405,1362671,-53911,24192,-1426135,1961892,0⟩ corrected65 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowOne68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 ζ v)
 ·have v:=rowOne68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 ζ v)
 ·have v:=rowOne68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowOne68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 ζ v)
 ·have v:=rowOne68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 3 ζ v)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
