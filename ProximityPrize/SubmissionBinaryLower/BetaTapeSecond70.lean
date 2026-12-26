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
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr9:FQ.R:=.lt (.v 3) (.k 0)
private noncomputable def _fqr10:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 6494277)))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.add (.v 3) (.k 1))
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 2)) (.k 2))
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0))
private noncomputable def _fqr17:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.add (.v 6) (.k 1))
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr22:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr23:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.k 1))
private noncomputable def _fqr24:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr26:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 12))
private noncomputable def _fqr27:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def _fqr28:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 0)) (.v 1)) (.mul 6 (.v 2)))
private noncomputable def _fqr29:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1))) (.k 1))
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr35:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def _fqr36:FQ.R:=.le (.k 0) (.add (.v 2) (.k 1))
private noncomputable def _fqr37:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def _fqr38:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 3))) (.k 1))
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 5)) (.v 2)) (.v 3))
private noncomputable def _fqr40:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr41:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 6) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 3)) (.v 2)) (.v 5))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 10)))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 16))
private noncomputable def _fqr46:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr47:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def _fqr48:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 11))) (.k 3)) (.add (.mul 3 (.v 0)) (.k 1)))
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 9))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 10))) (.k 3)) (.add (.mul 3 (.v 0)) (.k 1)))
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 11))) (.k 3)) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 11)) (.k 1)) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 11)) (.k 1)) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr58:FQ.R:=.lt (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.k 0)
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def _fqr60:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 13))
private noncomputable def _fqr62:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.neg (.k 2))
private noncomputable def _fqr63:FQ.R:=.le (.neg (.k 2)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr64:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2))) (.k 1))
private noncomputable def _fqr65:FQ.R:=.le (.k 0) (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2))
private noncomputable def _fqr66:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def _fqr68:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def _fqr69:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 7))
private noncomputable def _fqr70:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.neg (.k 1))
private noncomputable def _fqr71:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 3136755)))
private noncomputable def _fqr72:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 10))))
private noncomputable def _fqr73:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def _fqr74:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr75:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr76:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def _fqr77:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def _fqr78:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 11)))
private noncomputable def _fqr79:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def _fqr80:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def _fqr81:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 4)) (.mul 20 (.v 2))) (.mul 8 (.v 0))) (.k 7))
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 4)) (.mul 2 (.v 6)))
private noncomputable def _fqr83:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def _fqr84:FQ.R:=.lt (.v 6) (.k 2)
private noncomputable def _fqr85:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.k 7))
private noncomputable def _fqr86:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1)) (.k 9)
private noncomputable def _fqr87:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def _fqr88:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.k 1))
private noncomputable def _fqr89:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 1)) (.v 2)) (.mul 6 (.v 0)))
private noncomputable def _fqr90:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def _fqr91:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.k 1))) (.k 1))
private noncomputable def _fqr92:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def _fqr93:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 2) (.mul 4 (.v 1))) (.v 0))) (.k 1))
private noncomputable def _fqr94:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 2) (.mul 4 (.v 0))) (.v 3)) (.sub (.add (.add (.v 4) (.v 3)) (.v 5)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr95:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr96:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 9)
private noncomputable def _fqr97:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 10))) (.k 3)) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)))
private noncomputable def _fqr98:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr99:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 10)) (.k 1)) (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr100:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 2)) (.v 3)) (.mul 6 (.v 1)))
private noncomputable def _fqr101:FQ.R:=.le (.k 9) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr102:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))) (.k 1))
private noncomputable def _fqr103:FQ.R:=.le (.k 9) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr104:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4))) (.k 1))
private noncomputable def _fqr105:FQ.R:=.le (.k 9) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr106:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr107:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 11)))
private noncomputable def _fqr108:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def _fqr109:FQ.R:=.le (.k 0) (.add (.sub (.v 1) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr110:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 1))
private noncomputable def _fqr111:FQ.R:=.le (.k 9) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 4))) (.k 1))
private noncomputable def _fqr112:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def _fqr113:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 12))
private noncomputable def _fqr114:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 10))))
private noncomputable def _fqr115:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4))) (.k 1))
private noncomputable def _fqr116:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr117:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr118:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 11))))
private noncomputable def _fqr119:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr120:FQ.R:=.lt (.sub (.add (.v 12) (.mul 4 (.v 2))) (.v 4)) (.k 9)
private noncomputable def _fqr121:FQ.R:=.le (.k 9) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4))
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 10)))
private noncomputable def _fqr123:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr124:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 12))) (.k 3)) (.add (.mul 3 (.v 0)) (.k 1)))
private noncomputable def _fqr125:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr126:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 11)))
private noncomputable def _fqr127:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 12))))
private noncomputable def _fqr128:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 13))) (.k 3)) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)))
private noncomputable def _fqr129:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 13)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr130:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def _fqr131:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 12)) (.k 1)) (.sub (.add (.v 12) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr132:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 12)) (.k 1)) (.add (.sub (.add (.v 12) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr133:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 11))))
private noncomputable def _fqr134:FQ.R:=.lt (.v 11) (.k 0)
private noncomputable def _fqr135:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 12)))
private noncomputable def _fqr136:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 11))
private noncomputable def _fqr137:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 15))
private noncomputable def _fqr138:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr139:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr140:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr141:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def _fqr142:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr143:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr144:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def _fqr145:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 4))) (.mul 2 (.v 3)))
private noncomputable def _fqr146:FQ.R:=.lt (.v 2) (.k 4)
private noncomputable def _fqr147:FQ.R:=.lt (.v 4) (.neg (.k 2))
private noncomputable def _fqr148:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def _fqr149:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr150:FQ.R:=.le (.neg (.k 2)) (.v 1)
private noncomputable def _fqr151:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.neg (.k 3)))
private noncomputable def _fqr152:FQ.R:=.le (.k 0) (.add (.sub (.v 3) (.v 0)) (.mul 2 (.v 4)))
private noncomputable def _fqr153:FQ.R:=.lt (.v 1) (.neg (.k 2))
private noncomputable def _fqr154:FQ.R:=.lt (.v 4) (.k 4)
private noncomputable def _fqr155:FQ.R:=.le (.k 0) (.sub (.neg (.k 5)) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))))
private noncomputable def _fqr156:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 0))
private noncomputable def _fqr157:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 8))
private noncomputable def _fqr158:FQ.R:=.le (.k 0) (.add (.sub (.v 1) (.v 0)) (.mul 2 (.v 2)))
private noncomputable def _fqr159:FQ.R:=.le (.k 0) (.sub (.k 6) (.v 0))
private noncomputable def _fqr160:FQ.R:=.lt (.v 2) (.neg (.k 2))
private noncomputable def _fqr161:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 2))) (.mul 2 (.v 1)))
private noncomputable def _fqr162:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 11))
private noncomputable def _fqr163:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 5))
private noncomputable def _fqr164:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def _fqr165:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def _fqr166:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 3) (.v 0)) (.mul 2 (.v 4))))
private noncomputable def _fqr167:FQ.R:=.le (.k 4) (.v 4)
private noncomputable def _fqr168:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 0)
private noncomputable def _fqr169:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 5)) (.mul 2 (.v 6)))
private noncomputable def _fqr170:FQ.R:=.lt (.v 1) (.neg (.k 4))
private noncomputable def _fqr171:FQ.R:=.le (.neg (.k 4)) (.v 1)
private noncomputable def _fqr172:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr173:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 12))
private noncomputable def _fqr174:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def _fqr175:FQ.R:=.le (.k 4) (.v 10)
private noncomputable def _fqr176:FQ.R:=.le (.k 0) (.sub (.sub (.v 1) (.v 2)) (.k 1))
private noncomputable def _fqr177:FQ.R:=.le (.k 0) (.sub (.neg (.v 3)) (.k 1))
private noncomputable def _fqr178:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 1)) (.v 0))
private noncomputable def _fqr179:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 8))
private noncomputable def _fqr180:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def _fqr181:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.mul 4 (.v 1))) (.k 1))) (.k 1))
private noncomputable def _fqr182:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 3))) (.v 0))) (.k 1))
private noncomputable def _fqr183:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 2)) (.v 1)) (.v 0))
private noncomputable def _fqr184:FQ.R:=.le (.k 0) (.sub (.sub (.v 4) (.v 0)) (.k 1))
private noncomputable def _fqr185:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 2))) (.v 3)) (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr186:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 0)) (.v 4)) (.v 3))
private noncomputable def _fqr187:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 0)) (.k 1))
private noncomputable def _fqr188:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 8))
private noncomputable def _fqr189:FQ.R:=.le (.k 0) (.sub (.sub (.v 5) (.v 2)) (.k 1))
private noncomputable def _fqr190:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 2)) (.v 5)) (.v 4))
private noncomputable def _fqr191:FQ.R:=.lt (.add (.sub (.add (.v 6) (.mul 4 (.v 0))) (.v 4)) (.sub (.add (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.v 0)))) (.k 6)
private noncomputable def _fqr192:FQ.R:=.le (.k 6) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr193:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def _fqr194:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.neg (.k 2))
private noncomputable def _fqr195:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def _fqr196:FQ.R:=.le (.neg (.k 2)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr197:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr198:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 3) (.mul 4 (.v 2))) (.v 1))) (.k 1))
private noncomputable def _fqr199:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr200:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 4))) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.neg (.k 4)))
private noncomputable def _fqr201:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 4))) (.v 1)) (.sub (.add (.add (.v 2) (.v 1)) (.v 3)) (.mul 2 (.v 4))))) (.k 1))
private noncomputable def _fqr202:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr203:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.mul 218210 (.v 10))) (.k 0)))
private noncomputable def _fqr204:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 11)))
private noncomputable def _fqr205:FQ.R:=.le (.k 0) (.neg (.v 10))
private noncomputable def _fqr206:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 12))
private noncomputable def _fqr207:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0)))
private noncomputable def _fqr208:FQ.R:=.lt (.add (.mul 3 (.v 2)) (.k 1)) (.k 5)
private noncomputable def _fqr209:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr210:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 2))) (.v 1))) (.k 1))
private noncomputable def _fqr211:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr212:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 1))) (.v 5))
private noncomputable def _fqr213:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 1))) (.v 3)) (.sub (.add (.add (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr214:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 2)) (.v 0)) (.v 3))
private noncomputable def _fqr215:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def _fqr216:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 10))
private noncomputable def _fqr217:FQ.R:=.lt (.add (.mul 3 (.v 0)) (.k 1)) (.k 5)
private noncomputable def _fqr218:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11))
private noncomputable def _fqr219:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.neg (.k 4)))
private noncomputable def _fqr220:FQ.R:=.le (.k 5) (.add (.mul 3 (.v 0)) (.k 1))
private noncomputable def _fqr221:FQ.R:=.lt (.v 0) (.k 2)
private noncomputable def _fqr222:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def _fqr223:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr224:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def _fqr225:FQ.R:=.le (.k 2) (.v 2)
private noncomputable def _fqr226:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 13))) (.k 3)) (.add (.mul 3 (.v 0)) (.k 1)))
private noncomputable def _fqr227:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 13)) (.k 1)) (.sub (.add (.v 13) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr228:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 13)) (.k 1)) (.add (.sub (.add (.v 13) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))))
private noncomputable def _fqr229:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1)) (.k 8)
private noncomputable def _fqr230:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))))
private noncomputable def _fqr231:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def _fqr232:FQ.R:=.le (.k 8) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr233:FQ.R:=.lt (.v 4) (.k 0)
private noncomputable def _fqr234:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))))
private noncomputable def _fqr235:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 0)) (.v 2)) (.mul 6 (.v 3)))
private noncomputable def _fqr236:FQ.R:=.le (.k 8) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr237:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4))) (.mul 2 (.v 5))))
private noncomputable def _fqr238:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 6) (.mul 4 (.v 4))) (.v 2))) (.k 1))
private noncomputable def _fqr239:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 1)) (.v 0)) (.v 2))
private noncomputable def _fqr240:FQ.R:=.le (.k 8) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr241:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def _fqr242:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 6) (.mul 4 (.v 4))) (.v 2)) (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 4))))) (.k 1))
private noncomputable def _fqr243:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr244:FQ.R:=.le (.k 0) (.add (.sub (.v 4) (.v 0)) (.mul 2 (.v 5)))
private noncomputable def _fqr245:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 6))))
private noncomputable def _fqr246:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def _fqr247:FQ.R:=.lt (.v 6) (.k 0)
private noncomputable def _fqr248:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 1)) (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 4)))) (.v 5))
private noncomputable def _fqr249:FQ.R:=.lt (.v 4) (.k 3)
private noncomputable def _fqr250:FQ.R:=.le (.k 8) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr251:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def _fqr252:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr253:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr254:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 2)
private noncomputable def _fqr255:FQ.R:=.le (.k 2) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr256:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def _fqr257:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.mul 2 (.v 6)) (.mul 2 (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))) (.mul 2 (.v 12))) (.k 3)) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)))
private noncomputable def _fqr258:FQ.R:=.le (.k 8) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr259:FQ.R:=.le (.k 0) (.add (.sub (.v 9) (.v 0)) (.mul 2 (.v 12)))
private noncomputable def _fqr260:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 13)))
private noncomputable def _fqr261:FQ.R:=.lt (.v 12) (.k 1)
private noncomputable def _fqr262:FQ.R:=.le (.k 0) (.sub (.neg (.v 5)) (.k 1))
private noncomputable def _fqr263:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 3) (.v 4)) (.mul 2 (.v 5))))
private noncomputable def _fqr264:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 6) (.mul 4 (.v 2))) (.v 1))) (.k 1))
private noncomputable def _fqr265:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr266:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 1))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.neg (.k 4)))
private noncomputable def _fqr267:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 5) (.v 3)) (.mul 2 (.v 6))))
private noncomputable def _fqr268:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 7) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr269:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 7)) (.v 3)) (.v 0)) (.v 2))
private noncomputable def _fqr270:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 3))
private noncomputable def _fqr271:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 5))
private noncomputable def _fqr272:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 0))
private noncomputable def _fqr273:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 1))
private noncomputable def _fqr274:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 1)
private noncomputable def _fqr275:FQ.R:=.le (.k 0) (.sub (.sub (.v 2) (.v 3)) (.k 1))
private noncomputable def _fqr276:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 1))) (.v 0))) (.k 1))
private noncomputable def _fqr277:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 3)) (.v 2)) (.v 0))
private noncomputable def _fqr278:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 2))
private noncomputable def _fqr279:FQ.R:=.le (.k 0) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0)))
private noncomputable def _fqr280:FQ.R:=.lt (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 0))) (.k 1)
private noncomputable def _fqr281:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2))) (.neg (.k 2))
private noncomputable def _fqr282:FQ.R:=.le (.neg (.k 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0)))
private noncomputable def _fqr283:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 1)))
private noncomputable def _fqr284:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1)) (.k 7)
private noncomputable def _fqr285:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr286:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 0)))
private noncomputable def _fqr287:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 1))) (.mul 4 (.v 3))) (.k 1)) (.k 7)
private noncomputable def _fqr288:FQ.R:=.le (.k 0) (.neg (.v 1))
private noncomputable def _fqr289:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr290:FQ.R:=.lt (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.k 2)
private noncomputable def _fqr291:FQ.R:=.le (.k 2) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr292:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def _fqr293:FQ.R:=.lt (.v 11) (.k 3)
private noncomputable def _fqr294:FQ.R:=.le (.k 3) (.v 11)
private noncomputable def _fqr295:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr296:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 3) (.mul 4 (.v 2))) (.v 1)) (.sub (.add (.add (.v 4) (.v 1)) (.v 5)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr297:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 4)) (.mul 3 (.v 1))) (.mul 4 (.v 5))) (.k 1))
private noncomputable def _fqr298:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 11)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 12))
private noncomputable def _fqr299:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr300:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 0)))
private noncomputable def _fqr301:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 1))) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.neg (.k 4)))
private noncomputable def _fqr302:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 4) (.mul 4 (.v 1))) (.v 5)) (.sub (.add (.add (.v 2) (.v 5)) (.v 3)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr303:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 2)) (.v 0)) (.v 5))
private noncomputable def _fqr304:FQ.R:=.le (.k 7) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 5))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr305:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 2) (.v 4)) (.v 3)) (.mul 2 (.v 1))) (.mul 2 (.v 5))))
private noncomputable def _fqr306:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 6) (.mul 4 (.v 1))) (.v 4))) (.k 1))
private noncomputable def _fqr307:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 2)) (.v 0)) (.v 4))
private noncomputable def _fqr308:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 0))) (.v 1)) (.k 0))
private noncomputable def _fqr309:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr310:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 0)) (.v 2))
private noncomputable def _fqr311:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def _fqr312:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def _fqr313:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.mul 4 (.v 5))) (.mul 4 (.v 3))) (.neg (.k 4)))
private noncomputable def _fqr314:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.v 6) (.v 7))) (.mul 2 (.v 8)))
private noncomputable def _fqr315:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 6)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0)))) (.v 7))
private noncomputable def _fqr316:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 7)) (.v 3)) (.v 5)) (.v 2))
private noncomputable def _fqr317:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1)) (.k 12)
private noncomputable def _fqr318:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def _fqr319:FQ.R:=.le (.k 12) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr320:FQ.R:=.le (.k 12) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr321:FQ.R:=.le (.k 12) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr322:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 4) (.mul 4 (.v 2))) (.v 1)) (.sub (.add (.add (.v 3) (.v 1)) (.v 5)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr323:FQ.R:=.le (.k 12) (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 1))) (.mul 4 (.v 5))) (.k 1))
private noncomputable def _fqr324:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.v 12) (.v 13))) (.mul 2 (.v 14)))
private noncomputable def _fqr325:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 12)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 13))
private noncomputable def _fqr326:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 13)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr327:FQ.R:=.lt (.v 14) (.k 1)
private noncomputable def _fqr328:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.v 11) (.v 12))) (.mul 2 (.v 13)))
private noncomputable def _fqr329:FQ.R:=.lt (.v 13) (.k 1)
private noncomputable def _fqr330:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def _fqr331:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul 2 (.v 12)))
private noncomputable def _fqr332:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.v 13) (.v 11))) (.mul 2 (.v 14)))
private noncomputable def _fqr333:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 13)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 11))
private noncomputable def _fqr334:FQ.R:=.le (.k 0) (.sub (.add (.v 13) (.v 12)) (.mul 2 (.v 14)))
private noncomputable def _fqr335:FQ.R:=.lt (.v 12) (.k 2)
private noncomputable def _fqr336:FQ.R:=.le (.k 1) (.v 14)
private noncomputable def _fqr337:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 2) (.mul 4 (.v 0))) (.v 3)) (.sub (.add (.add (.v 1) (.v 3)) (.v 4)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr338:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 4))) (.mul 2 (.v 0)))
private noncomputable def _fqr339:FQ.R:=.le (.k 0) (.sub (.add (.v 6) (.v 12)) (.mul 2 (.v 13)))
private noncomputable def _fqr340:FQ.R:=.le (.k 1) (.v 13)
private noncomputable def _fqr341:FQ.R:=.le (.k 2) (.v 13)
private noncomputable def _fqr342:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 4145881)))
private noncomputable def _fqr343:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 16))
private noncomputable def _fqr344:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.k 1)))
private noncomputable def _fqr345:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 16))
private noncomputable def _fqr346:FQ.R:=.lt (.add (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 2) (.v 5)) (.v 3)) (.mul 2 (.v 0)))) (.k 8)
private noncomputable def _fqr347:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.k 1)))
private noncomputable def _fqr348:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def _fqr349:FQ.R:=.le (.k 8) (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr350:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr351:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr352:FQ.R:=.le (.k 8) (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr353:FQ.R:=.le (.k 0) (.sub (.add (.add (.add (.v 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 10)) (.k 1)) (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)))
private noncomputable def _fqr354:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 0)))
private noncomputable def _fqr355:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 3 (.v 4)))
private noncomputable def _fqr356:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 2)
private noncomputable def _fqr357:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 0))) (.mul 8 (.v 3)))
private noncomputable def _fqr358:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def _fqr359:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3)))
private noncomputable def _fqr360:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 1)) (.v 0)) (.v 5))
private noncomputable def _fqr361:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 5))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr362:FQ.R:=.lt (.add (.sub (.add (.v 4) (.mul 4 (.v 3))) (.v 5)) (.sub (.add (.add (.v 1) (.v 5)) (.v 2)) (.mul 2 (.v 3)))) (.k 1)
private noncomputable def _fqr363:FQ.R:=.le (.k 1) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr364:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr365:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr366:FQ.R:=.le (.k 1) (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr367:FQ.R:=.lt (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))) (.k 0)
private noncomputable def _fqr368:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 5))))
private noncomputable def _fqr369:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1))
private noncomputable def _fqr370:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.v 3)) (.mul 3 (.v 2)))
private noncomputable def _fqr371:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1)) (.k 5)
private noncomputable def _fqr372:FQ.R:=.le (.k 5) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr373:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def _fqr374:FQ.R:=.lt (.v 10) (.k 0)
private noncomputable def _fqr375:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr376:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def _fqr377:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.k 0)
private noncomputable def _fqr378:FQ.R:=.le (.k 0) (.sub (.v 2) (.v 3))
private noncomputable def _fqr379:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr380:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def _fqr381:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.v 1)) (.mul 3 (.v 0)))
private noncomputable def _fqr382:FQ.R:=.le (.k 0) (.sub (.v 1) (.v 4))
private noncomputable def _fqr383:FQ.R:=.lt (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3))) (.k 1)
private noncomputable def _fqr384:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 3))
private noncomputable def _fqr385:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 1) (.mul 4 (.v 2))) (.v 0))) (.k 1))
private noncomputable def _fqr386:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr387:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def _fqr388:FQ.R:=.lt (.sub (.add (.v 2) (.mul 4 (.v 4))) (.v 1)) (.k 1)
private noncomputable def _fqr389:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 2))
private noncomputable def _fqr390:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.mul 4 (.v 3))) (.k 1)) (.k 8)
private noncomputable def _fqr391:FQ.R:=.le (.k 0) (.sub (.k 0) (.v 2))
private noncomputable def _fqr392:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 8)
private noncomputable def _fqr393:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 5))
private noncomputable def _fqr394:FQ.R:=.le (.k 0) (.sub (.k 3) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))))
private noncomputable def _fqr395:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11))) (.mul 2 (.v 12)))
private noncomputable def _fqr396:FQ.R:=.lt (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.k 2)
private noncomputable def _fqr397:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 1)) (.v 2)) (.v 0)) (.v 3))
private noncomputable def _fqr398:FQ.R:=.le (.k 2) (.sub (.add (.v 1) (.mul 4 (.v 4))) (.v 3))
private noncomputable def _fqr399:FQ.R:=.lt (.add (.sub (.add (.v 1) (.mul 4 (.v 4))) (.v 3)) (.sub (.add (.add (.v 2) (.v 3)) (.v 5)) (.mul 2 (.v 4)))) (.k 4)
private noncomputable def _fqr400:FQ.R:=.le (.k 8) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 3))) (.mul 4 (.v 5))) (.k 1))
private noncomputable def _fqr401:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def _fqr402:FQ.R:=.le (.k 4) (.add (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr403:FQ.R:=.le (.k 2) (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2))
private noncomputable def _fqr404:FQ.R:=.le (.k 4) (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr405:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 10)))
private noncomputable def _fqr406:FQ.R:=.lt (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 10)
private noncomputable def _fqr407:FQ.R:=.le (.k 10) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr408:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 2 (.v 10))))
private noncomputable def _fqr409:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 4))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def _fqr410:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 5 (.v 4))) (.mul 3 (.v 0))) (.mul 32 (.v 2)))
private noncomputable def _fqr411:FQ.R:=.le (.k 2) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4))
private noncomputable def _fqr412:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def _fqr413:FQ.R:=.le (.k 1) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4))
private noncomputable def _fqr414:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def _fqr415:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.mul 3 (.v 4))) (.v 1)) (.mul 16 (.v 3))) (.mul 3 (.v 0)))
private noncomputable def _fqr416:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 1) (.v 4)) (.v 2)) (.mul 2 (.v 3))) (.v 5))) (.mul 2 (.v 6)))
private noncomputable def _fqr417:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 1)) (.v 0)) (.v 4))
private noncomputable def _fqr418:FQ.R:=.lt (.v 6) (.k 4)
private noncomputable def _fqr419:FQ.R:=.lt (.v 2) (.neg (.k 1))
private noncomputable def _fqr420:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 2))) (.mul 2 (.v 3)))
private noncomputable def _fqr421:FQ.R:=.le (.neg (.k 1)) (.v 1)
private noncomputable def _fqr422:FQ.R:=.le (.k 4) (.v 11)
private noncomputable def _fqr423:FQ.R:=.lt (.v 10) (.k 4)
private noncomputable def _fqr424:FQ.R:=.le (.k 4) (.v 0)
private noncomputable def _fqr425:FQ.R:=.le (.k 1) (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2))
private noncomputable def _fqr426:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.mul 4 (.v 1)))
private noncomputable def _fqr427:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 5) (.mul 4 (.v 2))) (.v 1)) (.sub (.add (.add (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2))))) (.k 1))
private noncomputable def _fqr428:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3)))
private noncomputable def _fqr429:FQ.R:=.lt (.sub (.add (.v 2) (.mul 4 (.v 4))) (.v 1)) (.k 0)
private noncomputable def _fqr430:FQ.R:=.le (.k 0) (.sub (.add (.v 11) (.mul 4 (.v 2))) (.v 4))
private noncomputable def _fqr431:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 2)) (.v 3)) (.mul 6 (.v 0)))
private noncomputable def _fqr432:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0)))
private noncomputable def _fqr433:FQ.R:=.le (.k 0) (.add (.sub (.v 3) (.v 2)) (.k 2))
private noncomputable def _fqr434:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 5))))
private noncomputable def _fqr435:FQ.R:=.lt (.v 5) (.neg (.k 1))
private noncomputable def _fqr436:FQ.R:=.le (.neg (.k 1)) (.v 11)
private noncomputable def _fqr437:FQ.R:=.lt (.v 10) (.neg (.k 1))
private noncomputable def _fqr438:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 10)))
private noncomputable def _fqr439:FQ.R:=.le (.neg (.k 1)) (.v 10)
private noncomputable def _fqr440:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def _fqr441:FQ.R:=.le (.k 0) (.sub (.neg (.v 1)) (.k 2))
private noncomputable def _fqr442:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.neg (.mul 76 (.v 0)))) (.mul 139656 (.v 4))) (.neg (.mul 1544967 (.v 2)))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.k 6494277)) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr443:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 6494277))
private noncomputable def _fqr444:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.neg (.mul 76 (.v 0)))) (.mul 139656 (.v 4))) (.neg (.mul 1544967 (.v 2)))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.k 3136755)) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr445:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9))) (.k 3136755))
private noncomputable def _fqr446:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.neg (.mul 76 (.v 0)))) (.mul 139656 (.v 4))) (.neg (.mul 1544967 (.v 2)))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.neg (.k 4145881))) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr447:FQ.R:=.le (.k 4145881) (.sub (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8))) (.mul 953121 (.v 9)))
private noncomputable def _fqr448:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.neg (.mul 76 (.v 0)))) (.mul 139656 (.v 4))) (.neg (.mul 1544967 (.v 2)))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.add (.mul 9229 (.v 7)) (.mul 24774 (.v 8)))) (.mul 953121 (.v 9))
private noncomputable def _fqr449:FQ.R:=.le (.mul 953121 (.v 9)) (.add (.add (.add (.add (.sub (.add (.sub (.add (.mul 332813 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1337572 (.v 3))) (.mul 76 (.v 0))) (.mul 139656 (.v 4))) (.mul 1544967 (.v 2))) (.mul 1545027 (.v 5))) (.mul 970909 (.v 6))) (.mul 9229 (.v 7))) (.mul 24774 (.v 8)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr0,_fqr1],[1,1]⟩,⟨[_fqr1,_fqr0],[1,1]⟩,⟨[_fqr88,_fqr29],[1,1]⟩,⟨[_fqr156,_fqr29],[1,1]⟩,⟨[_fqr220,_fqr221],[1,3]⟩,⟨[_fqr88,_fqr142],[1,1]⟩,⟨[_fqr88,_fqr350],[1,1]⟩,⟨[_fqr0,_fqr350],[1,1]⟩,⟨[_fqr0,_fqr142],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr2,_fqr1,_fqr3],[1,1,2]⟩,⟨[_fqr30,_fqr0,_fqr35],[1,1,2]⟩,⟨[_fqr67,_fqr29,_fqr68],[1,1,2]⟩,⟨[_fqr67,_fqr142,_fqr3],[1,1,2]⟩,⟨[_fqr67,_fqr424,_fqr387],[1,1,2]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr26,_fqr27,_fqr28,_fqr29],[1,128,20,12]⟩,⟨[_fqr64,_fqr65],[1,1]⟩,⟨[_fqr69,_fqr70],[1,4]⟩,⟨[_fqr1,_fqr89,_fqr56,_fqr90],[6,1,1,1]⟩,⟨[_fqr1,_fqr91,_fqr56,_fqr90],[3,1,4,4]⟩,⟨[_fqr92,_fqr5,_fqr93,_fqr34],[1,4,1,1]⟩,⟨[_fqr102,_fqr103],[1,1]⟩,⟨[_fqr155,_fqr75],[1,4]⟩,⟨[_fqr157,_fqr158,_fqr110,_fqr146],[1,1,1,2]⟩,⟨[_fqr159,_fqr56,_fqr160,_fqr161],[2,2,5,1]⟩,⟨[_fqr179,_fqr27,_fqr28,_fqr29],[1,128,20,12]⟩,⟨[_fqr197,_fqr27,_fqr28,_fqr29],[1,128,20,12]⟩,⟨[_fqr1,_fqr5,_fqr89,_fqr90],[6,1,1,1]⟩,⟨[_fqr1,_fqr5,_fqr91,_fqr90],[3,4,1,4]⟩,⟨[_fqr143,_fqr92,_fqr222,_fqr223],[1,1,2,1]⟩,⟨[_fqr197,_fqr27,_fqr28,_fqr142],[1,128,20,12]⟩,⟨[_fqr102,_fqr236],[1,1]⟩,⟨[_fqr273,_fqr274],[1,4]⟩,⟨[_fqr272,_fqr1,_fqr274],[1,1,4]⟩,⟨[_fqr102,_fqr295],[1,1]⟩,⟨[_fqr1,_fqr5,_fqr89,_fqr300],[32,3,5,1]⟩,⟨[_fqr1,_fqr308,_fqr89,_fqr223],[128,1,20,13]⟩,⟨[_fqr102,_fqr320],[1,1]⟩,⟨[_fqr92,_fqr5,_fqr93,_fqr225],[1,4,1,1]⟩,⟨[_fqr102,_fqr365],[1,1]⟩,⟨[_fqr0,_fqr385,_fqr90,_fqr35],[1,1,4,1]⟩,⟨[_fqr386,_fqr29,_fqr387,_fqr90],[1,1,1,2]⟩,⟨[_fqr143,_fqr92,_fqr223,_fqr222],[1,1,1,2]⟩,⟨[_fqr394,_fqr285],[1,4]⟩,⟨[_fqr64,_fqr403],[1,1]⟩,⟨[_fqr64,_fqr425],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr23,_fqr24,_fqr25],[1,1,2,1,1]⟩,⟨[_fqr4,_fqr56,_fqr24,_fqr25,_fqr66],[1,1,1,1,2]⟩,⟨[_fqr92,_fqr5,_fqr100,_fqr101],[3,24,4,1]⟩,⟨[_fqr1,_fqr176,_fqr177,_fqr178,_fqr34],[1,1,2,1,2]⟩,⟨[_fqr179,_fqr180,_fqr27,_fqr181,_fqr29],[1,15,8,5,12]⟩,⟨[_fqr29,_fqr5,_fqr23,_fqr24,_fqr25],[1,1,2,1,1]⟩,⟨[_fqr197,_fqr180,_fqr27,_fqr181,_fqr29],[1,15,8,5,12]⟩,⟨[_fqr30,_fqr207,_fqr112,_fqr35,_fqr208],[24,3,60,48,8]⟩,⟨[_fqr29,_fqr5,_fqr27,_fqr177,_fqr209],[1,1,1,2,1]⟩,⟨[_fqr29,_fqr5,_fqr23,_fqr24,_fqr224],[1,1,2,1,1]⟩,⟨[_fqr197,_fqr180,_fqr27,_fqr181,_fqr142],[1,15,8,5,12]⟩,⟨[_fqr29,_fqr5,_fqr24,_fqr25,_fqr222],[1,1,1,1,2]⟩,⟨[_fqr197,_fqr27,_fqr180,_fqr181,_fqr29],[1,8,15,5,12]⟩,⟨[_fqr197,_fqr180,_fqr29,_fqr256,_fqr281],[1,20,12,32,20]⟩,⟨[_fqr29,_fqr56,_fqr283,_fqr284,_fqr9],[3,4,2,1,6]⟩,⟨[_fqr1,_fqr5,_fqr34,_fqr286,_fqr287],[8,15,12,4,5]⟩,⟨[_fqr29,_fqr288,_fqr289,_fqr290],[1,8,1,4]⟩,⟨[_fqr92,_fqr5,_fqr100,_fqr289],[3,24,4,1]⟩,⟨[_fqr92,_fqr5,_fqr100,_fqr319],[3,24,4,1]⟩,⟨[_fqr29,_fqr56,_fqr27,_fqr209,_fqr112],[1,1,1,1,2]⟩,⟨[_fqr30,_fqr345,_fqr347,_fqr35,_fqr348],[8,1,8,16,20]⟩,⟨[_fqr343,_fqr27,_fqr180,_fqr1,_fqr181],[1,8,15,12,5]⟩,⟨[_fqr67,_fqr357,_fqr25,_fqr358,_fqr68],[20,1,8,8,40]⟩,⟨[_fqr29,_fqr56,_fqr23,_fqr24,_fqr25],[1,1,2,1,1]⟩,⟨[_fqr28,_fqr384,_fqr285,_fqr90,_fqr380],[5,3,1,32,3]⟩,⟨[_fqr29,_fqr389,_fqr225,_fqr283,_fqr390],[15,8,12,4,5]⟩,⟨[_fqr29,_fqr56,_fqr23,_fqr24,_fqr224],[1,1,2,1,1]⟩,⟨[_fqr30,_fqr207,_fqr431,_fqr34,_fqr35],[128,1,20,12,256]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9],[1,1,2,1,1,4]⟩,⟨[_fqr30,_fqr31,_fqr32,_fqr33,_fqr34,_fqr35],[8,1,15,5,12,16]⟩,⟨[_fqr4,_fqr56,_fqr6,_fqr7,_fqr8,_fqr9],[1,1,2,1,1,4]⟩,⟨[_fqr30,_fqr27,_fqr85,_fqr35,_fqr86,_fqr87],[8,6,1,16,2,12]⟩,⟨[_fqr92,_fqr109,_fqr110,_fqr87,_fqr111,_fqr112],[3,4,4,4,1,8]⟩,⟨[_fqr143,_fqr25,_fqr144,_fqr145,_fqr146,_fqr147],[2,2,2,1,4,5]⟩,⟨[_fqr151,_fqr152,_fqr37,_fqr34,_fqr153,_fqr154],[1,8,8,8,20,16]⟩,⟨[_fqr162,_fqr166,_fqr25,_fqr167,_fqr168],[1,1,1,2,4]⟩,⟨[_fqr92,_fqr176,_fqr180,_fqr182,_fqr183,_fqr34],[1,1,8,2,1,2]⟩,⟨[_fqr29,_fqr56,_fqr6,_fqr7,_fqr8,_fqr9],[1,1,2,1,1,4]⟩,⟨[_fqr29,_fqr110,_fqr27,_fqr198,_fqr199,_fqr8],[1,1,8,2,1,1]⟩,⟨[_fqr29,_fqr110,_fqr27,_fqr180,_fqr210,_fqr211],[1,1,8,1,2,1]⟩,⟨[_fqr29,_fqr110,_fqr27,_fqr198,_fqr199,_fqr140],[1,1,8,2,1,1]⟩,⟨[_fqr30,_fqr207,_fqr32,_fqr34,_fqr35,_fqr229],[8,1,15,12,16,5]⟩,⟨[_fqr1,_fqr230,_fqr231,_fqr232,_fqr233],[1,4,8,1,8]⟩,⟨[_fqr234,_fqr235,_fqr236,_fqr233],[3,1,1,6]⟩,⟨[_fqr234,_fqr243,_fqr233],[1,1,2]⟩,⟨[_fqr197,_fqr27,_fqr166,_fqr25,_fqr28,_fqr215],[1,128,12,12,20,24]⟩,⟨[_fqr92,_fqr5,_fqr275,_fqr276,_fqr277,_fqr25],[1,8,1,2,1,2]⟩,⟨[_fqr30,_fqr278,_fqr231,_fqr279,_fqr280,_fqr35],[8,5,3,5,1,16]⟩,⟨[_fqr30,_fqr278,_fqr231,_fqr280,_fqr35,_fqr282],[8,5,3,1,16,5]⟩,⟨[_fqr1,_fqr5,_fqr337,_fqr225,_fqr338],[12,3,5,5,1]⟩,⟨[_fqr351,_fqr352],[1,1]⟩,⟨[_fqr29,_fqr230,_fqr231,_fqr233,_fqr364],[1,4,8,8,1]⟩,⟨[_fqr234,_fqr235,_fqr233,_fqr365],[3,1,6,1]⟩,⟨[_fqr64,_fqr366,_fqr367],[1,1,1]⟩,⟨[_fqr351,_fqr366],[1,1]⟩,⟨[_fqr30,_fqr34,_fqr370,_fqr25,_fqr35,_fqr371],[8,12,1,13,16,5]⟩,⟨[_fqr376,_fqr8,_fqr377],[1,2,1]⟩,⟨[_fqr29,_fqr56,_fqr378,_fqr379,_fqr380,_fqr87],[1,1,1,1,1,2]⟩,⟨[_fqr0,_fqr381,_fqr382,_fqr383,_fqr215],[3,1,1,4,1]⟩,⟨[_fqr29,_fqr110,_fqr24,_fqr8,_fqr224,_fqr388],[1,1,1,8,1,2]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr351,_fqr404],[1,1]⟩,⟨[_fqr29,_fqr110,_fqr24,_fqr25,_fqr8,_fqr429],[1,1,1,1,8,2]⟩,⟨[_fqr30,_fqr207,_fqr8,_fqr33,_fqr34,_fqr35],[8,1,15,5,12,16]⟩]
private theorem _fqk5:FQ.allOk 5 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr30,_fqr36,_fqr37,_fqr38,_fqr39,_fqr13,_fqr35],[8,1,1,2,1,1,16]⟩,⟨[_fqr30,_fqr94,_fqr8,_fqr34,_fqr35,_fqr95],[2,1,1,1,4,1]⟩,⟨[_fqr4,_fqr56,_fqr138,_fqr34,_fqr139,_fqr140,_fqr141],[1,1,1,1,1,2,2]⟩,⟨[_fqr179,_fqr27,_fqr180,_fqr184,_fqr185,_fqr186,_fqr29],[1,48,10,10,20,10,32]⟩,⟨[_fqr29,_fqr5,_fqr200,_fqr32,_fqr201,_fqr202,_fqr34],[6,10,1,48,20,10,26]⟩,⟨[_fqr29,_fqr5,_fqr27,_fqr212,_fqr213,_fqr214,_fqr215],[1,8,3,1,3,1,2]⟩,⟨[_fqr29,_fqr5,_fqr200,_fqr32,_fqr201,_fqr202,_fqr225],[6,10,1,48,20,10,26]⟩,⟨[_fqr1,_fqr248,_fqr95,_fqr249,_fqr68,_fqr250],[1,4,4,8,8,1]⟩,⟨[_fqr29,_fqr5,_fqr138,_fqr34,_fqr262,_fqr139,_fqr215],[1,1,1,1,2,1,2]⟩,⟨[_fqr197,_fqr27,_fqr180,_fqr184,_fqr185,_fqr186,_fqr29],[1,48,10,10,20,10,32]⟩,⟨[_fqr29,_fqr110,_fqr27,_fqr296,_fqr199,_fqr8,_fqr297],[2,1,8,4,2,2,1]⟩,⟨[_fqr29,_fqr5,_fqr301,_fqr27,_fqr302,_fqr303,_fqr304],[26,128,1,46,60,30,10]⟩,⟨[_fqr29,_fqr5,_fqr27,_fqr266,_fqr309,_fqr310,_fqr224],[6,48,10,1,20,10,26]⟩,⟨[_fqr29,_fqr110,_fqr27,_fqr180,_fqr322,_fqr211,_fqr323],[2,1,8,2,4,2,1]⟩,⟨[_fqr30,_fqr345,_fqr27,_fqr215,_fqr35,_fqr346],[48,1,12,20,96,20]⟩,⟨[_fqr29,_fqr359,_fqr360,_fqr56,_fqr25,_fqr361,_fqr362],[30,1,30,42,128,10,60]⟩,⟨[_fqr2,_fqr34,_fqr368,_fqr241,_fqr3,_fqr369],[8,1,4,8,16,1]⟩,⟨[_fqr29,_fqr397,_fqr398,_fqr399,_fqr225,_fqr400],[1,1,2,4,1,1]⟩,⟨[_fqr29,_fqr56,_fqr27,_fqr426,_fqr427,_fqr139,_fqr224],[6,14,48,1,20,10,26]⟩,⟨[_fqr30,_fqr34,_fqr231,_fqr38,_fqr39,_fqr13,_fqr35],[8,1,1,2,1,1,16]⟩,⟨[_fqr197,_fqr433,_fqr8,_fqr434,_fqr29,_fqr112,_fqr435],[1,32,20,20,12,32,40]⟩]
private theorem _fqk6:FQ.allOk 6 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr30,_fqr36,_fqr40,_fqr41,_fqr42,_fqr43,_fqr25,_fqr35],[48,10,1,10,20,10,22,96]⟩,⟨[_fqr30,_fqr6,_fqr81,_fqr82,_fqr83,_fqr84,_fqr35,_fqr9],[8,20,1,8,8,16,16,40]⟩,⟨[_fqr4,_fqr56,_fqr138,_fqr169,_fqr34,_fqr139,_fqr84,_fqr167],[1,1,1,2,1,1,4,2]⟩,⟨[_fqr30,_fqr188,_fqr32,_fqr189,_fqr190,_fqr34,_fqr35,_fqr191],[48,1,10,10,10,32,96,20]⟩,⟨[_fqr29,_fqr237,_fqr238,_fqr239,_fqr56,_fqr240,_fqr241],[1,4,2,1,1,1,8]⟩,⟨[_fqr29,_fqr237,_fqr242,_fqr239,_fqr56,_fqr240,_fqr241],[1,2,2,1,1,1,4]⟩,⟨[_fqr197,_fqr180,_fqr244,_fqr245,_fqr15,_fqr3,_fqr246,_fqr247],[1,4,4,4,4,16,8,8]⟩,⟨[_fqr29,_fqr110,_fqr27,_fqr263,_fqr25,_fqr264,_fqr265,_fqr95],[1,1,8,1,1,2,1,2]⟩,⟨[_fqr29,_fqr5,_fqr301,_fqr27,_fqr305,_fqr306,_fqr307,_fqr241],[16,128,1,36,20,40,20,40]⟩,⟨[_fqr29,_fqr415,_fqr416,_fqr417,_fqr215,_fqr418,_fqr419,_fqr420],[20,1,34,17,48,68,96,22]⟩,⟨[_fqr30,_fqr34,_fqr432,_fqr13,_fqr42,_fqr43,_fqr25,_fqr35],[48,10,1,10,20,10,22,96]⟩]
private theorem _fqk7:FQ.allOk 7 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr29,_fqr5,_fqr27,_fqr266,_fqr267,_fqr13,_fqr268,_fqr269,_fqr195],[6,48,10,1,26,26,20,10,52]⟩]
private theorem _fqk8:FQ.allOk 8 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr30,_fqr27,_fqr313,_fqr180,_fqr314,_fqr315,_fqr316,_fqr317,_fqr35,_fqr318],[8,59,3,60,16,8,12,13,16,32]⟩]
private theorem _fqk9:FQ.allOk 9 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr10,_fqr11,_fqr12,_fqr13,_fqr8,_fqr59,_fqr61,_fqr18,_fqr19,_fqr21,_fqr63],[1,24774,1337572,1545027,139656,1544967,76,970909,953121,9229,1330948]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr15,_fqr69,_fqr55,_fqr49,_fqr29,_fqr21,_fqr35],[4,99096,5350288,6180108,3325012,360313,3883636,3812484,71088,36916,15535144]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr15,_fqr113,_fqr55,_fqr49,_fqr21,_fqr35,_fqr105],[4,99096,3909036,6180108,4459267,360313,3883636,3812484,36916,14022804,378085]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr8,_fqr59,_fqr162,_fqr163,_fqr18,_fqr19,_fqr21,_fqr153],[7,173418,10815189,977592,8152873,2662428,9363004,6796363,6671847,64603,6654740]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr8,_fqr59,_fqr162,_fqr18,_fqr19,_fqr21,_fqr170],[7,173418,9363004,10815189,977592,8152873,2662428,6796363,6671847,64603,6654740]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr14,_fqr8,_fqr113,_fqr162,_fqr18,_fqr19,_fqr21,_fqr170],[7,173418,10687748,127441,977592,2340751,1324856,6796363,6671847,64603,26718320]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr8,_fqr137,_fqr18,_fqr19,_fqr34,_fqr21,_fqr170],[5,123870,6687860,7725135,698280,2662428,4854545,4765605,85459765,46145,19967260]⟩,⟨[_fqr71,_fqr11,_fqr179,_fqr13,_fqr14,_fqr15,_fqr187,_fqr49,_fqr21,_fqr195,_fqr196],[4,99096,1203127,4100240,2079868,2003876,5350288,3812484,36916,3883636,2562500]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr14,_fqr15,_fqr1,_fqr18,_fqr46,_fqr49,_fqr21,_fqr223],[1,24774,1337572,1545027,1191566,378085,970909,1331222,953121,9229,5325038]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr343,_fqr14,_fqr15,_fqr1,_fqr55,_fqr49,_fqr21,_fqr223],[4,99096,5350288,360313,6180108,3325012,71088,3883636,3812484,36916,15535144]⟩,⟨[_fqr354,_fqr11,_fqr197,_fqr13,_fqr14,_fqr428,_fqr441,_fqr18,_fqr19,_fqr55,_fqr21],[1,24774,148150,1477212,67815,334393,3134256,831253,953121,139656,9229]⟩,⟨[_fqr442,_fqr443],[1,1]⟩,⟨[_fqr444,_fqr445],[1,1]⟩,⟨[_fqr446,_fqr447],[1,1]⟩,⟨[_fqr448,_fqr449],[1,1]⟩]
private theorem _fqk10:FQ.allOk 10 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr8,_fqr136,_fqr162,_fqr18,_fqr19,_fqr21,_fqr170],[112,2774688,174266683,173043024,15641472,8152873,34445975,108741808,106749552,1033648,106475840]⟩]
private theorem _fqk11:FQ.allOkB 281474976710656 10 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr10,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr45,_fqr18,_fqr46,_fqr19,_fqr21,_fqr47],[2,49548,2234770,678228,3090054,3048628,499229,1941818,3327940,1906242,18458,4469540]⟩,⟨[_fqr10,_fqr11,_fqr12,_fqr26,_fqr14,_fqr15,_fqr51,_fqr49,_fqr20,_fqr29,_fqr21,_fqr35],[4,99096,3408470,360313,6180108,5266830,1941818,3812484,1941818,3954724,36916,15535144]⟩,⟨[_fqr10,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr45,_fqr55,_fqr19,_fqr49,_fqr21,_fqr47],[20,495480,169748,4010036,30900540,16625060,5685351,19418180,7973444,11088976,184580,339496]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr15,_fqr69,_fqr51,_fqr49,_fqr20,_fqr29,_fqr21,_fqr35],[4,99096,3408470,6180108,5266830,360313,1941818,3812484,1941818,3954724,36916,15535144]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr69,_fqr97,_fqr49,_fqr20,_fqr29,_fqr21,_fqr98,_fqr35],[4,99096,2849846,6180108,360313,1941818,3812484,2500442,5337918,36916,1117248,23302416]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr69,_fqr99,_fqr49,_fqr29,_fqr21,_fqr35],[8,198192,10700576,12360216,6650024,323835,7767272,7624968,11083776,73832,46773380]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr15,_fqr113,_fqr51,_fqr49,_fqr20,_fqr21,_fqr35,_fqr105],[4,99096,1967218,6180108,9313812,360313,1941818,3812484,1941818,36916,10139168,1348994]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr14,_fqr8,_fqr173,_fqr114,_fqr18,_fqr123,_fqr21,_fqr149],[1,24774,6320,60,1544967,139656,332813,1331176,970909,378055,9229,2662352]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr179,_fqr13,_fqr15,_fqr187,_fqr18,_fqr19,_fqr46,_fqr21,_fqr47],[1,24774,2021689,221355,1545027,2089504,1337572,970909,953121,2229160,9229,4043378]⟩,⟨[_fqr71,_fqr11,_fqr179,_fqr14,_fqr32,_fqr187,_fqr19,_fqr51,_fqr20,_fqr21,_fqr194,_fqr3],[8,198192,6308465,12360216,11817696,6816940,7624968,3883636,3883636,73832,22351356,58335136]⟩,⟨[_fqr71,_fqr11,_fqr179,_fqr14,_fqr15,_fqr187,_fqr51,_fqr49,_fqr20,_fqr29,_fqr21,_fqr35],[4,99096,360313,6180108,5266830,3408470,1941818,3812484,1941818,7363194,36916,15535144]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr179,_fqr13,_fqr15,_fqr187,_fqr19,_fqr55,_fqr49,_fqr21,_fqr47],[20,495480,169748,5685351,30900540,16625060,26751440,3963408,19418180,15099012,184580,339496]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr27,_fqr32,_fqr270,_fqr216,_fqr18,_fqr19,_fqr49,_fqr21],[1,24774,2336011,1545027,3780041,139656,332813,218210,970909,620384,332737,9229]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr8,_fqr59,_fqr272,_fqr216,_fqr18,_fqr19,_fqr21,_fqr255],[1,24774,1337572,1545027,139656,1544967,76,218210,970909,953121,9229,1330948]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr14,_fqr32,_fqr219,_fqr216,_fqr18,_fqr19,_fqr21,_fqr312],[1,24774,6320,60,1544967,139656,332813,218210,970909,953121,9229,1331176]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr27,_fqr32,_fqr271,_fqr216,_fqr18,_fqr49,_fqr21,_fqr299],[15,371610,20063580,23175405,134766055,1416210,4946953,3273150,14563635,14296815,138435,226210]⟩,⟨[_fqr342,_fqr11,_fqr343,_fqr13,_fqr59,_fqr60,_fqr344,_fqr18,_fqr19,_fqr20,_fqr21,_fqr47],[1,24774,332813,1545027,1544967,1197916,1337648,970909,953121,1337572,9229,2675144]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr13,_fqr15,_fqr18,_fqr59,_fqr19,_fqr20,_fqr21,_fqr349,_fqr223],[1,24774,450096,1545027,747820,970909,7757375,953121,887476,9229,1774952,4881308]⟩,⟨[_fqr342,_fqr11,_fqr13,_fqr15,_fqr18,_fqr28,_fqr19,_fqr49,_fqr20,_fqr21,_fqr349,_fqr223],[6,148644,9270162,7187496,5825454,9557759,4262695,1456031,8025432,55374,16050864,33444455]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr13,_fqr15,_fqr18,_fqr104,_fqr19,_fqr20,_fqr21,_fqr349,_fqr223],[2,49548,2451667,3090054,4598590,1941818,4654425,1906242,223477,18458,5101379,8211141]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr343,_fqr14,_fqr15,_fqr1,_fqr51,_fqr49,_fqr20,_fqr21,_fqr223],[4,99096,3408470,360313,6180108,5266830,3954724,1941818,3812484,1941818,36916,15535144]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr343,_fqr14,_fqr32,_fqr1,_fqr97,_fqr49,_fqr20,_fqr21,_fqr223],[4,99096,3408470,360313,6180108,558624,5896542,1941818,3812484,1941818,36916,23302416]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr13,_fqr15,_fqr353,_fqr19,_fqr49,_fqr20,_fqr21,_fqr349,_fqr223],[4,99096,3732305,6180108,8826631,3883636,1900357,1912127,1617983,36916,3235966,19505438]⟩,⟨[_fqr342,_fqr11,_fqr25,_fqr343,_fqr14,_fqr15,_fqr99,_fqr49,_fqr20,_fqr21,_fqr349,_fqr223],[14,346836,12865010,793413,21630378,17498540,13592726,13343694,5860998,129206,11721996,65597384]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr14,_fqr60,_fqr51,_fqr57,_fqr21,_fqr76,_fqr372,_fqr256,_fqr148],[4,99096,15500162,6180108,10231191,1941818,10149874,36916,24183384,5685351,2882504,3812484]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr197,_fqr14,_fqr60,_fqr51,_fqr49,_fqr20,_fqr21,_fqr253,_fqr148],[20,495480,17042350,5685351,30900540,26334150,9709090,7765752,9709090,184580,31070288,11296668]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr18,_fqr19,_fqr46,_fqr20,_fqr21,_fqr90,_fqr221,_fqr47],[1,24774,1545027,7854176,970909,953121,6656260,1337572,9229,9105049,5331404,2675144]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr19,_fqr51,_fqr20,_fqr21,_fqr285,_fqr90,_fqr221,_fqr47],[10,247740,15450270,21688250,9531210,4854545,13375720,92290,11370702,84874,4638299,17042350]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr19,_fqr97,_fqr20,_fqr21,_fqr285,_fqr90,_fqr221,_fqr47],[10,247740,15450270,7124615,9531210,4854545,13375720,92290,15254338,7852146,7551026,17042350]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr19,_fqr353,_fqr20,_fqr21,_fqr285,_fqr90,_fqr221,_fqr47],[5,123870,7725135,15698670,4765605,4854545,6687860,46145,5685351,19460617,9600967,13375720]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr19,_fqr99,_fqr20,_fqr21,_fqr285,_fqr90,_fqr221,_fqr47],[1,24774,1545027,2168825,953121,970909,1337572,9229,1331252,2338669,1337648,2675144]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr19,_fqr55,_fqr20,_fqr21,_fqr285,_fqr90,_fqr221,_fqr47],[5,123870,7725135,10844125,4765605,4854545,6687860,46145,5685351,42437,9600967,13375720]⟩]
private theorem _fqk12:FQ.allOk 11 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr391,_fqr114,_fqr18,_fqr21,_fqr47,_fqr285,_fqr392],[12,297288,16050864,18540324,15973827,10914028,11437452,11650908,110748,22874904,19787812,4765985]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr393,_fqr114,_fqr18,_fqr21,_fqr142,_fqr47,_fqr392],[8,198192,10700576,12360216,24291753,4207471,7624968,7767272,73832,10914028,15249936,7724835]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr8,_fqr180,_fqr114,_fqr18,_fqr21,_fqr142,_fqr47,_fqr285,_fqr392],[8,198192,12360216,24291753,10700576,7624968,7767272,73832,10914028,15249936,16829884,7724835]⟩,⟨[_fqr354,_fqr11,_fqr405,_fqr13,_fqr8,_fqr355,_fqr401,_fqr18,_fqr19,_fqr46,_fqr21,_fqr374],[6,148644,22664741,9270162,5383772,1117385,2006358,5825454,5718726,127441,55374,45329482]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr59,_fqr114,_fqr401,_fqr18,_fqr21,_fqr407,_fqr47],[4,99096,1537500,6180108,4371412,6179868,3812484,953197,3883636,36916,378055,7624968]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr13,_fqr60,_fqr401,_fqr18,_fqr19,_fqr46,_fqr21,_fqr47],[2,49548,2234770,678228,3090054,1051712,499229,1941818,1906242,3327940,18458,4469540]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr114,_fqr401,_fqr18,_fqr19,_fqr55,_fqr21,_fqr47],[32,792768,6382108,49440864,9989848,17878160,9105049,169748,12621712,30899340,295328,35756320]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr114,_fqr27,_fqr401,_fqr19,_fqr55,_fqr21,_fqr47],[20,495480,4010036,30900540,6116344,11088976,169748,5685351,7973444,19418180,184580,22177952]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr60,_fqr114,_fqr27,_fqr409,_fqr18,_fqr19,_fqr21,_fqr47],[1,24774,2336011,1545027,858783,332737,3780041,332813,970909,620384,9229,665474]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr60,_fqr114,_fqr27,_fqr410,_fqr18,_fqr21,_fqr142,_fqr47],[1,24774,1337572,1545027,1524409,953121,9105049,332813,970909,9229,45242,1906242]⟩,⟨[_fqr354,_fqr11,_fqr405,_fqr197,_fqr13,_fqr14,_fqr8,_fqr428,_fqr18,_fqr19,_fqr21,_fqr374],[1,24774,3343740,165607,1337556,207471,139656,334393,970909,953121,9229,6687480]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr13,_fqr60,_fqr428,_fqr18,_fqr19,_fqr46,_fqr21,_fqr47],[2,49548,2234770,678228,3090054,3048628,499229,1941818,1906242,3327940,18458,4469540]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr14,_fqr8,_fqr428,_fqr273,_fqr72,_fqr55,_fqr49,_fqr21,_fqr437],[8,198192,3075180,12360216,1117548,1906349,756170,7767572,7767272,7624968,73832,15535144]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr13,_fqr60,_fqr428,_fqr273,_fqr19,_fqr55,_fqr21,_fqr47,_fqr3],[8,198192,6107504,12360216,6650024,2675144,353947,7624968,7767272,73832,12215008,15099012]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr14,_fqr60,_fqr438,_fqr55,_fqr49,_fqr21,_fqr439,_fqr35],[1,24774,1337572,756170,788857,1569651,738398,970909,953121,9229,1476796,4946953]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr13,_fqr60,_fqr428,_fqr440,_fqr55,_fqr49,_fqr21,_fqr47],[20,495480,169748,4010036,30900540,16625060,5685351,7973444,19418180,11088976,184580,339496]⟩]
private theorem _fqk13:FQ.allOk 11 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15,_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr22],[1,24774,1004835,60,1544967,193081,332813,665474,305435,953121,332737,9229,1330948]⟩,⟨[_fqr10,_fqr11,_fqr44,_fqr26,_fqr13,_fqr15,_fqr45,_fqr48,_fqr49,_fqr50,_fqr21,_fqr47,_fqr3],[16,396384,4732344,1714379,24720432,21067320,3408470,7767272,15249936,7767272,147664,9464688,11491364]⟩,⟨[_fqr10,_fqr11,_fqr44,_fqr26,_fqr13,_fqr32,_fqr45,_fqr52,_fqr19,_fqr49,_fqr50,_fqr21,_fqr47],[40,990960,31408584,6733163,61801080,5586240,8521175,19418180,159544,37965296,19418180,369160,62817168]⟩,⟨[_fqr10,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr45,_fqr53,_fqr19,_fqr49,_fqr21,_fqr47],[20,495480,77842468,4010036,30900540,36043240,5685351,19418180,7973444,11088976,184580,155684936]⟩,⟨[_fqr10,_fqr11,_fqr44,_fqr12,_fqr26,_fqr13,_fqr15,_fqr45,_fqr54,_fqr49,_fqr21,_fqr47],[4,99096,9354676,1537500,378055,6180108,3325012,953197,3883636,3812484,36916,18709352]⟩,⟨[_fqr10,_fqr11,_fqr12,_fqr26,_fqr13,_fqr15,_fqr17,_fqr49,_fqr57,_fqr34,_fqr21,_fqr22,_fqr58],[1,24774,2290769,332813,1545027,1784450,970909,953121,953197,9964245,9229,1941818,2877303]⟩,⟨[_fqr10,_fqr11,_fqr12,_fqr13,_fqr59,_fqr60,_fqr61,_fqr17,_fqr19,_fqr20,_fqr21,_fqr22,_fqr62],[2,49548,1704235,3090054,3089934,691597,971061,1941818,1906242,970909,18458,3883636,1221740]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr60,_fqr77,_fqr78,_fqr18,_fqr19,_fqr34,_fqr21,_fqr79,_fqr80],[1,24774,1337572,1545027,6516604,3993832,6656260,970909,4946953,9105049,9229,7987664,13312520]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr17,_fqr46,_fqr49,_fqr20,_fqr21,_fqr22,_fqr96,_fqr35],[4,99096,3408470,6180108,7158487,3883636,8414942,3812484,1941818,36916,7767272,879883,21729630]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr53,_fqr49,_fqr29,_fqr21,_fqr47,_fqr35],[1,24774,1617983,1337572,1545027,1802162,970909,953121,738398,9229,3235966,5685351]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr27,_fqr17,_fqr104,_fqr49,_fqr57,_fqr21,_fqr22,_fqr105],[1,24774,6284525,1545027,10770401,39251789,970909,10864815,953121,4946953,9229,1941818,1664065]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr27,_fqr17,_fqr106,_fqr49,_fqr57,_fqr21,_fqr22,_fqr105],[4,99096,25138100,6180108,32216789,70088636,3883636,43459260,3812484,19787812,36916,7767272,17521075]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr107,_fqr18,_fqr19,_fqr46,_fqr21,_fqr47,_fqr108],[1,24774,9105049,1337572,1545027,6516604,3993832,970909,4946953,6656260,9229,18210098,7987664]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr15,_fqr113,_fqr69,_fqr77,_fqr19,_fqr52,_fqr50,_fqr21,_fqr105,_fqr76],[8,198192,12360216,10660971,1704235,561418,1829516,9454484,3883636,3883636,73832,3926073,3659032]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr113,_fqr19,_fqr53,_fqr49,_fqr21,_fqr47],[20,495480,77842468,4010036,30900540,36043240,5685351,7973444,19418180,11088976,184580,155684936]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr113,_fqr19,_fqr54,_fqr21,_fqr47,_fqr105],[2,49548,3346162,678228,3090054,4158461,499229,1906242,1941818,18458,6692324,831985]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr15,_fqr77,_fqr18,_fqr19,_fqr46,_fqr50,_fqr21,_fqr121,_fqr79],[2,49548,12625,3090054,10370689,10650183,1941818,12556425,13312520,2662519,18458,5325038,21300366]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr14,_fqr32,_fqr113,_fqr114,_fqr133,_fqr123,_fqr55,_fqr21,_fqr134,_fqr47],[8,198192,50500,12360216,1117548,2662519,10649648,7767572,3024680,7767272,73832,15535144,21299296]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr59,_fqr60,_fqr17,_fqr20,_fqr21,_fqr148,_fqr149,_fqr80,_fqr75,_fqr150],[1,24774,1545027,2882615,1197916,970909,1337572,9229,953121,1704235,1941818,662428,3344120]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr27,_fqr136,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr80],[1,24774,2003274,1545027,193081,3780041,332813,665474,305435,953121,332737,9229,1330948]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr59,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr165,_fqr171,_fqr172],[1,24774,1197916,1545027,1684699,279312,691597,953121,139656,9229,558624,349330,1261386]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15,_fqr16,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr165],[1,24774,1004835,60,1544967,193081,332813,665474,305435,953121,332737,9229,1330948]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr179,_fqr13,_fqr15,_fqr48,_fqr49,_fqr50,_fqr21,_fqr47,_fqr192,_fqr193],[15,371610,36354527,2985837,23175405,56927294,19479277,14296815,20063580,138435,72709054,1168606,24394919]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr179,_fqr13,_fqr32,_fqr187,_fqr19,_fqr52,_fqr49,_fqr50,_fqr21,_fqr47],[20,495480,15704292,7627169,30900540,2793120,17042350,79772,9709090,18982648,9709090,184580,31408584]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr179,_fqr13,_fqr15,_fqr187,_fqr19,_fqr53,_fqr49,_fqr21,_fqr47],[20,495480,77842468,5685351,30900540,36043240,26751440,3963408,19418180,15099012,184580,155684936]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr179,_fqr13,_fqr15,_fqr187,_fqr54,_fqr49,_fqr29,_fqr21,_fqr47],[1,24774,2338669,332813,1545027,831253,1337572,970909,953121,384375,9229,4677338]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr216,_fqr18,_fqr19,_fqr46,_fqr21,_fqr80,_fqr217],[3,74322,27315147,4012716,4635081,19549812,654630,2912727,2859363,19968780,27687,54630294,3993832]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr14,_fqr15,_fqr1,_fqr216,_fqr218,_fqr48,_fqr49,_fqr50,_fqr21,_fqr35],[2,49548,1343922,3090054,3714354,2337675,436420,720626,970909,1906242,1331222,18458,10650076]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr14,_fqr219,_fqr1,_fqr216,_fqr218,_fqr52,_fqr49,_fqr50,_fqr21,_fqr35],[8,198192,8613704,3746512,1611131,9996320,1745680,744832,3883636,7624968,4256052,73832,28049900]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr15,_fqr219,_fqr1,_fqr216,_fqr54,_fqr49,_fqr21,_fqr35],[8,198192,9405236,12360216,6650024,323835,12379116,1745680,7767272,7624968,73832,46773380]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr14,_fqr15,_fqr1,_fqr216,_fqr218,_fqr55,_fqr49,_fqr50,_fqr21,_fqr35],[2,49548,2314831,3090054,2743445,395857,436420,720626,1941818,1906242,360313,18458,10650076]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr14,_fqr15,_fqr219,_fqr216,_fqr118,_fqr18,_fqr46,_fqr21,_fqr80],[16,396384,1613340,12098720,12621712,5326604,4946953,3491360,15249936,15534544,7561100,147664,30499872]⟩]
private theorem _fqk14:FQ.allOk 12 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr118,_fqr18,_fqr19,_fqr55,_fqr21,_fqr80],[32,792768,6382108,49440864,26430348,9105049,6982720,17878160,169748,12621712,30899340,295328,35756320]⟩,⟨[_fqr203,_fqr11,_fqr197,_fqr14,_fqr15,_fqr219,_fqr205,_fqr48,_fqr49,_fqr50,_fqr29,_fqr21,_fqr253],[40,990960,2849527,61801080,52668300,8521175,8728400,19418180,38124840,19418180,11491364,369160,62140576]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr219,_fqr1,_fqr216,_fqr48,_fqr49,_fqr50,_fqr21,_fqr254,_fqr35],[8,198192,12360216,10533660,1704235,14726388,1745680,3883636,7624968,3883636,73832,3934436,31070288]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr14,_fqr15,_fqr219,_fqr216,_fqr48,_fqr49,_fqr50,_fqr21,_fqr255,_fqr253],[20,495480,5745682,30900540,26334150,2824167,4364200,9709090,19062420,9709090,184580,11444736,31070288]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr14,_fqr15,_fqr219,_fqr216,_fqr133,_fqr55,_fqr49,_fqr21,_fqr134],[16,396384,1613340,12098720,12621712,5326604,4946953,3491360,7973444,15534544,15249936,147664,15946888]⟩,⟨[_fqr203,_fqr11,_fqr197,_fqr14,_fqr15,_fqr205,_fqr187,_fqr48,_fqr49,_fqr50,_fqr29,_fqr21,_fqr253],[20,495480,5685351,30900540,26334150,4364200,17042350,9709090,19062420,9709090,5745682,184580,31070288]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr15,_fqr272,_fqr205,_fqr187,_fqr55,_fqr49,_fqr21,_fqr80],[20,495480,169748,1721943,30900540,16625060,3963408,4364200,26751440,19418180,19062420,184580,339496]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr60,_fqr216,_fqr18,_fqr19,_fqr116,_fqr34,_fqr21,_fqr291,_fqr292],[1,24774,5331404,1545027,2522772,218210,970909,953121,3993832,9105049,9229,6656260,7987664]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr59,_fqr60,_fqr272,_fqr216,_fqr18,_fqr19,_fqr50,_fqr21,_fqr294,_fqr254],[1,24774,1545027,1544967,1197916,1337648,218210,970909,953121,1337572,9229,2675144,4019340]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr0,_fqr205,_fqr18,_fqr46,_fqr49,_fqr21,_fqr80],[1,24774,9105049,1337572,1545027,6516604,4946953,218210,970909,6656260,953121,9229,18210098]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr0,_fqr205,_fqr55,_fqr49,_fqr21,_fqr80],[20,495480,169748,4010036,30900540,16625060,5685351,7973444,4364200,19418180,19062420,184580,339496]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr216,_fqr18,_fqr19,_fqr46,_fqr21,_fqr311,_fqr80],[1,24774,9105049,1337572,1545027,6516604,218210,970909,953121,6656260,9229,3993832,18210098]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr55,_fqr21,_fqr142,_fqr80],[20,495480,169748,4010036,30900540,16625060,5685351,4364200,19062420,19418180,184580,11088976,339496]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr15,_fqr27,_fqr216,_fqr18,_fqr115,_fqr49,_fqr116,_fqr21,_fqr321],[1,24774,6284525,1545027,9799492,35368153,218210,970909,9893906,953121,4946953,9229,1664065]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr355,_fqr17,_fqr49,_fqr20,_fqr29,_fqr21,_fqr22,_fqr356],[8,198192,6816940,12360216,7785704,4207471,7767272,7624968,3883636,11237863,73832,15534544,7724835]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr197,_fqr13,_fqr60,_fqr48,_fqr49,_fqr50,_fqr29,_fqr21,_fqr47,_fqr84],[5,123870,13676317,995279,7725135,19365300,6687860,4765605,6687860,584303,46145,27352634,8521175]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr14,_fqr60,_fqr355,_fqr77,_fqr50,_fqr21,_fqr373,_fqr80,_fqr76,_fqr148],[1,24774,60,1544967,2196355,332813,1004835,1337572,9229,970909,2675144,2009670,1957956]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr197,_fqr13,_fqr355,_fqr72,_fqr52,_fqr49,_fqr50,_fqr21,_fqr374,_fqr148],[32,792768,27267760,6264257,49440864,6724428,15704292,15534544,19251480,15534544,295328,31408584,11248392]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr197,_fqr13,_fqr355,_fqr72,_fqr53,_fqr49,_fqr21,_fqr374,_fqr375],[32,792768,42802304,7335795,49440864,5405612,76853356,31069088,30499872,295328,153706712,989112]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr197,_fqr13,_fqr355,_fqr72,_fqr54,_fqr49,_fqr21,_fqr374,_fqr375],[32,792768,42802304,7335795,49440864,5405612,45784268,31069088,30499872,295328,91568536,989112]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr60,_fqr355,_fqr77,_fqr133,_fqr55,_fqr21,_fqr134,_fqr76,_fqr148],[32,792768,42802304,49440864,53745495,9105049,9436987,169748,31069088,295328,339496,18873974,39936859]⟩,⟨[_fqr354,_fqr11,_fqr122,_fqr13,_fqr60,_fqr18,_fqr19,_fqr50,_fqr21,_fqr285,_fqr222,_fqr98,_fqr80],[1,24774,3344120,1545027,1197916,970909,953121,1337572,9229,662428,2882615,6688240,2675144]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr8,_fqr114,_fqr401,_fqr18,_fqr59,_fqr50,_fqr21,_fqr402,_fqr47,_fqr258],[4,99096,6180108,4632373,3812484,1256905,3883636,8065316,322668,36916,645336,7624968,210401]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr114,_fqr401,_fqr18,_fqr19,_fqr28,_fqr50,_fqr21,_fqr402,_fqr47,_fqr258],[480,11891520,741612960,22593060,129083349,466036320,434905020,248287324,125701164,4429920,251402328,45186120,152555704]⟩,⟨[_fqr354,_fqr11,_fqr122,_fqr13,_fqr8,_fqr118,_fqr401,_fqr18,_fqr46,_fqr21,_fqr98,_fqr406,_fqr80],[8,198192,6239604,12360216,2533088,7624968,2675144,7767272,9284736,73832,12479208,788857,15249936]⟩,⟨[_fqr354,_fqr11,_fqr408,_fqr25,_fqr13,_fqr8,_fqr118,_fqr401,_fqr18,_fqr21,_fqr407,_fqr76,_fqr80],[4,99096,6179868,1537500,6180108,4371412,3812484,953197,3883636,36916,378055,12359736,7624968]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr15,_fqr114,_fqr401,_fqr18,_fqr48,_fqr50,_fqr21,_fqr142,_fqr47,_fqr285],[64,1585536,98881728,29054768,60999744,13676317,339496,30899340,30899340,590656,18420132,121999488,18135124]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr114,_fqr401,_fqr18,_fqr19,_fqr52,_fqr50,_fqr21,_fqr47,_fqr285,_fqr258],[320,7927680,494408640,49828352,72013431,30752248,255170368,139969316,139969316,2953280,99656704,105203004,110914548]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr114,_fqr401,_fqr18,_fqr53,_fqr50,_fqr21,_fqr402,_fqr47],[368,9116832,15078460,568569936,260032940,350748528,114881337,240662948,116631564,17622688,3396272,35245376,701497056]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr114,_fqr401,_fqr18,_fqr19,_fqr54,_fqr50,_fqr21,_fqr402,_fqr47,_fqr258],[92,2279208,142142484,35366252,26292771,27251797,52320880,62071831,17885540,849068,35771080,70732504,12687355]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr14,_fqr15,_fqr401,_fqr18,_fqr414,_fqr19,_fqr20,_fqr21,_fqr285,_fqr165],[8,198192,10700448,1659768,1557136,1839209,7767272,6687480,7624968,3343740,73832,1955684,13374960]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr355,_fqr409,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr80,_fqr87],[16,396384,20712261,24720432,3780041,1544967,10647584,4886960,15249936,5323792,147664,21295168,19064320]⟩]
private theorem _fqk15:FQ.allOk 12 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr15,_fqr409,_fqr17,_fqr19,_fqr20,_fqr21,_fqr80,_fqr421,_fqr285],[34,842316,41154980,52530918,23940134,4060995,33010906,32406114,16505453,313786,66021812,31117605,22795067]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr15,_fqr18,_fqr414,_fqr19,_fqr57,_fqr34,_fqr21,_fqr422,_fqr423],[1,24774,5331404,1545027,2522772,970909,6656260,953121,3993832,9105049,9229,13312520,14643924]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr15,_fqr355,_fqr409,_fqr17,_fqr18,_fqr19,_fqr20,_fqr21,_fqr165],[16,396384,20712261,24720432,19064320,3780041,1544967,10647584,4886960,15249936,5323792,147664,21295168]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr15,_fqr410,_fqr17,_fqr19,_fqr20,_fqr34,_fqr21,_fqr80,_fqr285],[2,49548,1704235,3090054,2310032,323687,1941818,1906242,970909,7268050,18458,3883636,1367756]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr355,_fqr114,_fqr27,_fqr401,_fqr48,_fqr50,_fqr21,_fqr142,_fqr47],[40,990960,61801080,27132181,2849527,38124840,339496,8521175,19418180,19418180,369160,14340891,76249680]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr8,_fqr355,_fqr114,_fqr27,_fqr401,_fqr52,_fqr50,_fqr21,_fqr142,_fqr47],[40,990960,61801080,19471451,6733163,38124840,31408584,8521175,19418180,19418180,369160,6573619,76249680]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr60,_fqr114,_fqr27,_fqr401,_fqr19,_fqr53,_fqr21,_fqr47],[20,495480,4010036,30900540,13301836,11088976,77842468,5685351,7973444,19418180,184580,22177952]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr114,_fqr27,_fqr401,_fqr54,_fqr21,_fqr142,_fqr47],[1,24774,6320,1545027,499999,953121,2338669,332813,970909,9229,378055,1906242]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr197,_fqr60,_fqr428,_fqr48,_fqr49,_fqr50,_fqr21,_fqr47,_fqr95],[20,495480,169748,5745682,2861184,26334150,2824167,9709090,19062420,9709090,184580,339496,30900540]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr197,_fqr13,_fqr8,_fqr428,_fqr19,_fqr52,_fqr49,_fqr50,_fqr21,_fqr47],[40,990960,31408584,6733163,61801080,5586240,8521175,159544,19418180,37965296,19418180,369160,62817168]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr13,_fqr60,_fqr428,_fqr19,_fqr53,_fqr49,_fqr21,_fqr47],[20,495480,77842468,4010036,30900540,36043240,5685351,7973444,19418180,11088976,184580,155684936]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr197,_fqr13,_fqr60,_fqr428,_fqr54,_fqr49,_fqr21,_fqr47],[4,99096,9354676,1537500,378055,6180108,3325012,953197,3883636,3812484,36916,18709352]⟩]
private theorem _fqk16:FQ.allOk 12 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr71,_fqr11,_fqr13,_fqr8,_fqr59,_fqr72,_fqr73,_fqr49,_fqr50,_fqr21,_fqr22,_fqr74,_fqr75,_fqr76],[3,74322,4635081,7860097,22961053,11453845,2912727,2859363,4012716,27687,5112705,5825454,6284525,22907690]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr27,_fqr114,_fqr73,_fqr115,_fqr116,_fqr21,_fqr74,_fqr105,_fqr47],[1,24774,6284525,1545027,10770401,39251789,953121,970909,10864815,4946953,9229,1941818,1664065,1906242]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr15,_fqr27,_fqr114,_fqr73,_fqr117,_fqr116,_fqr21,_fqr74,_fqr105,_fqr47],[4,99096,25138100,6180108,32216789,70088636,3812484,3883636,43459260,19787812,36916,7767272,17521075,7624968]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr118,_fqr18,_fqr46,_fqr119,_fqr21,_fqr120,_fqr47,_fqr80],[1,24774,48680673,6284525,1545027,11463557,953121,970909,6656260,4946953,9229,9893906,97361346,1906242]⟩,⟨[_fqr71,_fqr11,_fqr122,_fqr13,_fqr14,_fqr15,_fqr113,_fqr118,_fqr123,_fqr124,_fqr125,_fqr21,_fqr98,_fqr80],[8,198192,11398108,7868872,4491344,10533660,1704235,14482484,6857516,3883636,3883636,73832,22796216,28964968]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr113,_fqr118,_fqr19,_fqr131,_fqr21,_fqr47,_fqr80],[20,495480,77842468,4010036,30900540,36043240,5685351,11088976,7973444,19418180,184580,155684936,22177952]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr113,_fqr118,_fqr132,_fqr21,_fqr47,_fqr105,_fqr80],[16,396384,34394264,1613340,24720432,18970873,4946953,15249936,15534544,147664,68788528,1890275,30499872]⟩,⟨[_fqr71,_fqr11,_fqr122,_fqr12,_fqr13,_fqr14,_fqr15,_fqr118,_fqr135,_fqr55,_fqr21,_fqr74,_fqr98,_fqr80],[1,24774,4946953,1337572,756170,788857,1569651,953121,738398,970909,9229,1476796,9893906,1906242]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr15,_fqr136,_fqr73,_fqr18,_fqr19,_fqr50,_fqr21,_fqr74,_fqr47],[1,24774,3780041,2003274,1545027,193081,332813,665474,305435,953121,332737,9229,1330948,7560082]⟩,⟨[_fqr71,_fqr11,_fqr44,_fqr12,_fqr13,_fqr32,_fqr137,_fqr73,_fqr18,_fqr49,_fqr50,_fqr21,_fqr74,_fqr47],[1,24774,9105049,1292330,1545027,94414,332813,90484,880425,953121,45242,9229,180968,18210098]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr59,_fqr60,_fqr114,_fqr73,_fqr50,_fqr21,_fqr164,_fqr150,_fqr149,_fqr165,_fqr130],[1,24774,1545027,4207471,1197916,1324856,970909,1337572,9229,371735,6656260,2649712,1704235,1941818]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr14,_fqr32,_fqr113,_fqr114,_fqr73,_fqr18,_fqr123,_fqr50,_fqr21,_fqr149,_fqr130],[1,24774,60,1544967,133336,332813,1324856,12640,958269,371735,6320,9229,2649712,25280]⟩,⟨[_fqr71,_fqr11,_fqr12,_fqr13,_fqr27,_fqr137,_fqr114,_fqr73,_fqr18,_fqr19,_fqr50,_fqr21,_fqr149,_fqr130],[1,24774,1197916,1545027,9105049,332813,858707,279312,691597,94414,139656,9229,1717414,558624]⟩,⟨[_fqr71,_fqr11,_fqr13,_fqr14,_fqr8,_fqr173,_fqr114,_fqr73,_fqr18,_fqr123,_fqr50,_fqr21,_fqr174,_fqr175],[1,24774,60,1544967,133336,332813,1324856,12640,958269,371735,6320,9229,25280,2649712]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr15,_fqr0,_fqr205,_fqr18,_fqr206,_fqr49,_fqr125,_fqr21,_fqr80],[5,123870,13676317,995279,7725135,19365300,19479277,1091050,4854545,13375720,4765605,6687860,46145,27352634]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr1,_fqr216,_fqr131,_fqr49,_fqr21,_fqr35,_fqr80],[1,24774,1617983,1337572,1545027,1802162,738398,218210,970909,953121,9229,5685351,3235966]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr32,_fqr216,_fqr133,_fqr124,_fqr49,_fqr125,_fqr21,_fqr130,_fqr255,_fqr134,_fqr256],[6,148644,9270162,1156559,1309260,14169509,2912727,5718726,8025432,55374,10225410,9656323,28339018,13350128]⟩,⟨[_fqr203,_fqr11,_fqr197,_fqr13,_fqr32,_fqr219,_fqr216,_fqr133,_fqr257,_fqr49,_fqr125,_fqr21,_fqr258,_fqr134],[24,594576,4047875,37080648,5835023,5112705,5237040,9454484,11650908,22874904,11650908,221496,2323735,18908968]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr133,_fqr131,_fqr49,_fqr21,_fqr258,_fqr134],[16,396384,1613340,24720432,14671590,4946953,3491360,32731676,15534544,15249936,147664,6189558,65463352]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr133,_fqr132,_fqr49,_fqr21,_fqr258,_fqr134],[16,396384,1613340,24720432,14671590,4946953,3491360,17197132,15534544,15249936,147664,6189558,34394264]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr32,_fqr271,_fqr27,_fqr216,_fqr73,_fqr18,_fqr49,_fqr50,_fqr21,_fqr74],[1,24774,1292330,1545027,94414,332813,9105049,218210,90484,880425,953121,45242,9229,180968]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr59,_fqr60,_fqr272,_fqr0,_fqr205,_fqr73,_fqr49,_fqr50,_fqr21,_fqr74],[2,49548,1704235,3090054,3089934,691597,665626,2211677,436420,1941818,1906242,970909,18458,3883636]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr32,_fqr0,_fqr205,_fqr187,_fqr257,_fqr49,_fqr125,_fqr21,_fqr80],[20,495480,15704292,7627169,30900540,2793120,79772,4364200,17042350,9709090,19062420,9709090,184580,31408584]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr15,_fqr272,_fqr205,_fqr187,_fqr131,_fqr49,_fqr21,_fqr80],[20,495480,77842468,1721943,30900540,36043240,3963408,4364200,26751440,19418180,19062420,184580,155684936]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr15,_fqr205,_fqr187,_fqr132,_fqr49,_fqr29,_fqr21,_fqr80],[1,24774,2338669,332813,1545027,831253,218210,1337572,970909,953121,384375,9229,4677338]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr59,_fqr60,_fqr216,_fqr73,_fqr49,_fqr50,_fqr21,_fqr74,_fqr285,_fqr56],[4,99096,3408470,6180108,11934474,1383194,872840,3883636,3812484,1941818,36916,7767272,2447705,14386515]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr13,_fqr59,_fqr60,_fqr272,_fqr216,_fqr73,_fqr19,_fqr50,_fqr21,_fqr130,_fqr293],[1,24774,1004835,1545027,1544967,193081,332813,218210,970909,953121,332737,9229,1941818,305435]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr0,_fqr205,_fqr18,_fqr206,_fqr49,_fqr125,_fqr21,_fqr285,_fqr80],[5,123870,13676317,7725135,19365300,19479277,1091050,4854545,13375720,4765605,6687860,46145,3981116,27352634]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr0,_fqr205,_fqr298,_fqr124,_fqr49,_fqr125,_fqr21,_fqr130,_fqr134,_fqr285],[2,49548,3090054,2395757,1668766,436420,1941893,970909,1906242,2675144,18458,5350363,3883786,2662519]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr219,_fqr0,_fqr205,_fqr257,_fqr49,_fqr125,_fqr21,_fqr285,_fqr299,_fqr80],[40,990960,28429256,61801080,8521175,4628536,8728400,19418180,38124840,19418180,369160,25442988,1862080,56858512]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr0,_fqr205,_fqr131,_fqr49,_fqr21,_fqr80],[20,495480,77842468,4010036,30900540,36043240,5685351,7973444,4364200,19418180,19062420,184580,155684936]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr205,_fqr132,_fqr49,_fqr29,_fqr21,_fqr80],[1,24774,2338669,6320,1545027,831253,332813,218210,970909,953121,378055,9229,4677338]⟩]
private theorem _fqk17:FQ.allOk 13 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr216,_fqr133,_fqr19,_fqr206,_fqr124,_fqr49,_fqr125,_fqr21,_fqr134,_fqr285],[2,49548,3090054,2395757,436420,5350363,1668766,3408470,970909,237476,2675144,18458,10700726,2662519]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr32,_fqr219,_fqr1,_fqr216,_fqr133,_fqr257,_fqr49,_fqr125,_fqr21,_fqr134,_fqr285],[8,198192,12360216,5043321,1704235,2323735,1745680,3926073,3883636,7624968,3883636,73832,7852146,6171745]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr219,_fqr1,_fqr216,_fqr133,_fqr131,_fqr49,_fqr21,_fqr134,_fqr285,_fqr299],[32,792768,49440864,10700576,25234065,6982720,72799147,31069088,30499872,295328,145598294,4109115,5043321]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr219,_fqr1,_fqr216,_fqr133,_fqr132,_fqr49,_fqr21,_fqr134,_fqr285,_fqr299],[32,792768,49440864,10700576,25234065,6982720,41730059,31069088,30499872,295328,83460118,4109115,5043321]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr219,_fqr216,_fqr133,_fqr19,_fqr206,_fqr55,_fqr125,_fqr21,_fqr134,_fqr285],[16,396384,24720432,8465052,2675251,3491360,36935440,15249936,21400296,15534544,10700148,147664,73870880,10599148]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr216,_fqr135,_fqr18,_fqr19,_fqr21,_fqr217,_fqr74,_fqr80],[3,74322,27315147,4012716,4635081,19549812,654630,19968780,2912727,2859363,27687,3993832,39937560,54630294]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr124,_fqr125,_fqr21,_fqr142,_fqr285,_fqr80],[40,990960,339496,61801080,52668300,8521175,8728400,38124840,19418180,19418180,369160,49616204,11398108,678992]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr32,_fqr219,_fqr216,_fqr19,_fqr257,_fqr125,_fqr21,_fqr142,_fqr285,_fqr80],[40,990960,31408584,61801080,5586240,8521175,8728400,38124840,19418180,19418180,369160,37965296,26932652,62817168]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr131,_fqr21,_fqr142,_fqr80],[20,495480,77842468,4010036,30900540,36043240,5685351,4364200,19062420,19418180,184580,11088976,155684936]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr132,_fqr21,_fqr142,_fqr80],[1,24774,2338669,6320,1545027,831253,332813,218210,953121,970909,9229,1331176,4677338]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr219,_fqr1,_fqr216,_fqr330,_fqr48,_fqr49,_fqr50,_fqr21,_fqr261,_fqr253],[20,495480,30900540,20635096,5685351,17143790,4364200,11398108,9709090,19062420,4010036,184580,22796216,31070288]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr131,_fqr21,_fqr321,_fqr80],[4,99096,14459596,1356456,6180108,9287831,998458,872840,3812484,3883636,36916,693061,28919192]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr132,_fqr21,_fqr321,_fqr80],[2,49548,3346162,678228,3090054,4158461,499229,436420,1906242,1941818,18458,831985,6692324]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr216,_fqr133,_fqr19,_fqr124,_fqr49,_fqr125,_fqr21,_fqr174,_fqr134,_fqr285],[2,49548,3090054,2395757,436420,1941893,1668766,970909,237476,2675144,18458,3408470,3883786,2662519]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr219,_fqr216,_fqr19,_fqr257,_fqr49,_fqr125,_fqr21,_fqr174,_fqr285,_fqr80],[40,990960,31408584,61801080,7124615,8728400,11332024,19418180,26792816,25004420,369160,11172480,32518892,62817168]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr131,_fqr49,_fqr125,_fqr21,_fqr174,_fqr80],[20,495480,77842468,30900540,40053276,5685351,4364200,11983480,19418180,7078940,4010036,184580,8020072,155684936]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr219,_fqr216,_fqr132,_fqr49,_fqr125,_fqr21,_fqr174,_fqr285,_fqr80],[8,198192,18709352,12360216,8187524,2290769,1745680,7767272,7624968,1537500,73832,3075000,1486940,37418704]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr219,_fqr216,_fqr19,_fqr55,_fqr125,_fqr21,_fqr174,_fqr285,_fqr80],[40,990960,339496,61801080,48349132,9600967,8728400,38124840,38836360,15099012,369160,30198024,7078940,678992]⟩,⟨[_fqr354,_fqr11,_fqr122,_fqr25,_fqr13,_fqr15,_fqr59,_fqr73,_fqr49,_fqr50,_fqr21,_fqr74,_fqr98,_fqr363],[3,74322,17521075,1332500,4635081,2261248,17517823,2912727,2859363,2680216,27687,5825454,35042150,2447705]⟩,⟨[_fqr354,_fqr11,_fqr13,_fqr60,_fqr77,_fqr73,_fqr50,_fqr21,_fqr74,_fqr375,_fqr76,_fqr363,_fqr148,_fqr46],[8,198192,12360216,46911419,42651232,7767272,10700576,73832,15534544,2288109,85302464,13633880,50276200,30463764]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr114,_fqr18,_fqr395,_fqr116,_fqr21,_fqr396,_fqr47,_fqr285,_fqr258,_fqr335],[52,1288248,151754171,80341404,49562292,50487268,92584835,82200427,479908,71816019,99124584,58347043,36743785,185169670]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr8,_fqr114,_fqr409,_fqr18,_fqr395,_fqr116,_fqr21,_fqr402,_fqr47,_fqr335],[92,2279208,247172980,142142484,65008235,87687132,33100332,89323628,126645519,24815360,849068,77014799,175374264,253291038]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr114,_fqr410,_fqr18,_fqr395,_fqr19,_fqr50,_fqr21,_fqr411,_fqr47,_fqr335],[200,4954800,70790405,309005400,49301950,69652823,194181800,61804460,141322250,196723995,1845800,455252450,98603900,123608920]⟩,⟨[_fqr354,_fqr11,_fqr25,_fqr13,_fqr114,_fqr18,_fqr412,_fqr19,_fqr116,_fqr21,_fqr292,_fqr47,_fqr413,_fqr174],[4,99096,22311655,6180108,986039,3883636,26625040,2826445,16961367,36916,69652823,1972078,9105049,53250080]⟩,⟨[_fqr354,_fqr11,_fqr122,_fqr197,_fqr13,_fqr59,_fqr428,_fqr73,_fqr49,_fqr50,_fqr21,_fqr74,_fqr98,_fqr430],[8,198192,25562620,371735,12360216,44715888,1012638,7767272,7624968,6650024,73832,15534544,51125240,5532776]⟩,⟨[_fqr354,_fqr11,_fqr44,_fqr25,_fqr13,_fqr60,_fqr428,_fqr78,_fqr19,_fqr124,_fqr125,_fqr21,_fqr47,_fqr436],[16,396384,48947248,1542188,24720432,51574476,3022923,30507156,15249936,7767272,7767272,147664,97894496,61014312]⟩]
private theorem _fqk18:FQ.allOk 13 _fqc18=true:=by decide +kernel
@[reducible] private noncomputable def _fqc19:List FQ.C:=[⟨[_fqr71,_fqr11,_fqr44,_fqr126,_fqr13,_fqr113,_fqr69,_fqr127,_fqr128,_fqr129,_fqr21,_fqr47,_fqr22,_fqr105,_fqr130],[8,198192,4760144,2314268,12360216,1704235,1156436,7624968,3883636,3883636,73832,9520288,4628536,372416,15249936]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr15,_fqr219,_fqr216,_fqr127,_fqr226,_fqr129,_fqr21,_fqr130,_fqr80,_fqr142],[40,990960,339496,2849527,61801080,52668300,8521175,8728400,38124840,19418180,19418180,369160,76249680,678992,11491364]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr32,_fqr219,_fqr216,_fqr127,_fqr19,_fqr128,_fqr129,_fqr21,_fqr130,_fqr80],[40,990960,31408584,6733163,61801080,5586240,8521175,8728400,37965296,159544,19418180,19418180,369160,75930592,62817168]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr127,_fqr19,_fqr227,_fqr21,_fqr130,_fqr80],[20,495480,77842468,4010036,30900540,36043240,5685351,4364200,11088976,7973444,19418180,184580,22177952,155684936]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr127,_fqr228,_fqr21,_fqr130,_fqr80,_fqr142],[1,24774,2338669,6320,1545027,831253,332813,218210,953121,970909,9229,1906242,4677338,378055]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr15,_fqr0,_fqr205,_fqr133,_fqr251,_fqr124,_fqr49,_fqr125,_fqr21,_fqr35,_fqr252,_fqr134],[2,49548,3090054,6603303,551274,436420,1142817,3408470,970909,1906242,2675144,18458,9105049,6816940,2285634]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr216,_fqr259,_fqr260,_fqr18,_fqr19,_fqr21,_fqr80,_fqr261,_fqr252],[1,24774,9105049,1337572,1545027,6516604,218210,3993832,6656260,970909,4946953,9229,18210098,7987664,13312520]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr15,_fqr219,_fqr216,_fqr127,_fqr123,_fqr226,_fqr129,_fqr21,_fqr80,_fqr130],[40,990960,339496,2849527,61801080,52668300,8521175,8728400,49616204,11491364,19418180,19418180,369160,678992,99232408]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr197,_fqr13,_fqr32,_fqr219,_fqr216,_fqr127,_fqr19,_fqr128,_fqr129,_fqr21,_fqr80,_fqr130],[40,990960,31408584,6733163,61801080,5586240,8521175,8728400,37965296,159544,19418180,19418180,369160,62817168,75930592]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr127,_fqr19,_fqr227,_fqr21,_fqr80,_fqr130],[20,495480,77842468,4010036,30900540,36043240,5685351,4364200,11088976,7973444,19418180,184580,155684936,22177952]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr219,_fqr216,_fqr127,_fqr123,_fqr228,_fqr21,_fqr80,_fqr130],[1,24774,2338669,6320,1545027,831253,332813,218210,1331176,378055,970909,9229,4677338,2662352]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr0,_fqr205,_fqr251,_fqr124,_fqr49,_fqr125,_fqr21,_fqr252,_fqr285,_fqr80],[10,247740,27352634,15450270,38730600,24394919,2182100,17042350,4854545,9531210,13375720,92290,34084700,7962232,54705268]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr14,_fqr15,_fqr216,_fqr19,_fqr328,_fqr298,_fqr124,_fqr119,_fqr21,_fqr321,_fqr329,_fqr256],[4,99096,15500162,6180108,8215909,872840,3812484,16122256,8061128,1941818,10149874,36916,7700633,32244512,19004760]⟩,⟨[_fqr203,_fqr11,_fqr13,_fqr14,_fqr15,_fqr219,_fqr216,_fqr19,_fqr328,_fqr298,_fqr257,_fqr125,_fqr21,_fqr321,_fqr329],[30,743220,33791536,12559274,39969317,7997106,6546300,28593630,8566532,4283266,14563635,8138736,276870,18289054,17133064]⟩,⟨[_fqr203,_fqr11,_fqr25,_fqr14,_fqr15,_fqr219,_fqr216,_fqr19,_fqr328,_fqr298,_fqr55,_fqr119,_fqr21,_fqr321,_fqr329],[44,1090056,53209716,67981188,52426550,9068603,9601240,41937324,40841280,20420640,42719996,30630960,406076,22301006,81682560]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr219,_fqr216,_fqr339,_fqr18,_fqr19,_fqr46,_fqr125,_fqr21,_fqr340,_fqr80],[5,123870,2874013,7725135,7282456,1332851,1091050,2712912,2141633,4765605,6624280,1356456,46145,5425824,5748026]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr13,_fqr15,_fqr219,_fqr216,_fqr135,_fqr19,_fqr226,_fqr129,_fqr21,_fqr341,_fqr74,_fqr80],[40,990960,116199368,61801080,128165096,7750081,8728400,72412420,38124840,19418180,22502556,369160,6168752,144824840,232398736]⟩,⟨[_fqr354,_fqr11,_fqr408,_fqr126,_fqr197,_fqr13,_fqr60,_fqr428,_fqr339,_fqr49,_fqr125,_fqr21,_fqr252,_fqr22,_fqr76],[8,198192,17052008,11730680,371735,12360216,2766388,1704235,7767272,7624968,3883636,73832,15534544,23461360,34104016]⟩]
private theorem _fqk19:FQ.allOk 14 _fqc19=true:=by decide +kernel
@[reducible] private noncomputable def _fqc20:List FQ.C:=[⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr216,_fqr18,_fqr19,_fqr324,_fqr325,_fqr46,_fqr326,_fqr21,_fqr80,_fqr327],[3,74322,27315147,15994212,4635081,7568316,654630,2912727,2859363,15975328,7987664,27956444,11981496,27687,54630294,31950656]⟩,⟨[_fqr203,_fqr11,_fqr14,_fqr15,_fqr216,_fqr331,_fqr19,_fqr332,_fqr333,_fqr48,_fqr49,_fqr50,_fqr21,_fqr130,_fqr285,_fqr327],[2,49548,3090054,2395757,436420,9234149,1668766,3883786,1941893,970909,237476,2675144,18458,18468298,2662519,7767572]⟩,⟨[_fqr203,_fqr11,_fqr204,_fqr25,_fqr13,_fqr15,_fqr216,_fqr18,_fqr251,_fqr19,_fqr334,_fqr119,_fqr21,_fqr335,_fqr80,_fqr336],[1,24774,9105049,5331404,1545027,2522772,218210,970909,6656260,953121,13312520,3993832,9229,27956444,18210098,26625040]⟩]
private theorem _fqk20:FQ.allOk 15 _fqc20=true:=by decide +kernel
end _FQCerts


set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowSecond68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))+6494277:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f1 : 0 ≤ (a+y+ρ-2*τ)-a-y-ρ+2*τ ∧ 0 ≤ -((a+y+ρ-2*τ)-a-y-ρ+2*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f11 : 0 ≤ τ-2*(τ/2) ∧ 0 ≤ -(τ-2*(τ/2)) := by clear * - dv;omega
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+12 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f26 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f27 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f28 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f33 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f34 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f35 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f36 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f39 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))+6494277) := by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f22 hh2
   ·rcases lt_or_ge (t/2) (0) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f13 f20.2 f26.2 f6.1 f7 hh3
    ·rcases f23 with f23|f23|f23
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f22 f23
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 0 bad f10 f13 f15 f16 f19.2 f23 f27 f28 f4.2 f6.2 f9 hh3
     ·rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f22 f39
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f39 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f22 f39 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f11.1 f14 f20.2 f39 f7 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 0 f11.1 f13 f19.2 f39 f6.1 f7 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 0 f11.1 f13 f14 f20.2 f39 f6.1 f7 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 0 bad f10 f11.1 f13 f15 f19.2 f23 f28 f39 f4.2 f9 hh2
      ·rcases lt_or_ge (ρ) (1) with ht0|ht0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 1 bad f10 f11.1 f14 f15 f19.2 f23 f39 f5 f6.2 f9 hh2 ht0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 1 bad f10 f13 f14 f16 f19.2 f39 f5 f6.2 f7 f9 ht0
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 2 bad f10 f11.1 f14 f15 f20.2 f23 f39 f4.2 f5 f6.2 f9 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 3 bad f10 f11.1 f13 f15 f19.2 f23 f39 f4.2 f5 f9 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 4 bad f10 f11.1 f13 f14 f15 f19.2 f23 f39 f5 f9 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 2 bad f10 f11.1 f13 f15 f19.2 f23 f39 f4.2 f5 f9 hh2
 ·rcases lt_or_ge (t/2) (0) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f13 f19.1 f26.2 f6.1 f7 hh1
  ·rcases lt_or_ge (t+4*τ-y) (0) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 5 bad f10 f13 f14 f15 f19.2 f27 f5 f6.1 f8 f9 hh1 hh2
   ·rcases f20 with f20|f20
    ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-2) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 6 bad f10 f13 f15 f20.1 f20.2 f22 f27 f4.2 f6.2 f9 hh1 hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 0 bad f10 f13 f15 f19.1 f20.1 f22 f28 f4.2 f9 hh4
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh4
     ·rcases f23 with f23|f23|f23
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f23 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 0 bad f10 f13 f15 f16 f19.2 f23 f27 f28 f4.2 f6.2 f9 hh1
      ·rcases f39 with f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f39 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f39 f6.1 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f20.1 f39 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f11.1 f14 f20.2 f39 f7 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f39 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 0 f11.1 f13 f14 f20.2 f39 f6.1 f7 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 0 bad f10 f11.1 f13 f15 f19.2 f23 f28 f39 f4.2 f9 hh4
       ·rcases lt_or_ge (ρ) (1) with ht0|ht0
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 1 bad f10 f11.1 f14 f15 f19.2 f23 f39 f5 f6.2 f9 hh4 ht0
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 1 bad f10 f13 f14 f16 f19.2 f39 f5 f6.2 f7 f9 ht0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 2 bad f10 f11.1 f14 f15 f20.2 f23 f39 f4.2 f5 f6.2 f9 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 3 bad f10 f11.1 f13 f15 f19.2 f23 f39 f4.2 f5 f9 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 4 bad f10 f11.1 f13 f14 f15 f19.2 f23 f39 f5 f9 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 2 bad f10 f11.1 f13 f15 f19.2 f23 f39 f4.2 f5 f9 hh4

private theorem rowSecond68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))+3136755:=by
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
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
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
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f24 : 0 ≤ (8*a+20*ρ-8*τ)-a+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(12) := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f27 : 0 ≤ (8*a+20*ρ-8*τ)-(-3) ∨ 0 ≤ (-5)-(8*a+20*ρ-8*τ) ∨ 0 ≤ τ-(1) ∨ 0 ≤ (-1)-τ ∨ 0 ≤ a-(8) ∨ 0 ≤ (6)-a ∨ 0 ≤ H-5 := by clear * - first;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f33 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f34 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))+3136755) := by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 1 f13 f19.1 f6.1 f7 hh0
 ·rcases lt_or_ge (t/2) (0) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f32.2 hh0 hh1
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (a/2) (2) with hh3|hh3
    ·rcases f20 with f20|f20
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f26 hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 0 bad f10 f15 f19.1 f20.1 f31.2 f33 f5 f6.2 f9 hh0 hh1 hh5 hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 7 bad f10 f13 f15 f20.2 f3.1 f31.1 f34 f4.2 f8 f9 hh3 hh6
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh5
      ·rcases f21 with f21|f21|f21|f21
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
       ·rcases lt_or_ge (ρ/2) (0) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 1 f11.1 f12.2 f26 f3.1 f4.2 hh3 hh5 hh7
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (9) with hh8|hh8
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f11.1 f20.2 f26 hh5 hh8 hh9
          ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f45
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f45 hh0
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f20.1 f45 f7 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 f20.2 f45 f7 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f19.2 f20.1 f45 hh0
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 1 f11.1 f45 f7 hh0 hh5 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 8 bad f10 f13 f15 f19.2 f33 f45 f5 f6.2 f9 hh1 hh8 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 3 bad f10 f13 f16 f19.2 f26 f45 f5 f6.2 f7 f9 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 4 bad f10 f13 f16 f26 f45 f5 f6.2 f7 f9 hh0 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 9 bad f10 f11.1 f13 f15 f19.2 f45 f5 f7 f9 hh5 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 5 bad f10 f13 f15 f19.2 f26 f45 f5 f7 f9 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 1 bad f10 f13 f16 f19.2 f26 f45 f5 f7 f9 hh9
         ·rcases lt_or_ge (a/2) (1) with hh9|hh9
          ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f45
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f45 hh0
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 f19.2 f20.1 f45 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 f45 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 10 bad f10 f13 f15 f19.2 f20.1 f33 f45 f5 f6.1 f9 hh1 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 11 bad f10 f13 f15 f19.2 f20.1 f33 f45 f5 f6.1 f9 hh1 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 12 bad f10 f11.1 f13 f15 f19.2 f3.1 f34 f4.2 f45 f9 hh5 hh9
           ·rcases lt_or_ge ρ (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 4 f19.2 f3.1 f4.2 hh11 hh8 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 6 bad f10 f13 f16 f19.2 f21 f45 f5 f6.2 f9 hh11 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 13 bad f10 f15 f19.2 f21 f26 f3.1 f4.2 f45 f6.2 f9 hh8 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 14 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f45 f5 f9 hh5
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 15 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f45 f9 hh5 hh8
           ·rcases lt_or_ge ρ (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 4 f19.2 f3.1 f4.2 hh11 hh8 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 2 bad f10 f13 f16 f19.2 f21 f45 f5 f9 hh11 hh8
          ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f45
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f45 hh0
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 f19.2 f20.1 f45 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 f45 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 1 bad f10 f13 f15 f19.2 f20.1 f3.2 f33 f45 f6.1 f9 hh1 hh8 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 2 bad f10 f13 f15 f19.2 f20.1 f3.2 f33 f45 f6.1 f9 hh1 hh8 hh9
           ·rcases lt_or_ge (t+4*τ-y) (9) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 3 bad f10 f11.1 f13 f15 f19.2 f3.2 f34 f45 f6.1 f9 hh11 hh5 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 16 bad f10 f13 f16 f19.2 f3.1 f34 f4.2 f45 f6.2 f9 hh11 hh3
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 4 bad f10 f12.1 f15 f16 f19.2 f21 f3.2 f4.1 f45 f6.2 f9 hh7 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 0 bad f10 f11.1 f12.1 f15 f21 f26 f3.2 f45 f6.2 f9 hh5 hh7 hh8 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 5 bad f10 f11.1 f13 f15 f19.2 f21 f3.2 f4.2 f45 f9 hh5 hh9
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 6 bad f10 f11.1 f13 f15 f19.2 f21 f3.2 f45 f9 hh5 hh8 hh9
           ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 17 bad f10 f13 f16 f20.2 f21 f3.2 f31.2 f4.1 f45 f9 hh11 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 7 bad f10 f12.1 f13 f15 f16 f19.2 f3.2 f31.1 f45 f9 hh11 hh7 hh9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 8 bad f10 f11.1 f13 f15 f19.2 f21 f33 f34 f4.2 f6.2 f9 hh1 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 9 bad f10 f11.1 f13 f15 f20.2 f21 f33 f34 f5 f6.2 f9 hh1 hh5
    ·rcases f24 with f24|f24
     ·rcases lt_or_ge t (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 2 f13 f19.1 f3.2 f4.1 f6.1 hh3 hh5
      ·rcases lt_or_ge (t/2) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f32.2 hh5 hh6
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f26 hh7
        ·rcases lt_or_ge (a/2) (4) with hh8|hh8
         ·rcases f20 with f20|f20
          ·rcases lt_or_ge (a%2) (1) with hh11|hh11
           ·rcases lt_or_ge (ρ) (-2) with ht0|ht0
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 5 f3.1 f8 hh11 hh7 hh8 ht0
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 18 bad f10 f15 f20.1 f20.2 f33 f6.2 f9 hh11 hh5 hh6 hh7 ht0
           ·rcases lt_or_ge ρ (-2) with hh12|hh12
            ·rcases f27 with f27|f27|f27|f27|f27|f27|f27
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 6 f27 f3.1 f4.2 f8 hh12 hh8
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 f27 hh7
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f27
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f27 f8
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 f27 f3.1 f4.2 hh8
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 f27 f8 hh12 hh7
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 3 bad f10 f15 f19.1 f20.1 f24 f27 f34 f4.2 f9 hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 10 bad f10 f15 f20.1 f20.2 f3.2 f33 f6.2 f9 hh11 hh12 hh3 hh5 hh6
          ·rcases f21 with f21|f21|f21|f21
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 11 bad f10 f15 f16 f20.2 f21 f3.2 f33 f34 f4.1 f6.2 f9 hh3 hh6
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 19 bad f10 f13 f15 f19.2 f20.1 f21 f33 f34 f4.2 f6.2 f9 hh6
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 12 bad f10 f13 f15 f20.1 f21 f3.2 f33 f34 f4.2 f6.2 f9 hh3 hh6
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 7 f24 f3.2 f4.1 hh8 hh9
          ·rcases lt_or_ge (t/2) (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 2 f13 f19.1 f3.2 f32.2 f4.1 f6.1 hh10 hh8
           ·rcases lt_or_ge ρ (-4) with hh11|hh11
            ·rcases f21 with f21|f21|f21|f21
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 4 bad f10 f13 f15 f19.1 f21 f24 f34 f4.2 f9 hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 5 bad f10 f15 f16 f19.1 f21 f24 f34 f4.2 f9 hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 0 bad f10 f13 f15 f19.1 f21 f24 f34 f4.2 f9 hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 6 bad f10 f13 f15 f19.1 f21 f34 f4.2 f8 f9 hh11
            ·rcases f23 with f23|f23|f23
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 20 bad f10 f13 f15 f23 f33 f34 f4.2 f6.2 f9 hh10 hh11 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 21 bad f10 f13 f15 f16 f19.2 f23 f33 f34 f4.2 f6.2 f9 hh10
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 13 bad f10 f15 f16 f19.1 f23 f3.2 f33 f34 f4.1 f6.2 f9 hh10 hh8
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 7 bad f10 f13 f15 f16 f19.1 f24 f3.2 f34 f4.1 f9 hh3
   ·rcases f20 with f20|f20
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f26.2
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f26.2 hh4
     ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f45 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f20.2 f26.1 f45 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 f14 f26.2 f45 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 4 f14 f20.2 f26.2 f45 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 8 f19.2 f26.1 f26.2 f45 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 3 f14 f20.1 f20.2 f26.1 f45 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 8 bad f10 f11.1 f14 f15 f19.2 f26.1 f34 f4.2 f45 f9 hh4
      ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (6) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 3 f11.1 f14 f20.2 f26.1 f6.1 f7 hh4 hh6
       ·rcases lt_or_ge φ (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 22 bad f10 f11.1 f14 f15 f19.2 f45 f5 f6.2 f9 hh4 hh6 hh7
        ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh8|hh8
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 9 bad f10 f14 f16 f20.2 f26.1 f4.2 f45 f6.2 f9 hh8 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 10 bad f10 f14 f16 f19.2 f26.1 f45 f5 f6.2 f7 f9 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 7 bad f10 f14 f15 f16 f19.2 f26.1 f5 f9 hh7 hh8
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 23 bad f10 f11.1 f14 f15 f20.2 f26.1 f4.2 f45 f5 f6.2 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 24 bad f10 f11.1 f14 f15 f19.2 f26.1 f4.2 f45 f5 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 25 bad f10 f11.1 f14 f15 f19.2 f26.1 f45 f5 f7 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 11 bad f10 f11.1 f14 f15 f19.2 f26.1 f4.2 f45 f5 f9 hh4

private theorem rowSecond68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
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
 have f28 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -τ ∨ 0 ≤ H-a-1 := by clear * - pos d;omega
 have f35 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f36 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f37 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f38 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f39 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f40 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f42 : 0 ≤ (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2) := by omega
 have f43 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f44 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f45 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f46 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f48 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f49 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases lt_or_ge (t/2) (0) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 9 f13 f19.1 f36.2 f6.1 f7 hh0
 ·rcases f22 with f22|f22
  ·rcases f20 with f20|f20
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
   ·rcases f21 with f21|f21|f21|f21
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f21 f22
    ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f22 hh4
     ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f48 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f13 f20.2 f48 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 f14 f22 f48 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 6 f14 f20.2 f22 f48 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f13 f19.2 f22 f48 f6.1 f7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 4 f13 f20.2 f21 f22 f48 f6.1 f7
      ·rcases lt_or_ge (3*a+1) (5) with hh8|hh8
       ·rcases f26 with f26|f26
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 14 bad f10 f11.1 f14 f15 f19.2 f26.1 f26.2 f38 f48 f5 f6.2 f9 hh4
        ·rcases lt_or_ge ρ (1) with hh11|hh11
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 7 f11.1 f14 hh11 hh4 hh8
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f49 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 8 f13 f20.2 f26.1 f49 f6.1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 f22 f26.1 f49 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 f20.2 f26.1 f49 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 11 f13 f19.2 f22 f26.1 f49 f6.1
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 5 f13 f22 f26.1 f48 f49 f6.1 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 26 bad f10 f11.1 f13 f15 f19.2 f27 f38 f4.2 f49 f9 hh4 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 27 bad f10 f13 f16 f19.2 f26.1 f26.2.2 f48 f49 f5 f6.2 f9 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 28 bad f10 f15 f16 f21 f26.1 f26.2.2 f48 f49 f5 f6.2 f9 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 15 bad f10 f11.1 f13 f15 f19.2 f26.1 f26.2.2 f49 f5 f9 hh11 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 29 bad f10 f13 f15 f19.2 f21 f26.1 f26.2.2 f49 f5 f9 hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 30 bad f10 f13 f16 f19.2 f26.1 f26.2.2 f48 f49 f5 f6.2 f9 hh11
       ·rcases lt_or_ge a (2) with hh9|hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 hh8 hh9
        ·rcases lt_or_ge (a/2) (1) with hh12|hh12
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 14 f3.1 f4.2 hh12 hh9
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f49 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 9 f13 f20.2 f49 f6.1 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 15 f14 f22 f49 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 10 f14 f20.2 f22 f49 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 12 f13 f19.2 f22 f49 f6.1 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 6 f13 f20.2 f21 f22 f49 f6.1 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 31 bad f10 f13 f15 f16 f19.2 f21 f27 f3.2 f38 f49 f9 hh12
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 1 bad f10 f11.1 f14 f15 f19.2 f21 f27 f3.2 f49 f6.2 f9 hh12 hh4 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 2 bad f10 f11.1 f14 f15 f20.2 f21 f27 f3.2 f4.2 f49 f6.2 f9 hh12 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 3 bad f10 f11.1 f13 f15 f19.2 f21 f27 f3.2 f4.2 f49 f9 hh12 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 4 bad f10 f11.1 f13 f15 f19.2 f21 f27 f3.2 f49 f9 hh12 hh4 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 0 bad f10 f13 f15 f19.2 f21 f27 f3.2 f38 f4.2 f49 f9 hh12
      ·rcases lt_or_ge (a/2) (1) with hh6|hh6
       ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (8) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 13 f11.1 f14 f20.2 f7 hh4 hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh8|hh8
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 14 f20.2 f35.2 f49 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f13 f20.2 f49 f6.1 f7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 15 f35.2 f49 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 16 f49 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 4 f13 f35.2 f49 f6.1 f7 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 5 f13 f35.2 f49 f6.1 f7 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 16 f35.2 f49 hh8
          ·rcases lt_or_ge t (1) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 11 f13 f20.2 f6.1 f7 hh10
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh11|hh11
            ·rcases lt_or_ge ρ (1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 6 f14 f20.2 f3.1 f35.2 f4.2 hh12 hh6 hh8
             ·rcases f26 with f26|f26
              ·rcases lt_or_ge τ (3) with hh14|hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 7 f20.2 f48 hh10 hh14 hh15 hh7
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 5 bad f10 f15 f19.2 f26.1 f26.2 f35.2 f39.1 f49 f5 f6.2 f9 hh12 hh15 hh8
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 1 bad f10 f14 f16 f19.2 f21 f26.2 f49 f5 f6.2 f7 f9 hh14
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 2 bad f10 f16 f19.2 f21 f26.1 f26.2.2 f49 f5 f6.2 f9 hh11 hh12
            ·rcases lt_or_ge (τ) (3) with ht0|ht0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 16 bad f10 f16 f20.2 f27 f35.2 f49 f5 f6.2 f9 hh10 hh11 hh8 ht0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 3 bad f10 f13 f16 f19.2 f21 f27 f49 f5 f6.2 f9 hh11 ht0
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 17 bad f10 f14 f15 f20.2 f21 f27 f35.2 f49 f5 f6.2 f9 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 18 bad f10 f13 f15 f19.2 f21 f27 f35.2 f49 f5 f9 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 19 bad f10 f13 f15 f19.2 f21 f27 f35.2 f49 f5 f9 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 4 bad f10 f13 f15 f16 f19.2 f21 f27 f35.2 f49 f5 f9 hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 6 bad f10 f11.1 f13 f15 f19.2 f27 f3.1 f35.1 f38 f4.2 f9 hh4 hh6 hh8
       ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f49 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 8 f13 f20.2 f3.2 f4.1 f49 f6.1 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 17 f14 f22 f3.2 f4.1 f49 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 6 f14 f20.2 f22 f49 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 7 f13 f19.2 f22 f3.2 f4.1 f49 f6.1 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 0 f13 f20.1 f20.2 f21 f3.2 f4.1 f49 f6.1 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk14 31 bad f10 f13 f15 f16 f19.2 f21 f27 f3.2 f38 f49 f9 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 7 bad f10 f11.1 f14 f15 f19.2 f21 f27 f3.2 f4.1 f49 f6.2 f9 hh4 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 8 bad f10 f11.1 f14 f15 f20.2 f21 f27 f3.2 f4.2 f49 f6.2 f9 hh4 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 9 bad f10 f11.1 f13 f15 f19.2 f21 f27 f3.2 f4.2 f49 f9 hh4 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 10 bad f10 f11.1 f13 f15 f19.2 f21 f27 f3.2 f4.1 f49 f9 hh4 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 0 bad f10 f13 f15 f19.2 f21 f27 f3.2 f38 f4.2 f49 f9 hh6
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 12 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f4.2 f5 f9
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 20 bad f10 f13 f15 f20.2 f21 f22 f27 f37 f38 f5 f6.2 f9 hh0
  ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh2|hh2
   ·rcases f26 with f26|f26
    ·rcases f20 with f20|f20
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 21 bad f10 f13 f15 f20.1 f20.2 f22 f26.1 f26.2 f37 f5 f6.2 f9 hh0
     ·rcases f28 with f28|f28|f28
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 17 f28 hh2
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f28
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh6
       ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f49
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f20.2 f28 f49 f6.1 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 f14 f20.1 f49 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 12 f14 f20.1 f20.2 f49 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 18 f19.2 f20.1 f28 f49 f6.1 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 9 f14 f20.1 f20.2 f28 f49 f6.1 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 19 f11.1 f19.2 f26.1 f49 hh2 hh6
        ·rcases lt_or_ge (a+y+ρ-2*τ) (-2) with hh9|hh9
         ·rcases lt_or_ge τ (3) with hh10|hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 13 f14 f20.2 f7 hh10 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 5 bad f10 f14 f16 f19.2 f26.2 f28 f49 f5 f6.2 f7 f9 hh10
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 20 f11.1 f19.2 f26.1 hh2 hh6 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 22 bad f10 f11.1 f14 f15 f20.2 f26.1 f26.2 f28 f49 f5 f6.2 f9 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 23 bad f10 f11.1 f14 f15 f19.2 f22 f26.2 f28 f49 f5 f9 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 24 bad f10 f11.1 f14 f15 f19.2 f26.2 f28 f49 f5 f7 f9 hh6
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 6 bad f10 f11.1 f14 f15 f19.2 f22 f26.2 f28 f49 f5 f9 hh6
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 18 f22 f26.1 hh2
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (7) with hh3|hh3
    ·rcases f20 with f20|f20
     ·rcases lt_or_ge ρ (0) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 14 f19.1 f8 hh2 hh3 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 25 bad f10 f13 f15 f20.1 f20.2 f27 f37 f5 f6.2 f9 hh0 hh2 hh5
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 15 f20.1 f20.2 f7 hh2 hh3
    ·rcases f20 with f20|f20
     ·rcases lt_or_ge (a+y+ρ-2*τ) (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 16 f19.1 f20.1 hh3 hh5
      ·rcases lt_or_ge t (2) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 7 bad f10 f13 f15 f20.2 f27 f38 f4.2 f6.1 f8 f9 hh5 hh6
       ·rcases lt_or_ge (t/2) (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f36.2 hh6 hh7
        ·rcases lt_or_ge t (3) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 26 bad f10 f13 f15 f20.1 f20.2 f22 f27 f37 f4.2 f6.2 f9 hh7 hh8
         ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 8 bad f10 f15 f20.1 f20.2 f22 f27 f38 f4.2 f6.2 f9 hh8 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 13 bad f10 f13 f15 f19.1 f20.1 f22 f27 f38 f4.2 f9 hh9
     ·rcases f21 with f21|f21|f21|f21
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh6
       ·rcases f26 with f26|f26
        ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f48
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f13 f20.2 f48 f6.1 f7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 17 f19.2 f20.1 f48 hh3
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 f48 hh3
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f13 f19.2 f20.1 f48 f6.1 f7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 10 f13 f19.2 f20.1 f48 f6.1 f7 hh3
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 27 bad f10 f11.1 f15 f19.2 f26.1 f26.2 f38 f48 f5 f6.2 f9 hh2 hh6
         ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f49
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f13 f20.2 f49 f6.1 f7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 17 f19.2 f20.1 f49 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 f49 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f13 f19.2 f20.1 f49 f6.1 f7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 10 f13 f19.2 f20.1 f49 f6.1 f7 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 9 bad f10 f11.1 f13 f15 f19.2 f26.1 f26.2 f38 f49 f5 f9 hh6
          ·rcases lt_or_ge t (1) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 11 f13 f20.2 f6.1 f7 hh10
           ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (0) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 28 bad f10 f16 f19.2 f26.1 f26.2 f48 f49 f5 f6.2 f9 hh10 hh11 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 11 bad f10 f11.1 f15 f19.2 f26.1 f26.2 f39.1 f49 f5 f6.2 f9 hh11 hh2 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 29 bad f10 f11.1 f15 f21 f26.1 f26.2 f49 f5 f6.2 f9 hh2 hh3 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 30 bad f10 f11.1 f13 f15 f19.2 f21 f26.1 f26.2 f49 f5 f9 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk17 31 bad f10 f11.1 f13 f15 f19.2 f21 f26.2 f49 f5 f7 f9 hh6
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 10 bad f10 f11.1 f13 f15 f19.2 f21 f26.1 f26.2 f49 f5 f9 hh6
        ·rcases f48 with f48|f48|f48|f48|f48|f48|f48|f48
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f48 hh6
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 8 f13 f20.2 f26.1 f48 f6.1
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 20 f20.1 f26.1 f48 hh2
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 f48 hh3
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 11 f13 f19.2 f20.1 f26.1 f48 f6.1
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 11 f13 f20.1 f21 f26.1 f48 f6.1 hh3
         ·rcases lt_or_ge (3*a+1) (5) with hh12|hh12
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh13|hh13
           ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f49
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 8 f13 f20.2 f26.1 f49 f6.1
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 20 f20.1 f26.1 f49 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 f49 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 8 f13 f20.1 f21 f26.1 f35.2 f49 f6.1 hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 11 f13 f20.1 f21 f26.1 f49 f6.1 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 16 f35.2 f49 hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 0 bad f10 f16 f19.2 f27 f35.2 f4.2 f48 f49 f5 f6.2 f9 hh13 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 1 bad f10 f15 f20.2 f21 f26.1 f26.2.2 f35.2 f49 f5 f6.2 f9 hh13 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 2 bad f10 f15 f21 f26.1 f26.2.2 f35.2 f49 f5 f9 hh13 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 3 bad f10 f15 f21 f26.1 f26.2.2 f35.2 f49 f5 f9 hh13 hh2 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 4 bad f10 f16 f19.2 f21 f27 f35.2 f4.2 f48 f49 f6.2 f9 hh13 hh2
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 5 bad f10 f11.1 f13 f15 f19.2 f27 f35.1 f38 f4.2 f9 hh12 hh13 hh6
          ·rcases lt_or_ge a (2) with hh13|hh13
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 hh12 hh13
           ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f49
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 9 f13 f20.2 f49 f6.1 hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 f20.1 f22 f49 hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 f49 hh3
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 12 f13 f19.2 f20.1 f49 f6.1 hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 12 f13 f20.1 f20.2 f21 f49 f6.1 hh13
            ·rcases lt_or_ge a (3) with hh15|hh15
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 11 bad f10 f11.1 f13 f15 f19.2 f27 f38 f4.2 f49 f9 hh15 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 14 bad f10 f13 f15 f16 f20.2 f21 f27 f38 f4.2 f9 hh15
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 6 bad f10 f11.1 f15 f19.2 f21 f27 f4.2 f49 f6.2 f9 hh13 hh2 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 7 bad f10 f11.1 f15 f20.2 f21 f27 f4.2 f49 f6.2 f9 hh13 hh2 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 8 bad f10 f11.1 f13 f15 f19.2 f21 f27 f4.2 f49 f9 hh13 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 9 bad f10 f11.1 f13 f15 f19.2 f21 f27 f4.2 f49 f9 hh13 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 12 bad f10 f11.1 f13 f15 f19.2 f21 f27 f4.2 f49 f9 hh13 hh6
         ·rcases lt_or_ge (((a+y+ρ-2*τ+t)/2+t)/2) (1) with hh9|hh9
          ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (12) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk9 0 f11.1 f20.2 f21 f26.1 f42.2 f48 f6.1 hh10 hh6 hh9
           ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f49
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 8 f13 f20.2 f26.1 f49 f6.1
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 18 f19.2 f20.1 f49 hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 f49 hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 13 bad f10 f13 f15 f19.2 f20.1 f27 f38 f49 f5 f6.1 f9 hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 13 f13 f19.2 f20.1 f26.1 f49 f6.1 hh10
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk20 0 bad f10 f11.1 f13 f15 f19.2 f27 f38 f4.2 f42.2 f48 f49 f6.1 f9 hh6 hh9
            ·rcases lt_or_ge (t/2) (1) with hh12|hh12
             ·rcases lt_or_ge (τ) (3) with ht0|ht0
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 12 bad f10 f13 f16 f19.2 f27 f4.2 f42.2 f48 f49 f6.1 f9 hh10 hh9 ht0
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 10 bad f10 f16 f19.2 f21 f26.1 f26.2.2 f36.2 f49 f5 f6.2 f9 hh12 ht0
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk20 1 bad f10 f16 f19.2 f27 f36.1 f4.2 f42.2 f48 f49 f5 f6.2 f9 hh12 hh2 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 13 bad f10 f15 f16 f19.2 f21 f27 f4.2 f42.2 f48 f49 f6.2 f9 hh10 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 11 bad f10 f11.1 f13 f15 f19.2 f21 f27 f4.2 f49 f9 hh10 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 12 bad f10 f11.1 f13 f15 f19.2 f21 f27 f4.2 f49 f9 hh10 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 14 bad f10 f13 f16 f19.2 f21 f27 f4.2 f42.2 f48 f49 f6.1 f9 hh10 hh9
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk20 2 bad f10 f11.1 f13 f15 f19.2 f27 f38 f39.1 f4.2 f42.1 f6.1 f9 hh10 hh6 hh9
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f36.2 hh10 hh11
            ·rcases f49 with f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f49 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 5 f49 hh10
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 20 f20.1 f26.1 f49 hh2
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 f49 hh3
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 f19.2 f20.1 f49 hh10
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 21 f20.1 f26.1 f49 hh10 hh2
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 15 bad f10 f11.1 f15 f19.2 f21 f27 f37 f38 f4.2 f49 f6.2 f9 hh11 hh6
             ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 13 bad f10 f16 f19.2 f27 f35.2 f4.2 f49 f5 f6.2 f9 hh10 hh13 hh2
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 16 bad f10 f11.1 f15 f19.2 f21 f27 f35.1 f4.2 f49 f6.2 f9 hh10 hh13 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 14 bad f10 f11.1 f15 f21 f27 f4.2 f49 f5 f6.2 f9 hh10 hh2 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 15 bad f10 f11.1 f15 f19.2 f21 f27 f4.2 f49 f5 f6.2 f9 hh10 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 16 bad f10 f11.1 f15 f19.2 f21 f27 f49 f5 f6.2 f9 hh10 hh2 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 17 bad f10 f11.1 f15 f19.2 f21 f27 f4.2 f49 f6.2 f9 hh10 hh2 hh6
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 12 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f4.2 f5 f9
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 15 bad f10 f13 f15 f20.1 f20.2 f21 f27 f38 f5 f9 hh3

private theorem rowSecond68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))-4145881:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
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
 have f27 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f32 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f33 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f34 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f35 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f38 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))-4145881) := by clear * - bad64;omega
 rcases lt_or_ge t (1) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 19 f13 f19.1 f22.1 f6.1 hh0
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 16 bad f10 f14 f15 f20.1 f20.2 f22.2 f27 f4.2 f6.2 f9 hh0
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh2
   ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (8) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 14 f11.1 f14 f22.1 hh0 hh2 hh3
    ·rcases lt_or_ge ρ (2) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 20 f11.1 f14 f22.2 hh2 hh4
     ·rcases f38 with f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38|f38
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 17 bad f10 f13 f15 f19.2 f27 f38 f4.2 f6.2 f9 hh3 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 6 f38 hh0
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 18 bad f10 f15 f19.2 f27 f38 f4.2 f5 f6.2 f9 hh3 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 21 f14 f20.1 f20.2 f22.1 f38
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 19 bad f10 f13 f15 f19.2 f27 f38 f4.2 f6.2 f9 hh3 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 22 f38 hh3
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 8 bad f10 f13 f16 f19.2 f22.1 f27 f38 f5 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 20 bad f10 f13 f14 f16 f19.2 f22.1 f38 f5 f6.2 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 21 bad f10 f13 f14 f16 f20.2 f22.1 f38 f5 f6.2 f9 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 22 bad f10 f13 f15 f19.2 f38 f4.2 f5 f6.2 f9 hh3 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 23 bad f10 f13 f14 f16 f19.2 f38 f5 f6.2 f9 hh3 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 9 bad f10 f13 f14 f16 f19.2 f22.1 f38 f5 f9 hh4

private theorem rowSecond68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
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
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f28 : 0 ≤ τ-(2) ∨ 0 ≤ (0)-τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-(5) ∨ 0 ≤ (3)-(8*a+20*ρ-8*τ) ∨ 0 ≤ H-1 := by clear * - e1 mh;omega
 have f30 : 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ τ-1 ∨ 0 ≤ -a := by have hn70:=s.ht;clear * - d e0 hn70;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ (t)-2*(t/2) ∧ 0 ≤ 1-(t)+2*(t/2) := by omega
 have f35 : 0 ≤ φ+t-2*(t/2) := by clear * - floor0;omega
 have f36 : 0 ≤ φ+1 := by clear * - floor0;omega
 have f37 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f41 : 0 ≤ (3*a+1)-(3*a+1) ∧ 0 ≤ -((3*a+1)-(3*a+1)) := by omega
 have f42 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f43 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f44 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f47 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1) ∨ 0 ≤ 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y) ∨ 0 ≤ φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ)) ∨ 0 ≤ φ+(a+y+ρ-2*τ) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,root1,fee64,levelBudget64] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(332813*((8*a+20*ρ-8*τ))+1337572*(H)-76*(a)+139656*(y)-1544967*(τ)+1545027*((excess65 2 τ))+970909*(φ)+9229*(i)+24774*(m)-953121*((a%2))+0) := by clear * - bad64;omega
 rcases lt_or_ge (t/2) (0) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 9 f13 f19.1 f34.2 f6.1 f7 hh0
 ·rcases f22 with f22|f22
  ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 14 bad f10 f13 f15 f19.1 f22 f35 f5 f6.2 f7 f9 hh0 hh2
   ·rcases lt_or_ge a (2) with hh3|hh3
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 22 f12.2 f14 f8 hh3 hh5
      ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 15 f13 f14 f6.1 f7 f8 hh2 hh6
       ·rcases f20 with f20|f20
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 18 bad f10 f12.1 f13 f15 f19.2 f20 f35 f5 f6.2 f9 hh0 hh5 hh6
        ·rcases lt_or_ge (a%2) (1) with hh8|hh8
         ·rcases lt_or_ge (a+y+ρ-2*τ) (0) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh10|hh10
           ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 23 f19.1 f33.2 f47 hh10 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 23 f13 f19.1 f47 f6.1 f7
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 24 f33.2 f47 hh10 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 24 f47 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 25 f47 hh6 hh9
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 26 f47 hh6
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 16 f33.2 f47 hh10
            ·rcases lt_or_ge (τ/2) (1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 16 f11.2 f19.1 f33.2 hh10 hh12 hh2
             ·rcases lt_or_ge φ (2) with hh14|hh14
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 15 bad f10 f11.1 f14 f15 f20 f47 f5 f6.2 f7 f9 hh12 hh14
              ·rcases lt_or_ge t (1) with hh15|hh15
               ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 27 f11.1 f19.1 f22 f7 hh12 hh16
                ·rcases lt_or_ge τ (3) with hh17|hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 24 bad f10 f13 f16 f20 f47 f6.1 f9 hh15 hh16 hh17 hh8
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 25 bad f10 f13 f14 f16 f20 f47 f5 f6.2 f9 hh17 hh8
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 16 bad f10 f15 f16 f20 f22 f3.1 f6.2 f9 hh14 hh15 hh4 hh8
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 17 bad f10 f13 f14 f15 f22 f33.2 f47 f5 f6.2 f9 hh10 hh8
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 18 bad f10 f13 f14 f15 f22 f33.2 f47 f5 f9 hh10 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 19 bad f10 f13 f14 f15 f22 f33.2 f47 f5 f9 hh10 hh2
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 20 bad f10 f13 f15 f20 f22 f3.1 f33.2 f47 f9 hh10 hh4 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 28 f33.1 hh10 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 19 bad f10 f15 f20 f3.1 f35 f6.2 f9 hh0 hh2 hh4 hh6 hh8 hh9
         ·rcases lt_or_ge t (1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 29 f13 f19.1 f5 f6.1 hh8 hh9
          ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 30 f20 f22 f5 hh10 hh8
           ·rcases lt_or_ge τ (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 21 bad f10 f12.1 f15 f20 f36 f4.2 f6.2 f9 hh10 hh11 hh5 hh9
            ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 7 f47 hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 6 f47 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 24 f47 f5 hh10 hh11 hh8
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 24 f47 hh2
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 25 f20 f47 hh11 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 26 f47 hh6
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 26 bad f10 f15 f20 f36 f4.2 f47 f6.2 f9 hh11 hh3 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 27 bad f10 f15 f20 f4.2 f47 f6.2 f9 hh10 hh11 hh3 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 28 bad f10 f15 f20 f4.2 f47 f6.2 f9 hh10 hh11 hh3 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 29 bad f10 f15 f20 f4.2 f47 f6.2 f9 hh10 hh11 hh3 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 30 bad f10 f15 f20 f4.2 f47 f6.2 f9 hh10 hh11 hh3 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 31 bad f10 f15 f20 f4.2 f47 f6.2 f9 hh10 hh11 hh3 hh9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 26 f3.2 f4.1 hh3 hh4
    ·rcases lt_or_ge (a/2) (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 27 f3.1 f4.2 hh3 hh4
     ·rcases lt_or_ge (t+4*τ-y) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 31 f13 f19.2 f6.1 f8 hh3 hh5
      ·rcases f30 with f30|f30|f30
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 17 f30 hh7
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (8) with hh8|hh8
         ·rcases f28 with f28|f28|f28|f28|f28
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 25 f19.1 f28 hh3 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 0 bad f10 f13 f15 f19.1 f28 f3.2 f36 f9 hh4 hh7 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 1 bad f10 f13 f15 f19.1 f28 f3.2 f36 f9 hh3 hh4 hh8
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 28 f28 hh7
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 2 bad f10 f15 f19.1 f28 f3.2 f36 f9 hh3 hh4 hh7 hh8
         ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (2) with hh9|hh9
          ·rcases lt_or_ge (t+4*τ-y) (2) with hh11|hh11
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 20 bad f10 f13 f15 f3.2 f36 f37.2 f6.1 f9 hh11 hh4 hh7 hh8 hh9
           ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (4) with hh12|hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 17 f13 f6.1 hh11 hh12 hh3 hh8
            ·rcases f31 with f31|f31|f31
             ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 22 bad f10 f15 f19.1 f3.2 f31 f36 f47 f6.2 f9 hh12 hh4 hh8
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 26 f13 f19.1 f47 f6.1 hh3
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 23 bad f10 f15 f3.2 f31 f36 f4.2 f47 f6.2 f9 hh12 hh4 hh8
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 16 f47 hh8
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 29 f47 hh11
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk5 0 f47 hh12
              ·rcases lt_or_ge (ρ/2) (0) with hh15|hh15
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 3 bad f10 f12.2 f15 f19.1 f22 f31 f36 f4.2 f47 f9 hh15
               ·rcases lt_or_ge (8*a+20*ρ-8*τ) (10) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 24 bad f10 f12.1 f15 f19.1 f3.2 f31 f36 f47 f9 hh15 hh16 hh4
                ·rcases f20 with f20|f20
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 4 bad f10 f13 f15 f19.1 f20 f3.2 f31 f36 f9 hh16 hh4
                 ·rcases lt_or_ge (τ/2) (1) with hh18|hh18
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 25 bad f10 f11.2 f13 f15 f19.1 f3.2 f31 f36 f9 hh16 hh18 hh4
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 5 bad f10 f11.1 f13 f15 f20 f31 f36 f4.2 f47 f9 hh18
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 26 bad f10 f15 f19.2 f3.2 f31 f36 f47 f6.2 f9 hh3 hh4 hh7
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 27 bad f10 f15 f3.2 f31 f36 f4.2 f47 f6.2 f9 hh4 hh7 hh8
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 28 bad f10 f13 f15 f19.1 f3.2 f31 f36 f47 f6.2 f9 hh12 hh4
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 29 bad f10 f15 f3.2 f31 f36 f4.2 f47 f6.2 f9 hh12 hh4 hh8
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 6 bad f10 f13 f15 f19.1 f3.2 f31 f36 f4.2 f47 f9 hh4
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 21 bad f10 f13 f15 f19.1 f3.2 f31 f36 f37.2 f6.1 f9 hh12 hh4 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 22 bad f10 f13 f15 f3.2 f31 f36 f37.2 f4.2 f6.2 f9 hh11 hh4 hh9
          ·rcases lt_or_ge t (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 23 bad f10 f13 f15 f3.2 f36 f37.1 f4.2 f6.1 f9 hh10 hh4 hh5 hh9
           ·rcases lt_or_ge (t/2) (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f34.2 hh10 hh11
            ·rcases f31 with f31|f31|f31
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 30 bad f10 f15 f16 f19.2 f31 f36 f37.1 f4.2 f6.2 f9 hh7 hh9
             ·rcases lt_or_ge y (1) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk15 31 bad f10 f13 f15 f22 f31 f35 f36 f4.2 f6.2 f9 hh11 hh13
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (4) with hh15|hh15
               ·rcases lt_or_ge ρ (-1) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 9 f13 f31 f37.2 f6.1 hh13 hh15 hh16 hh7
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 0 bad f10 f13 f15 f19.2 f31 f35 f4.2 f6.2 f9 hh11 hh16 hh7
               ·rcases lt_or_ge t (4) with hh16|hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 1 bad f10 f13 f15 f19.2 f36 f37.1 f4.2 f6.1 f8 f9 hh15 hh16
                ·rcases lt_or_ge (t/2) (2) with hh17|hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 f34.2 hh16 hh17
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 2 bad f10 f13 f15 f19.2 f22 f31 f35 f36 f4.2 f6.2 f9 hh17
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 3 bad f10 f13 f15 f19.2 f31 f35 f4.2 f6.2 f8 f9 hh11 hh7
       ·rcases f20 with f20|f20
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20 f30
        ·rcases f31 with f31|f31|f31
         ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f30 f47
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 26 f13 f19.1 f47 f6.1 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 15 f14 f30 f47 hh3
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 24 f47 hh2
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 30 f47 hh5
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 18 f13 f19.1 f30 f31 f47 f6.1 hh3
          ·rcases lt_or_ge (τ/2) (1) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f30 hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 5 bad f10 f11.1 f13 f15 f20 f31 f36 f4.2 f47 f9 hh10
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 4 bad f10 f15 f20 f22 f3.2 f30 f31 f47 f6.2 f9 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 5 bad f10 f15 f19.1 f22 f3.2 f30 f31 f47 f6.2 f9 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 6 bad f10 f13 f15 f20 f3.2 f30 f31 f4.2 f47 f9 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 7 bad f10 f13 f15 f19.1 f3.2 f30 f31 f47 f9 hh3 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 7 bad f10 f13 f15 f19.1 f3.2 f30 f31 f4.2 f47 f9 hh4
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 8 bad f10 f13 f15 f20 f3.2 f30 f31 f36 f4.2 f9 hh4
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 9 bad f10 f13 f15 f20 f3.2 f30 f31 f36 f9 hh3 hh4
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 8 f30 hh3
  ·rcases lt_or_ge (ρ/2) (0) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 10 bad f10 f12.2 f14 f15 f16 f19.1 f22 f36 f4.2 f9 hh2
   ·rcases lt_or_ge (t+4*τ-y) (0) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk5 1 f13 f19.2 f6.1 f7 f8 hh3
    ·rcases f20 with f20|f20
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 24 bad f10 f12.1 f14 f15 f20 f22 f35 f5 f6.2 f9 hh0 hh2 hh3
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk19 17 bad f10 f11.2 f12.1 f14 f15 f20 f22 f35 f5 f6.2 f9 hh0 hh2 hh5
      ·rcases f47 with f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f47 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 23 f13 f19.1 f47 f6.1 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 27 f11.1 f14 f47 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk5 2 f11.1 f14 f19.1 f47 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 19 f11.1 f13 f20 f47 f6.1 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 10 f11.1 f13 f14 f19.1 f47 f6.1 f7 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 11 bad f10 f11.1 f13 f15 f20 f22 f36 f4.2 f47 f9 hh5
       ·rcases lt_or_ge (excess65 2 τ) (1) with hh8|hh8
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh9|hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 20 f14 f16 f19.1 f33.2 f7 hh8 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk18 25 bad f10 f11.1 f13 f15 f20 f22 f33.1 f4.2 f47 f6.2 f9 hh5 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 8 bad f10 f11.1 f13 f14 f20 f22 f47 f5 f6.2 f9 hh5 hh8
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 9 bad f10 f11.1 f14 f15 f19.1 f22 f4.2 f47 f5 f6.2 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 10 bad f10 f11.1 f13 f15 f20 f22 f4.2 f47 f5 f9 hh5
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk16 11 bad f10 f11.1 f13 f14 f15 f20 f22 f47 f5 f9 hh5
       ·rcases f24 with f24|f24|f24|f24
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f24 hh5
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 12 bad f10 f13 f16 f19.1 f22 f24 f33.2 f47 f5 f9 hh8
         ·rcases lt_or_ge ρ (1) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 13 bad f10 f11.1 f15 f20 f22 f24 f4.2 f47 f9 hh5 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 14 bad f10 f13 f15 f16 f20 f33.1 f47 f5 f9 hh8 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk13 15 bad f10 f11.1 f13 f15 f20 f22 f24 f47 f5 f9 hh5
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 10 bad f10 f14 f15 f16 f22 f24.1 f36 f4.2 f47 f9

theorem certSecond68 {j:ℕ} (lev:j=1) :
 CheckTape68 ⟨332813,1337572,-76,139656,-1544967,1545027,970909⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowSecond68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 11 ζ v)
 ·have v:=rowSecond68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 12 ζ v)
 ·have v:=rowSecond68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowSecond68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 13 ζ v)
 ·have v:=rowSecond68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk10 14 ζ v)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
