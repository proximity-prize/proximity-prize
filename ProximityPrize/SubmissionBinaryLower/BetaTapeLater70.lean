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
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 6494277)))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.sub (.v 2) (.mul 2 (.v 9)))
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 10)))
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 12))
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr10:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 4))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 16))
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr14:FQ.R:=.le (.k 1) (.v 9)
private noncomputable def _fqr15:FQ.R:=.lt (.v 10) (.k 0)
private noncomputable def _fqr16:FQ.R:=.le (.k 0) (.add (.v 3) (.k 1))
private noncomputable def _fqr17:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 13))
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.sub (.v 0) (.v 8))
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 20))
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr21:FQ.R:=.le (.k 1) (.v 1)
private noncomputable def _fqr22:FQ.R:=.le (.k 0) (.add (.sub (.v 5) (.v 2)) (.k 2))
private noncomputable def _fqr23:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0))
private noncomputable def _fqr24:FQ.R:=.le (.k 0) (.add (.v 0) (.k 1))
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.sub (.v 1) (.k 1))
private noncomputable def _fqr26:FQ.R:=.le (.k 0) (.sub (.neg (.v 2)) (.k 1))
private noncomputable def _fqr27:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr28:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr29:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 1))
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 0)) (.v 1)) (.mul 6 (.v 2)))
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr33:FQ.R:=.le (.k 0) (.sub (.v 4) (.k 1))
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1))) (.k 1))
private noncomputable def _fqr35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr36:FQ.R:=.le (.k 0) (.add (.v 2) (.k 1))
private noncomputable def _fqr37:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 3))
private noncomputable def _fqr38:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 3))) (.k 1))
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 5)) (.v 2)) (.v 3))
private noncomputable def _fqr40:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.k 12))
private noncomputable def _fqr41:FQ.R:=.le (.k 0) (.sub (.v 5) (.k 1))
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 6) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.v 0))))) (.k 1))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 3)) (.v 2)) (.v 5))
private noncomputable def _fqr44:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 0)) (.mul 2 (.v 1)))
private noncomputable def _fqr45:FQ.R:=.lt (.v 1) (.k 0)
private noncomputable def _fqr46:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 4))) (.mul 2 (.v 5)))
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.v 4))
private noncomputable def _fqr48:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 6)) (.v 5))
private noncomputable def _fqr49:FQ.R:=.lt (.v 6) (.k 0)
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.sub (.v 3) (.k 1))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 4))) (.k 16))
private noncomputable def _fqr52:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 5)) (.sub (.add (.add (.v 0) (.v 3)) (.v 1)) (.mul 2 (.v 2)))) (.v 6))
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 7)) (.v 5))
private noncomputable def _fqr54:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 0)) (.v 4)) (.v 3))
private noncomputable def _fqr55:FQ.R:=.lt (.v 7) (.k 0)
private noncomputable def _fqr56:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 2))
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 5))
private noncomputable def _fqr58:FQ.R:=.lt (.v 1) (.k 3)
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.add (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3))) (.k 16))
private noncomputable def _fqr60:FQ.R:=.le (.k 3) (.v 9)
private noncomputable def _fqr61:FQ.R:=.lt (.v 1) (.k 2)
private noncomputable def _fqr62:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 9)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))) (.v 10))
private noncomputable def _fqr63:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 11)) (.v 9))
private noncomputable def _fqr64:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr65:FQ.R:=.lt (.v 11) (.neg (.k 2))
private noncomputable def _fqr66:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 9)) (.mul 2 (.v 10)))
private noncomputable def _fqr67:FQ.R:=.le (.k 0) (.sub (.v 10) (.mul 2 (.v 11)))
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 9)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr69:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def _fqr70:FQ.R:=.le (.neg (.k 2)) (.v 11)
private noncomputable def _fqr71:FQ.R:=.le (.k 0) (.sub (.v 5) (.v 2))
private noncomputable def _fqr72:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 10)))
private noncomputable def _fqr73:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 11)) (.mul 2 (.v 12)))
private noncomputable def _fqr74:FQ.R:=.le (.k 0) (.sub (.v 12) (.mul 2 (.v 13)))
private noncomputable def _fqr75:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr76:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr77:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr78:FQ.R:=.lt (.v 14) (.k 1)
private noncomputable def _fqr79:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.v 0) (.mul 2 (.v 14))) (.v 8)))
private noncomputable def _fqr80:FQ.R:=.le (.k 0) (.sub (.v 1) (.mul 2 (.v 9)))
private noncomputable def _fqr81:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 11)))
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.sub (.v 11) (.mul 2 (.v 12)))
private noncomputable def _fqr83:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 10)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr84:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr85:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr86:FQ.R:=.le (.k 1) (.v 13)
private noncomputable def _fqr87:FQ.R:=.le (.k 0) (.sub (.sub (.v 0) (.mul 2 (.v 13))) (.v 8))
private noncomputable def _fqr88:FQ.R:=.le (.k 0) (.neg (.v 2))
private noncomputable def _fqr89:FQ.R:=.le (.k 0) (.neg (.v 4))
private noncomputable def _fqr90:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 13))
private noncomputable def _fqr91:FQ.R:=.lt (.add (.sub (.add (.v 6) (.mul 4 (.v 0))) (.v 5)) (.sub (.add (.add (.v 3) (.v 5)) (.v 4)) (.mul 2 (.v 0)))) (.k 5)
private noncomputable def _fqr92:FQ.R:=.le (.k 5) (.add (.sub (.add (.v 9) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr93:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))) (.k 1))
private noncomputable def _fqr94:FQ.R:=.le (.k 0) (.sub (.neg (.sub (.add (.v 9) (.mul 4 (.v 2))) (.v 4))) (.k 1))
private noncomputable def _fqr95:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 9)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr96:FQ.R:=.le (.k 0) (.sub (.neg (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))) (.k 1))
private noncomputable def _fqr97:FQ.R:=.le (.k 5) (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr98:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 9))) (.mul 2 (.v 10)))
private noncomputable def _fqr99:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 11)) (.v 10))
private noncomputable def _fqr100:FQ.R:=.lt (.v 11) (.k 0)
private noncomputable def _fqr101:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 1)) (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 4)))) (.v 5))
private noncomputable def _fqr102:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 6)) (.v 1))
private noncomputable def _fqr103:FQ.R:=.le (.k 5) (.add (.sub (.add (.v 5) (.mul 4 (.v 4))) (.v 0)) (.sub (.add (.add (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr104:FQ.R:=.lt (.v 4) (.k 3)
private noncomputable def _fqr105:FQ.R:=.le (.k 3) (.v 0)
private noncomputable def _fqr106:FQ.R:=.le (.k 0) (.sub (.k 3) (.v 0))
private noncomputable def _fqr107:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def _fqr108:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr109:FQ.R:=.lt (.v 2) (.k 0)
private noncomputable def _fqr110:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 7))
private noncomputable def _fqr111:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.neg (.k 1))
private noncomputable def _fqr112:FQ.R:=.le (.k 0) (.add (.sub (.v 0) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr113:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 0))
private noncomputable def _fqr114:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 4))) (.mul 2 (.v 3)))
private noncomputable def _fqr115:FQ.R:=.lt (.v 4) (.k 0)
private noncomputable def _fqr116:FQ.R:=.lt (.v 2) (.k 1)
private noncomputable def _fqr117:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 2) (.v 3)) (.mul 2 (.v 4))))
private noncomputable def _fqr118:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.v 0)) (.v 1))
private noncomputable def _fqr119:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def _fqr120:FQ.R:=.lt (.v 5) (.k 1)
private noncomputable def _fqr121:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def _fqr122:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 3136755)))
private noncomputable def _fqr123:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr124:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 9))))
private noncomputable def _fqr125:FQ.R:=.lt (.v 9) (.k 2)
private noncomputable def _fqr126:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr127:FQ.R:=.le (.k 1) (.v 11)
private noncomputable def _fqr128:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 9)))
private noncomputable def _fqr129:FQ.R:=.le (.k 0) (.neg (.sub (.v 10) (.mul 2 (.v 11))))
private noncomputable def _fqr130:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr131:FQ.R:=.lt (.v 11) (.k 2)
private noncomputable def _fqr132:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 11))
private noncomputable def _fqr133:FQ.R:=.le (.k 0) (.sub (.v 9) (.mul 2 (.v 10)))
private noncomputable def _fqr134:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr135:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 0)
private noncomputable def _fqr136:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 1)) (.mul 5 (.v 4))) (.mul 2 (.v 3)))
private noncomputable def _fqr137:FQ.R:=.lt (.v 4) (.neg (.k 3))
private noncomputable def _fqr138:FQ.R:=.lt (.v 2) (.k 5)
private noncomputable def _fqr139:FQ.R:=.le (.k 5) (.v 4)
private noncomputable def _fqr140:FQ.R:=.lt (.v 5) (.k 5)
private noncomputable def _fqr141:FQ.R:=.le (.k 5) (.v 0)
private noncomputable def _fqr142:FQ.R:=.le (.k 3) (.v 10)
private noncomputable def _fqr143:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 1)
private noncomputable def _fqr144:FQ.R:=.le (.k 0) (.neg (.sub (.v 9) (.mul 2 (.v 10))))
private noncomputable def _fqr145:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr146:FQ.R:=.lt (.v 10) (.k 4)
private noncomputable def _fqr147:FQ.R:=.le (.k 4) (.v 10)
private noncomputable def _fqr148:FQ.R:=.le (.k 0) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr149:FQ.R:=.le (.neg (.k 3)) (.v 1)
private noncomputable def _fqr150:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 8))
private noncomputable def _fqr151:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1)) (.k 6)
private noncomputable def _fqr152:FQ.R:=.le (.k 6) (.add (.add (.add (.mul 4 (.v 5)) (.mul 3 (.v 3))) (.mul 4 (.v 6))) (.k 1))
private noncomputable def _fqr153:FQ.R:=.lt (.add (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 3)) (.sub (.add (.add (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 0)))) (.k 5)
private noncomputable def _fqr154:FQ.R:=.le (.k 0) (.sub (.neg (.v 0)) (.k 1))
private noncomputable def _fqr155:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 8))
private noncomputable def _fqr156:FQ.R:=.le (.k 0) (.sub (.neg (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))) (.k 1))
private noncomputable def _fqr157:FQ.R:=.le (.k 6) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr158:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 3)) (.sub (.add (.add (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 0)))) (.v 6))
private noncomputable def _fqr159:FQ.R:=.le (.k 0) (.sub (.mul 2 (.v 7)) (.v 3))
private noncomputable def _fqr160:FQ.R:=.le (.k 6) (.add (.add (.add (.mul 4 (.v 4)) (.mul 3 (.v 2))) (.mul 4 (.v 5))) (.k 1))
private noncomputable def _fqr161:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.k 12))
private noncomputable def _fqr162:FQ.R:=.le (.k 3) (.v 1)
private noncomputable def _fqr163:FQ.R:=.le (.neg (.k 1)) (.sub (.add (.mul 2 (.v 2)) (.mul 5 (.v 3))) (.mul 2 (.v 0)))
private noncomputable def _fqr164:FQ.R:=.lt (.v 3) (.k 3)
private noncomputable def _fqr165:FQ.R:=.le (.k 0) (.sub (.k 7) (.v 2))
private noncomputable def _fqr166:FQ.R:=.le (.k 0) (.sub (.v 0) (.k 9))
private noncomputable def _fqr167:FQ.R:=.lt (.v 1) (.k 5)
private noncomputable def _fqr168:FQ.R:=.lt (.v 0) (.k 1)
private noncomputable def _fqr169:FQ.R:=.le (.k 5) (.v 9)
private noncomputable def _fqr170:FQ.R:=.le (.k 1) (.v 3)
private noncomputable def _fqr171:FQ.R:=.le (.k 1) (.v 10)
private noncomputable def _fqr172:FQ.R:=.le (.k 0) (.sub (.sub (.v 3) (.v 0)) (.k 1))
private noncomputable def _fqr173:FQ.R:=.le (.k 0) (.add (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 7))
private noncomputable def _fqr174:FQ.R:=.le (.k 0) (.add (.sub (.v 4) (.v 2)) (.mul 2 (.v 5)))
private noncomputable def _fqr175:FQ.R:=.lt (.v 3) (.k 1)
private noncomputable def _fqr176:FQ.R:=.le (.k 0) (.neg (.sub (.v 5) (.mul 2 (.v 6))))
private noncomputable def _fqr177:FQ.R:=.lt (.v 6) (.k 1)
private noncomputable def _fqr178:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 2 (.v 9))))
private noncomputable def _fqr179:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 10))))
private noncomputable def _fqr180:FQ.R:=.le (.k 1) (.v 12)
private noncomputable def _fqr181:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr182:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 11))
private noncomputable def _fqr183:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 15))
private noncomputable def _fqr184:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.mul 218210 (.v 9))) (.k 0)))
private noncomputable def _fqr185:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr186:FQ.R:=.le (.k 0) (.neg (.v 9))
private noncomputable def _fqr187:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.mul 2 (.v 3))))
private noncomputable def _fqr188:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 2)) (.v 4)) (.v 0)) (.v 1))
private noncomputable def _fqr189:FQ.R:=.le (.k 0) (.neg (.sub (.v 3) (.mul 2 (.v 4))))
private noncomputable def _fqr190:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 3)) (.v 2)) (.v 0)) (.v 1))
private noncomputable def _fqr191:FQ.R:=.lt (.v 4) (.k 1)
private noncomputable def _fqr192:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.k 0))
private noncomputable def _fqr193:FQ.R:=.le (.k 0) (.sub (.k 1) (.v 9))
private noncomputable def _fqr194:FQ.R:=.le (.k 0) (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 10)))
private noncomputable def _fqr195:FQ.R:=.lt (.v 10) (.k 2)
private noncomputable def _fqr196:FQ.R:=.lt (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2))) (.k 2)
private noncomputable def _fqr197:FQ.R:=.le (.k 2) (.sub (.add (.mul 2 (.v 0)) (.mul 5 (.v 1))) (.mul 2 (.v 2)))
private noncomputable def _fqr198:FQ.R:=.le (.k 0) (.add (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.neg (.k 4)))
private noncomputable def _fqr199:FQ.R:=.le (.k 0) (.sub (.v 2) (.k 5))
private noncomputable def _fqr200:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3))) (.k 3))
private noncomputable def _fqr201:FQ.R:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 0))) (.mul 32 (.v 2))) (.k 5))
private noncomputable def _fqr202:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 16))
private noncomputable def _fqr203:FQ.R:=.le (.k 0) (.neg (.sub (.v 0) (.k 1)))
private noncomputable def _fqr204:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.sub (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 4145881)))
private noncomputable def _fqr205:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0))) (.k 16))
private noncomputable def _fqr206:FQ.R:=.le (.k 0) (.neg (.sub (.v 2) (.k 1)))
private noncomputable def _fqr207:FQ.R:=.lt (.v 3) (.k 2)
private noncomputable def _fqr208:FQ.R:=.le (.k 0) (.sub (.neg (.k 1)) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 0)))
private noncomputable def _fqr209:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 2)
private noncomputable def _fqr210:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3)))
private noncomputable def _fqr211:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 4)) (.v 1)) (.v 0)) (.v 5))
private noncomputable def _fqr212:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 5))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr213:FQ.R:=.lt (.add (.sub (.add (.v 4) (.mul 4 (.v 3))) (.v 5)) (.sub (.add (.add (.v 1) (.v 5)) (.v 2)) (.mul 2 (.v 3)))) (.k 1)
private noncomputable def _fqr214:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 0))) (.mul 8 (.v 4))) (.v 3)) (.mul 3 (.v 2)))
private noncomputable def _fqr215:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 0))) (.k 1)) (.k 4)
private noncomputable def _fqr216:FQ.R:=.le (.k 1) (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr217:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 4)
private noncomputable def _fqr218:FQ.R:=.le (.k 2) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr219:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.k 1)) (.k 4)
private noncomputable def _fqr220:FQ.R:=.le (.k 1) (.v 2)
private noncomputable def _fqr221:FQ.R:=.le (.k 4) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr222:FQ.R:=.lt (.v 10) (.k 1)
private noncomputable def _fqr223:FQ.R:=.lt (.v 9) (.k 1)
private noncomputable def _fqr224:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 0))) (.v 3)) (.mul 3 (.v 2)))
private noncomputable def _fqr225:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1)) (.k 5)
private noncomputable def _fqr226:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 1) (.v 0)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))))
private noncomputable def _fqr227:FQ.R:=.le (.k 5) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr228:FQ.R:=.lt (.v 4) (.neg (.k 1))
private noncomputable def _fqr229:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 10)))
private noncomputable def _fqr230:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 11)) (.v 0)) (.v 3)) (.v 4))
private noncomputable def _fqr231:FQ.R:=.lt (.v 11) (.k 1)
private noncomputable def _fqr232:FQ.R:=.le (.neg (.k 1)) (.v 10)
private noncomputable def _fqr233:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 4)) (.mul 20 (.v 5))) (.mul 8 (.v 0))) (.v 4)) (.mul 3 (.v 3)))
private noncomputable def _fqr234:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 4)) (.v 2)) (.v 3))
private noncomputable def _fqr235:FQ.R:=.lt (.v 5) (.k 3)
private noncomputable def _fqr236:FQ.R:=.lt (.v 9) (.k 4)
private noncomputable def _fqr237:FQ.R:=.le (.k 4) (.v 1)
private noncomputable def _fqr238:FQ.R:=.lt (.v 5) (.k 4)
private noncomputable def _fqr239:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.v 0)) (.mul 3 (.v 4)))
private noncomputable def _fqr240:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.v 1)) (.mul 3 (.v 0)))
private noncomputable def _fqr241:FQ.R:=.lt (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 3))) (.k 2)
private noncomputable def _fqr242:FQ.R:=.lt (.v 2) (.neg (.k 1))
private noncomputable def _fqr243:FQ.R:=.lt (.v 0) (.k 3)
private noncomputable def _fqr244:FQ.R:=.lt (.sub (.add (.mul 8 (.v 1)) (.mul 20 (.v 2))) (.mul 8 (.v 0))) (.k 2)
private noncomputable def _fqr245:FQ.R:=.le (.neg (.k 1)) (.v 2)
private noncomputable def _fqr246:FQ.R:=.lt (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 2)
private noncomputable def _fqr247:FQ.R:=.le (.k 2) (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))
private noncomputable def _fqr248:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.k 3)
private noncomputable def _fqr249:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 3))) (.mul 4 (.v 0))) (.mul 4 (.v 4)))
private noncomputable def _fqr250:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1)) (.k 13)
private noncomputable def _fqr251:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 1)) (.mul 2 (.v 9)))
private noncomputable def _fqr252:FQ.R:=.le (.k 13) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 4))) (.mul 4 (.v 1))) (.k 1))
private noncomputable def _fqr253:FQ.R:=.lt (.v 9) (.k 0)
private noncomputable def _fqr254:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 0))) (.mul 2 (.v 5))))
private noncomputable def _fqr255:FQ.R:=.le (.k 13) (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1))
private noncomputable def _fqr256:FQ.R:=.lt (.v 5) (.k 0)
private noncomputable def _fqr257:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.mul 2 (.v 11)))
private noncomputable def _fqr258:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.sub (.mul 2 (.v 12)) (.v 0)) (.v 3)) (.v 4)))
private noncomputable def _fqr259:FQ.R:=.le (.k 0) (.neg (.add (.sub (.v 8) (.v 0)) (.mul 2 (.v 9))))
private noncomputable def _fqr260:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr261:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def _fqr262:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 3 (.v 4))) (.v 0)) (.mul 16 (.v 2))) (.mul 3 (.v 3)))
private noncomputable def _fqr263:FQ.R:=.le (.k 0) (.sub (.sub (.add (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 5 (.v 4))) (.mul 3 (.v 0))) (.mul 32 (.v 2)))
private noncomputable def _fqr264:FQ.R:=.le (.k 0) (.neg (.sub (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4))))
private noncomputable def _fqr265:FQ.R:=.lt (.v 4) (.k 2)
private noncomputable def _fqr266:FQ.R:=.le (.k 3) (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr267:FQ.R:=.lt (.v 9) (.k 3)
private noncomputable def _fqr268:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def _fqr269:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.mul 2 (.v 4)))
private noncomputable def _fqr270:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def _fqr271:FQ.R:=.lt (.sub (.add (.add (.v 0) (.v 1)) (.v 2)) (.mul 2 (.v 3))) (.k 6)
private noncomputable def _fqr272:FQ.R:=.lt (.v 9) (.k 5)
private noncomputable def _fqr273:FQ.R:=.le (.k 6) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr274:FQ.R:=.le (.k 1) (.add (.sub (.add (.v 9) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr275:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.mul 4 (.v 0))) (.mul 4 (.v 3)))
private noncomputable def _fqr276:FQ.R:=.le (.k 0) (.sub (.add (.mul 8 (.v 2)) (.mul 20 (.v 3))) (.mul 8 (.v 0)))
private noncomputable def _fqr277:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1)) (.k 5)
private noncomputable def _fqr278:FQ.R:=.lt (.v 5) (.neg (.k 1))
private noncomputable def _fqr279:FQ.R:=.le (.k 5) (.add (.add (.add (.mul 4 (.v 3)) (.mul 3 (.v 2))) (.mul 4 (.v 4))) (.k 1))
private noncomputable def _fqr280:FQ.R:=.le (.k 0) (.add (.sub (.v 2) (.v 0)) (.k 2))
private noncomputable def _fqr281:FQ.R:=.lt (.v 2) (.k 2)
private noncomputable def _fqr282:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.v 2)) (.mul 2 (.v 3)))
private noncomputable def _fqr283:FQ.R:=.le (.k 0) (.sub (.sub (.add (.add (.v 5) (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.mul 2 (.v 7)))
private noncomputable def _fqr284:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 8)) (.v 5)) (.v 4)) (.v 6))
private noncomputable def _fqr285:FQ.R:=.le (.neg (.k 1)) (.v 7)
private noncomputable def _fqr286:FQ.R:=.lt (.v 8) (.k 1)
private noncomputable def _fqr287:FQ.R:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2))) (.k 1))
private noncomputable def _fqr288:FQ.R:=.le (.k 1) (.sub (.add (.mul 2 (.v 3)) (.mul 5 (.v 4))) (.mul 2 (.v 0)))
private noncomputable def _fqr289:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def _fqr290:FQ.R:=.le (.k 0) (.neg (.v 8))
private noncomputable def _fqr291:FQ.R:=.le (.k 0) (.sub (.neg (.v 1)) (.k 2))
private noncomputable def _fqr292:FQ.R:=.lt (.v 5) (.k 2)
private noncomputable def _fqr293:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def _fqr294:FQ.R:=.lt (.v 2) (.k 3)
private noncomputable def _fqr295:FQ.R:=.lt (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 4))) (.mul 4 (.v 3))) (.k 1)) (.k 11)
private noncomputable def _fqr296:FQ.R:=.le (.k 0) (.neg (.v 3))
private noncomputable def _fqr297:FQ.R:=.le (.k 11) (.add (.add (.add (.mul 4 (.v 5)) (.mul 3 (.v 3))) (.mul 4 (.v 6))) (.k 1))
private noncomputable def _fqr298:FQ.R:=.lt (.add (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 3)) (.sub (.add (.add (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 0)))) (.k 15)
private noncomputable def _fqr299:FQ.R:=.le (.k 0) (.add (.sub (.k 1) (.add (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 0))) (.v 4))) (.mul 2 (.v 5)))
private noncomputable def _fqr300:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 1)) (.v 3)) (.mul 6 (.v 0)))
private noncomputable def _fqr301:FQ.R:=.le (.k 11) (.add (.add (.add (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.mul 4 (.v 3))) (.k 1))
private noncomputable def _fqr302:FQ.R:=.le (.k 15) (.add (.sub (.add (.v 4) (.mul 4 (.v 0))) (.v 2)) (.sub (.add (.add (.v 1) (.v 2)) (.v 3)) (.mul 2 (.v 0))))
private noncomputable def _fqr303:FQ.R:=.lt (.v 5) (.neg (.k 4))
private noncomputable def _fqr304:FQ.R:=.le (.k 11) (.add (.add (.add (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.mul 4 (.v 2))) (.k 1))
private noncomputable def _fqr305:FQ.R:=.le (.k 15) (.add (.sub (.add (.v 0) (.mul 4 (.v 1))) (.v 2)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1))))
private noncomputable def _fqr306:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 1)) (.sub (.add (.add (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 0)))) (.v 5))
private noncomputable def _fqr307:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.k 1) (.v 2)) (.v 4)) (.mul 6 (.v 0)))
private noncomputable def _fqr308:FQ.R:=.le (.k 11) (.add (.add (.add (.mul 4 (.v 2)) (.mul 3 (.v 3))) (.mul 4 (.v 4))) (.k 1))
private noncomputable def _fqr309:FQ.R:=.le (.k 15) (.add (.sub (.add (.v 5) (.mul 4 (.v 0))) (.v 3)) (.sub (.add (.add (.v 2) (.v 3)) (.v 4)) (.mul 2 (.v 0))))
private noncomputable def _fqr310:FQ.R:=.lt (.v 1) (.neg (.k 4))
private noncomputable def _fqr311:FQ.R:=.lt (.v 0) (.neg (.k 4))
private noncomputable def _fqr312:FQ.R:=.le (.k 0) (.sub (.k 7) (.v 1))
private noncomputable def _fqr313:FQ.R:=.le (.k 0) (.add (.sub (.sub (.add (.mul 8 (.v 3)) (.mul 20 (.v 4))) (.mul 8 (.v 1))) (.mul 4 (.v 3))) (.mul 4 (.v 0)))
private noncomputable def _fqr314:FQ.R:=.le (.k 0) (.sub (.sub (.mul 2 (.v 5)) (.sub (.add (.add (.v 3) (.v 2)) (.v 4)) (.mul 2 (.v 1)))) (.v 6))
private noncomputable def _fqr315:FQ.R:=.le (.k 0) (.sub (.sub (.sub (.mul 2 (.v 6)) (.v 3)) (.v 0)) (.v 2))
private noncomputable def _fqr316:FQ.R:=.lt (.v 7) (.neg (.k 2))
private noncomputable def _fqr317:FQ.R:=.le (.k 15) (.add (.sub (.add (.v 10) (.mul 4 (.v 2))) (.v 4)) (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))))
private noncomputable def _fqr318:FQ.R:=.lt (.v 9) (.neg (.k 4))
private noncomputable def _fqr319:FQ.R:=.le (.neg (.k 2)) (.v 1)
private noncomputable def _fqr320:FQ.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.v 0) (.v 4)) (.v 1)) (.mul 2 (.v 2))) (.v 10)) (.mul 2 (.v 12)))
private noncomputable def _fqr321:FQ.R:=.le (.neg (.k 4)) (.v 12)
private noncomputable def _fqr322:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.neg (.mul 111505 (.v 0)))) (.neg (.mul 46117 (.v 4)))) (.neg (.mul 1747050 (.v 2)))) (.mul 2183813 (.v 5))) (.k 6494277)) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr323:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 6494277))
private noncomputable def _fqr324:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.neg (.mul 111505 (.v 0)))) (.neg (.mul 46117 (.v 4)))) (.neg (.mul 1747050 (.v 2)))) (.mul 2183813 (.v 5))) (.k 3136755)) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr325:FQ.R:=.le (.k 0) (.add (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8))) (.k 3136755))
private noncomputable def _fqr326:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.neg (.mul 111505 (.v 0)))) (.neg (.mul 46117 (.v 4)))) (.neg (.mul 1747050 (.v 2)))) (.mul 2183813 (.v 5))) (.neg (.k 4145881))) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr327:FQ.R:=.le (.k 4145881) (.sub (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7))) (.mul 953121 (.v 8)))
private noncomputable def _fqr328:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.neg (.mul 111505 (.v 0)))) (.neg (.mul 46117 (.v 4)))) (.neg (.mul 1747050 (.v 2)))) (.mul 2183813 (.v 5))) (.add (.mul 9229 (.v 6)) (.mul 24774 (.v 7)))) (.mul 953121 (.v 8))
private noncomputable def _fqr329:FQ.R:=.le (.mul 953121 (.v 8)) (.add (.add (.add (.sub (.sub (.sub (.add (.mul 281455 (.sub (.add (.mul 8 (.v 0)) (.mul 20 (.v 1))) (.mul 8 (.v 2)))) (.mul 1859865 (.v 3))) (.mul 111505 (.v 0))) (.mul 46117 (.v 4))) (.mul 1747050 (.v 2))) (.mul 2183813 (.v 5))) (.mul 9229 (.v 6))) (.mul 24774 (.v 7)))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr0,_fqr1],[1,1]⟩,⟨[_fqr1,_fqr0],[1,1]⟩,⟨[_fqr154,_fqr31],[1,1]⟩,⟨[_fqr0,_fqr121],[1,1]⟩,⟨[_fqr57,_fqr0],[1,1]⟩,⟨[_fqr31,_fqr311],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr2,_fqr1,_fqr3],[1,1,2]⟩,⟨[_fqr20,_fqr0,_fqr21],[1,1,2]⟩,⟨[_fqr44,_fqr31,_fqr45],[1,1,2]⟩,⟨[_fqr2,_fqr57,_fqr58],[1,1,2]⟩,⟨[_fqr2,_fqr61,_fqr105],[1,2,1]⟩,⟨[_fqr20,_fqr106,_fqr69],[1,1,2]⟩,⟨[_fqr2,_fqr121,_fqr3],[1,1,2]⟩,⟨[_fqr2,_fqr141,_fqr58],[1,1,2]⟩,⟨[_fqr2,_fqr166,_fqr167],[1,1,2]⟩,⟨[_fqr2,_fqr105,_fqr61],[1,1,2]⟩,⟨[_fqr20,_fqr311,_fqr319],[1,1,2]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr8,_fqr29,_fqr30,_fqr31],[1,128,20,12]⟩,⟨[_fqr110,_fqr111],[1,4]⟩,⟨[_fqr156,_fqr157],[1,1]⟩,⟨[_fqr202,_fqr203,_fqr35,_fqr3],[1,8,8,20]⟩,⟨[_fqr0,_fqr218,_fqr3,_fqr116],[3,1,4,4]⟩,⟨[_fqr31,_fqr108,_fqr219,_fqr220],[3,4,1,4]⟩,⟨[_fqr0,_fqr244,_fqr245,_fqr162],[8,1,20,8]⟩,⟨[_fqr247,_fqr143],[1,4]⟩,⟨[_fqr20,_fqr280,_fqr69,_fqr281],[1,1,2,1]⟩,⟨[_fqr287,_fqr143],[1,4]⟩,⟨[_fqr156,_fqr304],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr24,_fqr25,_fqr26,_fqr27,_fqr28],[1,1,2,1,1]⟩,⟨[_fqr24,_fqr108,_fqr27,_fqr28,_fqr109],[1,1,1,1,2]⟩,⟨[_fqr20,_fqr162,_fqr163,_fqr116,_fqr164],[2,4,1,2,5]⟩,⟨[_fqr24,_fqr25,_fqr27,_fqr170,_fqr116],[1,1,1,1,2]⟩,⟨[_fqr20,_fqr205,_fqr206,_fqr21,_fqr207],[8,1,8,16,20]⟩,⟨[_fqr20,_fqr35,_fqr215,_fqr108,_fqr170],[4,3,1,8,4]⟩,⟨[_fqr113,_fqr240,_fqr28,_fqr241,_fqr242],[24,8,8,7,20]⟩,⟨[_fqr31,_fqr108,_fqr26,_fqr27,_fqr28],[1,1,2,1,1]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr20,_fqr32,_fqr33,_fqr34,_fqr35,_fqr21],[8,1,15,5,12,16]⟩,⟨[_fqr96,_fqr97],[1,1]⟩,⟨[_fqr112,_fqr113,_fqr28,_fqr114,_fqr115,_fqr116],[2,2,2,1,5,4]⟩,⟨[_fqr112,_fqr113,_fqr28,_fqr136,_fqr137,_fqr138],[2,2,2,1,5,4]⟩,⟨[_fqr20,_fqr150,_fqr33,_fqr35,_fqr21,_fqr151],[8,1,15,12,16,5]⟩,⟨[_fqr31,_fqr25,_fqr187,_fqr188,_fqr123,_fqr175],[1,1,2,1,1,4]⟩,⟨[_fqr31,_fqr108,_fqr29,_fqr189,_fqr190,_fqr191],[1,1,1,2,1,4]⟩,⟨[_fqr31,_fqr25,_fqr29,_fqr189,_fqr190,_fqr191],[1,1,1,2,1,4]⟩,⟨[_fqr44,_fqr35,_fqr214,_fqr123,_fqr215,_fqr45],[52,9,4,32,7,104]⟩,⟨[_fqr20,_fqr35,_fqr224,_fqr28,_fqr21,_fqr225],[8,12,1,13,16,5]⟩,⟨[_fqr31,_fqr226,_fqr227,_fqr164,_fqr228],[1,4,1,8,8]⟩,⟨[_fqr264,_fqr265,_fqr266],[1,2,1]⟩,⟨[_fqr269,_fqr270,_fqr271],[1,2,1]⟩,⟨[_fqr20,_fqr276,_fqr123,_fqr35,_fqr21,_fqr277],[8,1,15,12,16,5]⟩,⟨[_fqr20,_fqr276,_fqr123,_fqr35,_fqr162,_fqr295],[8,1,15,12,16,5]⟩,⟨[_fqr96,_fqr305],[1,1]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr20,_fqr36,_fqr37,_fqr38,_fqr39,_fqr9,_fqr21],[8,1,1,2,1,1,16]⟩,⟨[_fqr24,_fqr108,_fqr117,_fqr35,_fqr118,_fqr119,_fqr120],[1,1,1,1,1,2,2]⟩,⟨[_fqr24,_fqr108,_fqr117,_fqr35,_fqr118,_fqr139,_fqr140],[1,1,1,1,1,2,2]⟩,⟨[_fqr20,_fqr173,_fqr174,_fqr10,_fqr120,_fqr21,_fqr175],[8,1,8,8,16,16,20]⟩,⟨[_fqr31,_fqr210,_fqr211,_fqr108,_fqr28,_fqr212,_fqr213],[30,1,30,42,128,10,60]⟩,⟨[_fqr2,_fqr35,_fqr254,_fqr255,_fqr256,_fqr61],[8,1,4,1,8,16]⟩,⟨[_fqr2,_fqr35,_fqr254,_fqr278,_fqr61,_fqr279],[8,1,4,8,16,1]⟩,⟨[_fqr2,_fqr35,_fqr254,_fqr288,_fqr289,_fqr61,_fqr256],[8,5,5,1,3,16,10]⟩,⟨[_fqr57,_fqr299,_fqr300,_fqr301,_fqr302,_fqr303],[12,3,4,1,3,6]⟩,⟨[_fqr46,_fqr47,_fqr303],[1,1,2]⟩,⟨[_fqr57,_fqr306,_fqr307,_fqr308,_fqr309,_fqr310],[12,3,4,1,3,6]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr20,_fqr36,_fqr40,_fqr41,_fqr42,_fqr43,_fqr28,_fqr21],[48,10,1,10,20,10,22,96]⟩,⟨[_fqr46,_fqr47,_fqr48,_fqr49],[1,1,2,4]⟩,⟨[_fqr20,_fqr36,_fqr40,_fqr41,_fqr43,_fqr28,_fqr21,_fqr91],[48,10,1,10,10,22,96,20]⟩,⟨[_fqr1,_fqr101,_fqr102,_fqr103,_fqr49,_fqr104],[1,1,2,1,4,4]⟩,⟨[_fqr20,_fqr36,_fqr37,_fqr39,_fqr9,_fqr21,_fqr152,_fqr153],[8,2,1,2,2,16,1,4]⟩,⟨[_fqr24,_fqr25,_fqr117,_fqr176,_fqr35,_fqr118,_fqr119,_fqr177],[1,1,1,2,1,1,2,4]⟩,⟨[_fqr20,_fqr35,_fqr28,_fqr233,_fqr234,_fqr162,_fqr235,_fqr177],[8,7,4,1,7,16,20,14]⟩,⟨[_fqr20,_fqr35,_fqr28,_fqr233,_fqr234,_fqr237,_fqr238,_fqr177],[8,7,4,1,7,16,20,14]⟩,⟨[_fqr20,_fqr35,_fqr296,_fqr39,_fqr9,_fqr162,_fqr297,_fqr298],[8,2,1,2,2,16,1,4]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr8,_fqr50,_fqr51,_fqr52,_fqr53,_fqr54,_fqr55,_fqr3],[1,12,1,8,16,4,32,32]⟩,⟨[_fqr2,_fqr29,_fqr158,_fqr159,_fqr13,_fqr61,_fqr160,_fqr55],[8,1,4,8,4,16,1,16]⟩,⟨[_fqr31,_fqr312,_fqr35,_fqr313,_fqr314,_fqr53,_fqr315,_fqr28,_fqr316],[6,32,30,1,20,40,10,26,80]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr16,_fqr9,_fqr22,_fqr10,_fqr23,_fqr12,_fqr18,_fqr13],[1,24774,1859865,436763,1747050,46117,281455,783171,169950,9229]⟩,⟨[_fqr4,_fqr5,_fqr16,_fqr22,_fqr56,_fqr10,_fqr18,_fqr31,_fqr13,_fqr21],[1,24774,1859865,2183813,1814877,46117,953121,1187014,9229,5629100]⟩,⟨[_fqr4,_fqr5,_fqr16,_fqr8,_fqr71,_fqr10,_fqr59,_fqr18,_fqr13,_fqr21],[8,198192,9856016,559151,17470504,368936,1255726,7624968,73832,8735260]⟩,⟨[_fqr4,_fqr5,_fqr16,_fqr9,_fqr88,_fqr89,_fqr90,_fqr12,_fqr18,_fqr13],[1,24774,1859865,2183813,1747050,46117,281455,783171,169950,9229]⟩,⟨[_fqr4,_fqr5,_fqr16,_fqr8,_fqr71,_fqr10,_fqr59,_fqr18,_fqr13,_fqr107],[2,49548,1590478,30597,4367626,92234,532313,1906242,18458,873526]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr22,_fqr165,_fqr10,_fqr18,_fqr31,_fqr13,_fqr162],[1,24774,1859865,2183813,1814877,46117,953121,1187014,9229,5629100]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr71,_fqr10,_fqr161,_fqr18,_fqr13,_fqr126,_fqr162],[4,99096,4928008,8735252,184468,627863,3812484,36916,1118302,4367630]⟩,⟨[_fqr122,_fqr5,_fqr155,_fqr9,_fqr22,_fqr10,_fqr172,_fqr18,_fqr13,_fqr3],[8,198192,3046879,9856016,7614488,368936,14878920,7624968,73832,15904780]⟩,⟨[_fqr204,_fqr5,_fqr28,_fqr9,_fqr88,_fqr89,_fqr1,_fqr18,_fqr13,_fqr21],[1,24774,1859865,2183813,3998690,46117,1187014,953121,9229,5629100]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr185,_fqr9,_fqr123,_fqr18,_fqr31,_fqr13,_fqr209],[4,99096,7439460,1999345,8735252,12918407,3812484,6223796,36916,4367625]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr22,_fqr123,_fqr249,_fqr12,_fqr13,_fqr261,_fqr145],[4,99096,1747052,6988200,261552,111505,3812484,36916,6993440,4057260]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr10,_fqr88,_fqr275,_fqr18,_fqr13,_fqr121],[1,24774,734045,2183813,46117,1747050,281455,953121,9229,61194]⟩,⟨[_fqr20,_fqr282,_fqr123,_fqr283,_fqr284,_fqr285,_fqr286,_fqr21,_fqr175],[2,1,1,1,1,2,2,4,2]⟩,⟨[_fqr208,_fqr5,_fqr185,_fqr9,_fqr89,_fqr275,_fqr291,_fqr12,_fqr13,_fqr220],[4,99096,140135,8735252,184468,1859865,17483600,3812484,36916,5240]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr185,_fqr89,_fqr275,_fqr18,_fqr13,_fqr293,_fqr294],[2,49548,1590478,30597,92234,532313,1906242,18458,4367626,3494100]⟩,⟨[_fqr322,_fqr323],[1,1]⟩,⟨[_fqr324,_fqr325],[1,1]⟩,⟨[_fqr326,_fqr327],[1,1]⟩,⟨[_fqr328,_fqr329],[1,1]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr6,_fqr16,_fqr9,_fqr10,_fqr17,_fqr12,_fqr18,_fqr13,_fqr14],[1,24774,2756230,2704230,2183813,46117,281455,783171,169950,9229,5512460]⟩,⟨[_fqr4,_fqr5,_fqr6,_fqr16,_fqr9,_fqr10,_fqr19,_fqr12,_fqr18,_fqr13,_fqr14],[1,24774,7259510,1859865,2183813,46117,281455,220261,732860,9229,14519020]⟩,⟨[_fqr4,_fqr5,_fqr6,_fqr8,_fqr22,_fqr10,_fqr59,_fqr12,_fqr13,_fqr60,_fqr61],[4,99096,8740492,140135,8735252,184468,1859865,3812484,36916,17480984,17483600]⟩,⟨[_fqr4,_fqr5,_fqr16,_fqr9,_fqr10,_fqr29,_fqr94,_fqr12,_fqr95,_fqr13,_fqr92],[1,24774,5348830,2183813,9164182,35171230,12607030,953121,3488965,9229,5629100]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr9,_fqr88,_fqr89,_fqr18,_fqr68,_fqr13,_fqr84,_fqr108],[1,24774,672851,2183813,3998690,1233131,953121,1187014,9229,2374028,5629100]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr9,_fqr10,_fqr29,_fqr12,_fqr94,_fqr95,_fqr13,_fqr92],[1,24774,5348830,2183813,9164182,35171230,953121,12607030,3488965,9229,5629100]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr155,_fqr22,_fqr10,_fqr161,_fqr12,_fqr13,_fqr60,_fqr61],[4,99096,8740492,140135,8735252,184468,1859865,3812484,36916,17480984,17483600]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr16,_fqr22,_fqr10,_fqr18,_fqr13,_fqr126,_fqr168,_fqr169],[1,24774,436763,1859865,2183813,46117,953121,9229,1125820,1064626,873526]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr155,_fqr22,_fqr10,_fqr172,_fqr18,_fqr31,_fqr13,_fqr60],[1,24774,436763,281455,2183813,46117,1859865,953121,795239,9229,873526]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr16,_fqr155,_fqr71,_fqr10,_fqr161,_fqr18,_fqr13,_fqr130],[2,49548,873526,1590478,30597,4367626,92234,532313,1906242,18458,1747052]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr9,_fqr10,_fqr161,_fqr110,_fqr12,_fqr13,_fqr45,_fqr14],[4,99096,5240,8735252,184468,1859865,140135,3812484,36916,17483600,10480]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr16,_fqr9,_fqr10,_fqr182,_fqr12,_fqr18,_fqr13,_fqr14],[1,24774,2756230,2704230,2183813,46117,281455,783171,169950,9229,5512460]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr16,_fqr9,_fqr10,_fqr183,_fqr12,_fqr18,_fqr13,_fqr14],[1,24774,7259510,1859865,2183813,46117,281455,220261,732860,9229,14519020]⟩,⟨[_fqr184,_fqr5,_fqr28,_fqr185,_fqr9,_fqr88,_fqr89,_fqr0,_fqr186,_fqr18,_fqr13],[1,24774,1859865,281455,2183813,1747050,46117,1064626,218210,953121,9229]⟩,⟨[_fqr184,_fqr5,_fqr28,_fqr9,_fqr88,_fqr89,_fqr192,_fqr193,_fqr12,_fqr13,_fqr197],[1,24774,1859865,2183813,1747050,46117,111505,218210,953121,9229,679800]⟩,⟨[_fqr184,_fqr5,_fqr185,_fqr9,_fqr10,_fqr198,_fqr193,_fqr12,_fqr18,_fqr13,_fqr3],[4,99096,139480,8735252,184468,1859865,872840,3807244,5240,36916,17470500]⟩,⟨[_fqr184,_fqr5,_fqr28,_fqr71,_fqr10,_fqr198,_fqr1,_fqr193,_fqr18,_fqr13,_fqr21],[8,198192,7619412,17470504,368936,1814877,2236604,1745680,7624968,73832,8735260]⟩,⟨[_fqr184,_fqr5,_fqr28,_fqr9,_fqr10,_fqr29,_fqr201,_fqr193,_fqr12,_fqr18,_fqr13],[1,24774,1859865,2183813,46117,7259510,281455,218210,220261,732860,9229]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr185,_fqr22,_fqr239,_fqr18,_fqr95,_fqr13,_fqr237,_fqr223],[8,198192,18738332,651385,17470504,1163492,7624968,3859412,73832,8735260,7718824]⟩,⟨[_fqr208,_fqr5,_fqr251,_fqr9,_fqr123,_fqr249,_fqr12,_fqr13,_fqr207,_fqr252,_fqr253],[4,99096,18033660,8735252,7390542,1999345,3812484,36916,557920,140790,36067320]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr22,_fqr123,_fqr259,_fqr249,_fqr260,_fqr13,_fqr130],[1,24774,734045,436763,1747050,1079703,1014315,281455,61194,9229,2028630]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr89,_fqr249,_fqr128,_fqr12,_fqr35,_fqr13,_fqr130],[16,396384,15801980,34941008,7068312,3488965,20286300,15249936,4505280,147664,40572600]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr89,_fqr263,_fqr128,_fqr12,_fqr35,_fqr13,_fqr130],[3,74322,5579595,6551439,6558756,697793,2931440,2859363,21778530,27687,5862880]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr10,_fqr12,_fqr95,_fqr35,_fqr13,_fqr272,_fqr273],[1,24774,5348830,2183813,2186252,953121,3488965,7259510,9229,6977930,5629100]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr22,_fqr10,_fqr249,_fqr12,_fqr68,_fqr13,_fqr169,_fqr273],[2,49548,1770390,2597236,93440,534883,1906242,1580198,18458,3160396,560540]⟩,⟨[_fqr208,_fqr5,_fqr185,_fqr9,_fqr10,_fqr88,_fqr18,_fqr68,_fqr13,_fqr274,_fqr168],[2,49548,190937,4367626,3811964,21348804,1906242,3719730,18458,7439460,10312658]⟩,⟨[_fqr208,_fqr5,_fqr251,_fqr185,_fqr9,_fqr89,_fqr275,_fqr12,_fqr18,_fqr13,_fqr253],[4,99096,17470500,139480,8735252,184468,1859865,3807244,5240,36916,34941000]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr22,_fqr89,_fqr275,_fqr259,_fqr260,_fqr13,_fqr130],[1,24774,734045,436763,1747050,46117,281455,1014315,61194,9229,2028630]⟩,⟨[_fqr208,_fqr5,_fqr80,_fqr28,_fqr22,_fqr89,_fqr18,_fqr31,_fqr13,_fqr292,_fqr14],[1,24774,5629100,1859865,3998690,46117,953121,1187014,9229,1814877,11258200]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr28,_fqr185,_fqr22,_fqr89,_fqr275,_fqr18,_fqr13,_fqr169],[2,49548,873526,1590478,30597,4367626,92234,532313,1906242,18458,1747052]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr28,_fqr71,_fqr89,_fqr275,_fqr18,_fqr31,_fqr13,_fqr130],[1,24774,436763,734045,2183813,46117,281455,953121,61194,9229,873526]⟩]
private theorem _fqk9:FQ.allOk 10 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr8,_fqr9,_fqr33,_fqr93,_fqr18,_fqr68,_fqr31,_fqr13,_fqr92],[4,99096,5719075,8735252,72434087,26686005,3812484,7439460,43421096,36916,14878920]⟩]
private theorem _fqk10:FQ.allOkB 4294967296 10 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr9,_fqr10,_fqr29,_fqr90,_fqr30,_fqr12,_fqr68,_fqr13,_fqr92],[13,322062,28389569,24777766,387023430,5348830,82154790,12390573,24178245,119977,48356490]⟩,⟨[_fqr4,_fqr5,_fqr6,_fqr22,_fqr10,_fqr90,_fqr59,_fqr12,_fqr13,_fqr60,_fqr61],[28,693672,62304524,61146764,1291276,1121080,13019055,26687388,258412,124609048,125187900]⟩,⟨[_fqr122,_fqr5,_fqr155,_fqr9,_fqr10,_fqr29,_fqr30,_fqr18,_fqr68,_fqr13,_fqr92],[12,297288,6301951,26205756,22871784,531917288,103126580,11437452,22318380,110748,44636760]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr89,_fqr239,_fqr262,_fqr128,_fqr12,_fqr13,_fqr130],[104,2576496,219335835,227116552,115723328,19275095,8636625,27192000,99124584,959816,54384000]⟩]
private theorem _fqk11:FQ.allOkB 281474976710656 10 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[4,99096,5240,17483600,140135,8735252,184468,1859865,3812484,36916,10480,34967200]⟩,⟨[_fqr4,_fqr5,_fqr6,_fqr7,_fqr9,_fqr10,_fqr90,_fqr59,_fqr12,_fqr13,_fqr14,_fqr15],[28,693672,1157760,125187900,61146764,1291276,1121080,13019055,26687388,258412,2315520,250375800]⟩,⟨[_fqr122,_fqr5,_fqr9,_fqr88,_fqr89,_fqr132,_fqr133,_fqr12,_fqr68,_fqr13,_fqr134,_fqr135],[1,24774,2183813,1747050,1905982,1971370,3719730,953121,1859865,9229,7439460,6759660]⟩,⟨[_fqr122,_fqr5,_fqr9,_fqr88,_fqr89,_fqr132,_fqr133,_fqr12,_fqr68,_fqr13,_fqr142,_fqr143],[1,24774,2183813,1747050,1905982,1971370,3719730,953121,1859865,9229,7439460,6759660]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr9,_fqr123,_fqr88,_fqr144,_fqr12,_fqr95,_fqr13,_fqr145,_fqr146],[1,24774,1971370,2183813,65388,1747050,223010,953121,111505,9229,1125820,446020]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr9,_fqr88,_fqr89,_fqr132,_fqr133,_fqr12,_fqr68,_fqr13,_fqr147],[1,24774,1689915,2183813,1747050,216067,281455,339900,953121,169950,9229,679800]⟩,⟨[_fqr122,_fqr5,_fqr9,_fqr88,_fqr89,_fqr133,_fqr12,_fqr68,_fqr13,_fqr134,_fqr148,_fqr149],[1,24774,2183813,3718420,1905982,3719730,953121,1859865,9229,7439460,140135,4928425]⟩,⟨[_fqr122,_fqr5,_fqr22,_fqr10,_fqr161,_fqr133,_fqr12,_fqr68,_fqr13,_fqr69,_fqr126,_fqr171],[8,198192,17470504,9109428,1534607,17480984,7624968,8740492,73832,8735260,1121080,34961968]⟩,⟨[_fqr184,_fqr5,_fqr28,_fqr9,_fqr88,_fqr89,_fqr192,_fqr193,_fqr179,_fqr13,_fqr134,_fqr196],[1,24774,1859865,2183813,1747050,46117,1064626,218210,953121,9229,1906242,3132684]⟩,⟨[_fqr204,_fqr5,_fqr202,_fqr22,_fqr10,_fqr203,_fqr133,_fqr12,_fqr68,_fqr13,_fqr171,_fqr69],[8,198192,1814877,17470504,15247856,12276856,29757840,7624968,14878920,73832,59515680,8735260]⟩,⟨[_fqr208,_fqr5,_fqr80,_fqr9,_fqr123,_fqr88,_fqr18,_fqr83,_fqr13,_fqr216,_fqr217,_fqr84],[4,99096,25207804,8735252,5553815,45752600,3812484,7439460,36916,14878920,4392581,50415608]⟩,⟨[_fqr208,_fqr5,_fqr178,_fqr28,_fqr9,_fqr123,_fqr18,_fqr64,_fqr13,_fqr221,_fqr222,_fqr223],[1,24774,3998690,6301951,2183813,174144,953121,4442086,9229,1407275,8884172,7997380]⟩,⟨[_fqr208,_fqr5,_fqr178,_fqr28,_fqr22,_fqr18,_fqr64,_fqr31,_fqr13,_fqr162,_fqr236,_fqr222],[1,24774,1814877,1905982,2183813,953121,46117,1233131,9229,5629100,3629754,92234]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr28,_fqr185,_fqr71,_fqr239,_fqr18,_fqr64,_fqr13,_fqr222,_fqr130],[4,99096,1747052,10679455,107311,8735252,1018509,3812484,3239995,36916,6479990,3494104]⟩,⟨[_fqr208,_fqr5,_fqr185,_fqr9,_fqr10,_fqr88,_fqr133,_fqr12,_fqr68,_fqr13,_fqr171,_fqr243],[1,24774,281455,2183813,1905982,1747050,3719730,953121,1859865,9229,7439460,1971370]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr22,_fqr89,_fqr239,_fqr133,_fqr12,_fqr68,_fqr13,_fqr171,_fqr246],[1,24774,436763,1747050,7820092,1971370,3719730,953121,1859865,9229,7439460,1689915]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr123,_fqr88,_fqr133,_fqr12,_fqr68,_fqr13,_fqr171,_fqr145,_fqr248],[3,74322,6551439,4138904,21012110,11159190,2859363,5579595,27687,22318380,5348830,9856850]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr123,_fqr249,_fqr133,_fqr12,_fqr68,_fqr13,_fqr207,_fqr250,_fqr171],[4,99096,8735252,2882127,1999345,36067320,3812484,18033660,36916,18591580,4367625,72134640]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr89,_fqr262,_fqr133,_fqr12,_fqr68,_fqr13,_fqr171,_fqr248],[8,198192,6493090,17470504,2970996,3629755,38550190,7624968,19275095,73832,77100380,27562300]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr89,_fqr263,_fqr133,_fqr12,_fqr68,_fqr35,_fqr13,_fqr171,_fqr248],[3,74322,6551439,6558756,1069766,11159190,2859363,5579595,21778530,27687,22318380,4508020]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr10,_fqr239,_fqr262,_fqr133,_fqr12,_fqr68,_fqr13,_fqr142],[8,198192,16139895,17470504,8483456,1378115,873525,2719200,7624968,1359600,73832,5438400]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr10,_fqr263,_fqr133,_fqr12,_fqr68,_fqr35,_fqr13,_fqr142],[1,24774,1127005,2183813,2186252,281455,1465720,953121,732860,7259510,9229,2931440]⟩,⟨[_fqr208,_fqr5,_fqr80,_fqr28,_fqr9,_fqr89,_fqr18,_fqr83,_fqr13,_fqr216,_fqr84,_fqr116],[3,74322,14513272,4392581,6551439,1325365,2859363,1187014,27687,2374028,29026544,16744126]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr22,_fqr89,_fqr133,_fqr12,_fqr68,_fqr13,_fqr171,_fqr145,_fqr243],[1,24774,436763,1747050,1905982,3719730,953121,1859865,9229,7439460,1125820,1971370]⟩,⟨[_fqr208,_fqr5,_fqr185,_fqr9,_fqr22,_fqr89,_fqr275,_fqr290,_fqr133,_fqr68,_fqr13,_fqr171],[4,99096,140135,1747052,6988200,3681188,985685,3812484,6993440,3496720,36916,13986880]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr71,_fqr275,_fqr12,_fqr62,_fqr18,_fqr83,_fqr13,_fqr317,_fqr318],[88,2180112,63082190,192175544,24515745,1174598,6581246,82700050,2522950,812152,11627146,13162492]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr28,_fqr22,_fqr89,_fqr275,_fqr179,_fqr260,_fqr13,_fqr60,_fqr171],[1,24774,436763,734045,2183813,46117,281455,1014315,61194,9229,873526,2028630]⟩]
private theorem _fqk12:FQ.allOk 11 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr16,_fqr8,_fqr22,_fqr33,_fqr59,_fqr62,_fqr63,_fqr18,_fqr64,_fqr13,_fqr65],[64,1585536,78848128,6657023,139764032,23254292,12229623,17470520,34941040,60999744,8735260,590656,69882080]⟩,⟨[_fqr4,_fqr5,_fqr16,_fqr22,_fqr10,_fqr66,_fqr67,_fqr12,_fqr18,_fqr68,_fqr13,_fqr69,_fqr70],[4,99096,5624583,8735252,5629099,3629754,7259508,696575,3115909,1814877,36916,18886646,14519016]⟩,⟨[_fqr4,_fqr5,_fqr9,_fqr33,_fqr90,_fqr98,_fqr30,_fqr99,_fqr12,_fqr68,_fqr13,_fqr92,_fqr100],[26,644124,56779138,143956183,10697660,193511715,164309580,387023430,24781146,48356490,239954,290224695,774046860]⟩,⟨[_fqr122,_fqr5,_fqr9,_fqr123,_fqr88,_fqr124,_fqr67,_fqr12,_fqr83,_fqr13,_fqr125,_fqr126,_fqr127],[3,74322,6551439,4138904,21012110,9856850,11159190,2859363,5579595,27687,19713700,5348830,22318380]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr9,_fqr89,_fqr128,_fqr129,_fqr12,_fqr64,_fqr35,_fqr13,_fqr130,_fqr131],[1,24774,5348830,2183813,2186252,5629100,6977930,953121,3488965,7259510,9229,11258200,13955860]⟩,⟨[_fqr122,_fqr5,_fqr155,_fqr9,_fqr33,_fqr98,_fqr30,_fqr99,_fqr18,_fqr68,_fqr13,_fqr92,_fqr100],[12,297288,6301951,26205756,110107538,132979322,103126580,265958644,11437452,22318380,110748,177616082,531917288]⟩,⟨[_fqr122,_fqr5,_fqr16,_fqr9,_fqr22,_fqr10,_fqr66,_fqr67,_fqr12,_fqr68,_fqr13,_fqr181,_fqr21],[3,74322,3439460,3115909,3435530,6558756,4280270,8560540,2859363,2140135,27687,17121080,12607030]⟩,⟨[_fqr184,_fqr5,_fqr185,_fqr9,_fqr22,_fqr10,_fqr0,_fqr186,_fqr67,_fqr18,_fqr83,_fqr13,_fqr127],[1,24774,281455,436763,1747050,1905982,2924491,218210,3719730,953121,1859865,9229,7439460]⟩,⟨[_fqr184,_fqr5,_fqr22,_fqr56,_fqr10,_fqr193,_fqr67,_fqr12,_fqr18,_fqr83,_fqr13,_fqr127,_fqr21],[1,24774,2183813,1814877,1905982,218210,3719730,672851,280270,1859865,9229,7439460,5629100]⟩,⟨[_fqr184,_fqr5,_fqr22,_fqr199,_fqr10,_fqr198,_fqr193,_fqr67,_fqr12,_fqr18,_fqr83,_fqr13,_fqr127],[1,24774,2183813,436763,780162,281455,218210,1468090,672851,280270,734045,9229,2936180]⟩,⟨[_fqr184,_fqr5,_fqr28,_fqr9,_fqr10,_fqr29,_fqr200,_fqr193,_fqr67,_fqr12,_fqr83,_fqr13,_fqr127],[1,24774,2534280,2183813,216067,2756230,281455,218210,339900,953121,169950,9229,679800]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr28,_fqr9,_fqr229,_fqr18,_fqr230,_fqr31,_fqr13,_fqr231,_fqr14,_fqr232],[1,24774,7259510,7535082,2183813,5629100,953121,5675217,1233131,9229,11350434,14519020,11258200]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr22,_fqr123,_fqr249,_fqr67,_fqr12,_fqr83,_fqr13,_fqr207,_fqr130,_fqr127],[1,24774,436763,2183813,65388,281455,2028630,953121,1014315,9229,280270,873526,4057260]⟩,⟨[_fqr208,_fqr5,_fqr28,_fqr9,_fqr10,_fqr128,_fqr129,_fqr12,_fqr64,_fqr35,_fqr13,_fqr130,_fqr131],[1,24774,5348830,2183813,2186252,5629100,6977930,953121,3488965,7259510,9229,11258200,13955860]⟩,⟨[_fqr208,_fqr5,_fqr9,_fqr88,_fqr239,_fqr124,_fqr67,_fqr12,_fqr83,_fqr13,_fqr267,_fqr268,_fqr145],[1,24774,2183813,6215674,295636,2792890,3719730,953121,1859865,9229,5585780,7439460,501854]⟩]
private theorem _fqk13:FQ.allOk 12 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr122,_fqr5,_fqr178,_fqr22,_fqr10,_fqr179,_fqr82,_fqr12,_fqr75,_fqr13,_fqr171,_fqr180,_fqr108,_fqr125],[1,24774,1814877,2183813,1905982,280270,3719730,672851,1859865,9229,560540,7439460,5629100,3629754]⟩,⟨[_fqr122,_fqr5,_fqr6,_fqr22,_fqr10,_fqr161,_fqr81,_fqr82,_fqr12,_fqr83,_fqr13,_fqr130,_fqr85,_fqr3],[2,49548,4370246,4367626,933044,859865,560540,1121080,1906242,280270,18458,8740492,2242160,6499640]⟩,⟨[_fqr184,_fqr5,_fqr9,_fqr88,_fqr89,_fqr192,_fqr193,_fqr194,_fqr82,_fqr12,_fqr75,_fqr13,_fqr180,_fqr195],[1,24774,2183813,1747050,1905982,281455,218210,1689915,3719730,2643036,1859865,9229,7439460,3379830]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr28,_fqr22,_fqr89,_fqr129,_fqr320,_fqr18,_fqr64,_fqr13,_fqr60,_fqr321,_fqr231],[1,24774,9443323,6301951,2183813,1233131,14513272,5629100,953121,4442086,9229,18886646,11258200,29026544]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr185,_fqr22,_fqr89,_fqr194,_fqr82,_fqr12,_fqr75,_fqr13,_fqr60,_fqr222,_fqr180],[1,24774,436763,281455,2183813,1905982,1971370,3719730,2924491,1859865,9229,873526,3942740,7439460]⟩]
private theorem _fqk14:FQ.allOk 13 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr80,_fqr16,_fqr22,_fqr10,_fqr81,_fqr82,_fqr12,_fqr83,_fqr13,_fqr84,_fqr85,_fqr86,_fqr87],[4,99096,18886646,5624583,8735252,5629099,3629754,7259508,696575,1814877,36916,37773292,14519016,6231818,3115909]⟩,⟨[_fqr208,_fqr5,_fqr80,_fqr9,_fqr89,_fqr194,_fqr257,_fqr74,_fqr12,_fqr258,_fqr13,_fqr195,_fqr84,_fqr181,_fqr86],[1,24774,3629755,2183813,3905327,1719075,1999345,3719730,2672196,1859865,9229,3438150,7259510,3998690,7439460]⟩,⟨[_fqr208,_fqr5,_fqr6,_fqr9,_fqr89,_fqr194,_fqr257,_fqr74,_fqr12,_fqr258,_fqr13,_fqr86,_fqr195,_fqr181,_fqr14],[1,24774,7259510,2183813,7535082,5348830,5629100,3719730,6301951,1859865,9229,7439460,10697660,11258200,14519020]⟩]
private theorem _fqk15:FQ.allOk 14 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr4,_fqr5,_fqr6,_fqr72,_fqr9,_fqr10,_fqr73,_fqr74,_fqr12,_fqr75,_fqr13,_fqr14,_fqr76,_fqr77,_fqr78,_fqr79],[1,24774,3440770,1909370,2183813,5625712,3719730,7439460,4392581,1859865,9229,6881540,3818740,14878920,6878920,3439460]⟩]
private theorem _fqk16:FQ.allOk 15 _fqc16=true:=by decide +kernel
end _FQCerts


set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace.Jet60
set_option maxRecDepth 7000
set_option maxHeartbeats 12500000
private theorem rowLater68_0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))+6494277:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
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
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+16 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+13 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+20 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+13 := by clear * - pol;omega
 have f23 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-a ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H+(16) := by clear * - pol;omega
 have f27 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f28 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f29 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f32 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f33 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f34 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f36 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f37 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))+6494277) := by clear * - bad64;omega
 rcases f22 with f22|f22
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f22 hh2
   ·rcases lt_or_ge (ρ/2) (0) with hh3|hh3
    ·rcases f21 with f21|f21|f21|f21
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f21 f22
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 0 bad f10 f11.1 f12.2 f14 f15 f19.2 f21 f4.2 f9 hh2 hh3
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 0 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 1 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh2
    ·rcases f23 with f23|f23|f23
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f23 hh2
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 bad f10 f13 f15 f16 f19.2 f23 f4.2 f5 f9
     ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh5|hh5
      ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f37 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f37 f6.1 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f22 f37 f7
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f11.1 f14 f20.2 f37 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f11.1 f13 f19.2 f37 f6.1 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f11.1 f13 f14 f20.2 f37 f6.1 f7 hh2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f29.2 f37 hh5
       ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f36 hh2
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f36 f6.1 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 f14 f22 f36 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 f11.1 f14 f20.2 f36 f7 hh2
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 f11.1 f13 f19.2 f36 f6.1 f7 hh2
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 f11.1 f13 f14 f20.2 f36 f6.1 f7 hh2
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 f27.2 f36 f37 hh5
        ·rcases lt_or_ge ρ (1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 f14 f20.2 f23 f36 f37 f6.1 hh5 hh8
         ·rcases f17 with f17|f17|f17
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 bad f10 f13 f16 f17 f19.2 f5 f7 f9 hh8
          ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh10
           ·rcases lt_or_ge ρ (2) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 2 bad f10 f11.1 f14 f16 f19.2 f23 f4.2 f9 hh10 hh11
            ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 0 bad f10 f13 f14 f16 f20.2 f23 f36 f37 f5 f6.1 f9 hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 1 bad f10 f13 f16 f19.2 f27.1 f29.1 f4.2 f5 f6.2 f9 hh11 hh12
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 2 bad f10 f13 f14 f17 f19.2 f23 f5 f9 hh8
      ·have parity71 : 0 ≤ a - 2 * (a / 2) - a % 2 ∧ 0 ≤ -(a - 2 * (a / 2) - a % 2) := by omega
       rcases lt_or_ge (a/2) (1) with ht0|ht0
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk16 0 bad f10 f11.1 f12.1 f15 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh2 hh3 hh5 ht0 parity71.2
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 0 bad f10 f12.1 f13 f16 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh3 hh5 ht0 parity71.1
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 3 bad f10 f13 f15 f20.1 f20.2 f22 f4.2 f5 f9
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh2
   ·rcases f23 with f23|f23|f23
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f23 hh2
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 bad f10 f13 f15 f16 f19.2 f23 f4.2 f5 f9
    ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (5) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 2 f11.1 f13 f14 f20.2 f6.1 f7 hh2 hh4
     ·rcases lt_or_ge (ρ/2) (0) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 1 bad f10 f11.1 f12.2 f15 f19.2 f22 f23 f4.2 f9 hh2 hh5
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh6|hh6
       ·rcases f37 with f37|f37|f37|f37|f37|f37|f37|f37
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f37 hh2
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f37 f6.1 f7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 0 bad f10 f15 f19.2 f20.1 f22 f37 f4.2 f6.2 f9 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk10 0 bad f10 f14 f15 f20.2 f37 f5 f6.2 f7 f9 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 3 bad f10 f13 f15 f19.2 f20.1 f37 f4.2 f6.1 f9 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f37 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f29.2 f37 hh6
        ·rcases f36 with f36|f36|f36|f36|f36|f36|f36|f36
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f36
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 f13 f20.2 f36 f6.1 f7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 2 bad f10 f15 f20.2 f22 f27.2 f36 f37 f4.2 f6.2 f9 hh4 hh6
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk10 0 bad f10 f14 f15 f20.2 f36 f5 f6.2 f7 f9 hh4
         ·clear * - bad f0 f1 f10 f13 f15 f19 f27 f28 f33 f34 f36 f37 f4 f6 f9 hh4 hh6;omega
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f36 hh4
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 f27.2 f36 f37 hh6
         ·rcases lt_or_ge τ (3) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 3 f20.2 f36 f37 hh4 hh6 hh9
          ·rcases lt_or_ge (τ/2) (2) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 4 f11.2 hh10 hh9
           ·rcases f17 with f17|f17|f17
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f11.1 f17 hh10
            ·rcases lt_or_ge (τ/2) (3) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh12
             ·rcases lt_or_ge ρ (2) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 1 bad f10 f11.1 f16 f19.2 f22 f23 f4.2 f9 hh12 hh13
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 0 bad f10 f13 f14 f16 f20.2 f23 f36 f37 f5 f6.1 f9 hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 1 bad f10 f13 f16 f19.2 f27.1 f29.1 f4.2 f5 f6.2 f9 hh13 hh14
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 4 bad f10 f13 f14 f17 f19.2 f23 f5 f9 hh9
       ·have parity71 : 0 ≤ a - 2 * (a / 2) - a % 2 ∧ 0 ≤ -(a - 2 * (a / 2) - a % 2) := by omega
        rcases lt_or_ge (a/2) (1) with ht0|ht0
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk16 0 bad f10 f11.1 f12.1 f15 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh2 hh5 hh6 ht0 parity71.2
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 0 bad f10 f12.1 f13 f16 f19.2 f27.1 f29.1 f4.2 f6.2 f9 hh5 hh6 ht0 parity71.1

private theorem rowLater68_1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))+3136755:=by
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
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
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
 have f13 : 0 ≤ H+1 := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ)+8 := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+12 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+11 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+15 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+11 := by clear * - pol;omega
 have f26 : 0 ≤ (8*a+20*ρ-8*τ)+7 ∨ 0 ≤ H-a-1 ∧ 0 ≤ τ-1 := by clear * - d pos;omega
 have f31 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f32 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f33 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f34 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f35 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f38 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f39 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f40 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f42 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f43 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))+3136755) := by clear * - bad64;omega
 rcases lt_or_ge t (0) with hh1|hh1
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 1 f13 f19.1 f6.1 f7 hh1
 ·rcases f20 with f20|f20
  ·rcases f26 with f26|f26
   ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh5|hh5
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f26 hh5
    ·rcases lt_or_ge ρ (0) with hh6|hh6
     ·rcases lt_or_ge (a/2) (1) with hh7|hh7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 2 f3.1 f4.2 f8 hh5 hh6 hh7
      ·rcases lt_or_ge t (1) with hh8|hh8
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 f13 f19.1 f3.2 f4.1 f6.1 hh7 hh8
       ·rcases lt_or_ge (t/2) (1) with hh9|hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f32.2 hh8 hh9
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh10|hh10
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 3 bad f10 f15 f19.1 f20.1 f31.2 f32.1 f4.2 f6.2 f9 hh10 hh5 hh9
         ·rcases lt_or_ge (t/2) (2) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 4 bad f10 f13 f15 f20.2 f31.1 f32.2 f4.2 f6.1 f8 f9 hh10 hh11
          ·rcases f22 with f22|f22
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
           ·rcases lt_or_ge (2*a+5*ρ-2*τ) (0) with hh13|hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 2 bad f10 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh11 hh13
            ·rcases lt_or_ge ρ (-3) with hh14|hh14
             ·rcases lt_or_ge (a/2) (5) with hh15|hh15
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 3 f3.1 f4.2 f8 hh13 hh14 hh15
              ·rcases lt_or_ge t (5) with hh16|hh16
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 f13 f19.1 f3.2 f4.1 f6.1 hh15 hh16
               ·rcases lt_or_ge (t/2) (3) with hh17|hh17
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 f32.2 hh16 hh17
                ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh19|hh19
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 3 bad f10 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh17 hh19
                 ·rcases lt_or_ge (t/2) (4) with hh20|hh20
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 4 bad f10 f13 f15 f19.1 f20.1 f32.2 f4.2 f6.1 f9 hh19 hh20
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 5 bad f10 f13 f15 f20.1 f20.2 f22 f32.1 f4.2 f6.2 f9 hh20
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 6 bad f10 f15 f20.1 f20.2 f32.1 f4.2 f6.2 f9 hh11 hh13 hh14
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 4 bad f10 f13 f15 f20.1 f20.2 f5 f6.2 f9 hh1 hh6
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f26.2
  ·rcases lt_or_ge (τ/2) (1) with hh4|hh4
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh4
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (6) with hh5|hh5
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 4 f11.1 f14 f20.2 f7 hh4 hh5
    ·rcases f21 with f21|f21|f21|f21
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f21 hh4
     ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (5) with hh7|hh7
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 4 f11.1 f13 f19.2 f6.1 f7 hh4 hh5 hh7
      ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (0) with hh8|hh8
       ·rcases f43 with f43|f43|f43|f43|f43|f43|f43|f43
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 f11.1 f43 hh4
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f43 hh1
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 2 bad f10 f14 f15 f19.2 f20.1 f43 f5 f6.2 f9 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f43 hh5
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 5 bad f10 f13 f15 f19.2 f20.1 f4.2 f43 f6.1 f9 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f43 hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 f35.2 f43 hh8
        ·rcases f42 with f42|f42|f42|f42|f42|f42|f42|f42
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f42
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 2 f42 hh1
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 5 bad f10 f14 f15 f20.2 f33.2 f42 f43 f5 f6.2 f9 hh7 hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 f42 hh5
         ·clear * - bad f0 f1 f10 f13 f15 f19 f33 f34 f39 f4 f40 f42 f43 f6 f9 hh7 hh8;omega
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 1 f42 hh7
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 f33.2 f42 f43 hh8
         ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 f11.2 f20.2 f42 f43 hh1 hh11 hh5 hh8
          ·rcases f17 with f17|f17|f17
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f11.1 f17 hh11
           ·rcases lt_or_ge (τ/2) (3) with hh13|hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh13
            ·rcases lt_or_ge ρ (2) with hh15|hh15
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 6 bad f10 f11.1 f14 f16 f19.2 f21 f4.2 f9 hh13 hh15
             ·rcases f26 with f26|f26
              ·rcases lt_or_ge (2*a+5*ρ-2*τ) (-1) with hh18|hh18
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 f26 hh18
               ·rcases lt_or_ge a (1) with hh19|hh19
                ·rcases lt_or_ge ρ (3) with hh20|hh20
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 2 f11.1 hh13 hh18 hh19 hh20
                 ·rcases f18 with f18|f18|f18
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 5 bad f10 f13 f16 f18 f19.2 f5 f7 f9 hh20
                  ·rcases lt_or_ge (τ/2) (5) with hh22|hh22
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 f11.2 f18 hh22
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 7 bad f10 f11.1 f13 f16 f19.2 f5 f9 hh18 hh19 hh22
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 6 bad f10 f13 f18 f19.2 f21 f5 f9 hh18 hh20
                ·rcases lt_or_ge t (1) with hh20|hh20
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 3 f13 f20.2 f6.1 hh19 hh20
                 ·rcases lt_or_ge (t/2) (1) with hh21|hh21
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f32.2 hh20 hh21
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 7 bad f10 f16 f19.2 f21 f32.1 f4.2 f6.2 f9 hh15 hh18 hh21
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 8 bad f10 f11.1 f14 f16 f19.2 f26.1 f5 f7 f9 hh13
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 9 bad f10 f11.1 f13 f14 f17 f19.2 f21 f5 f9 hh11
       ·rcases lt_or_ge ρ (1) with hh9|hh9
        ·rcases f26 with f26|f26
         ·rcases lt_or_ge (a/2) (1) with hh11|hh11
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 f11.1 f26 f3.1 f4.2 hh11 hh4 hh9
          ·rcases lt_or_ge (t/2) (1) with hh12|hh12
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 5 f13 f20.2 f3.2 f32.2 f4.1 f6.1 hh11 hh12
           ·rcases lt_or_ge ρ (0) with hh13|hh13
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 10 bad f10 f11.1 f15 f19.2 f21 f26 f4.2 f9 hh13 hh4
            ·rcases lt_or_ge (τ/2) (2) with hh14|hh14
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 0 bad f10 f11.2 f16 f19.2 f3.2 f32.1 f4.2 f6.2 f9 hh11 hh12 hh13 hh14
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 1 bad f10 f11.1 f16 f19.2 f21 f33.1 f35.1 f4.2 f6.2 f9 hh14 hh8 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 7 bad f10 f14 f15 f16 f19.2 f26.1 f5 f9 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 6 bad f10 f13 f15 f16 f19.2 f33.1 f35.1 f4.2 f6.2 f9 hh8 hh9
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 11 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 12 bad f10 f11.1 f13 f15 f19.2 f21 f4.2 f5 f9 hh4

private theorem rowLater68_2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.double63
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f2 : 0 ≤ (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ) ∧ 0 ≤ -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)) := by omega
 have f3 : 0 ≤ (a%2)-a+2*(a/2) ∧ 0 ≤ -((a%2)-a+2*(a/2)) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f7 : 0 ≤ a := by clear * - ha;omega
 have f9 : 0 ≤ i := by clear * - hn;omega
 have f10 : 0 ≤ m := by clear * - mn;omega
 have f13 : 0 ≤ H := by clear * - mh;omega
 have f14 : 0 ≤ (8*a+20*ρ-8*τ) := by clear * - d;omega
 have f15 : 0 ≤ (excess65 2 τ) := by unfold excess65;split_ifs <;> omega
 have f16 : 0 ≤ (excess65 2 τ)-τ+2 := by unfold excess65;split_ifs <;> omega
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - hy;split_ifs at hy <;> omega
 have f20 : 0 ≤ -τ ∧ 0 ≤ -y ∨ 0 ≤ τ-1 ∧ 0 ≤ y-1 := by clear * - hy;split_ifs at hy <;> omega
 have f21 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a+(-4) ∨ 0 ≤ (8*a+20*ρ-8*τ)-a-16*τ-3*H+3 ∨ 0 ≤ (8*a+20*ρ-8*τ)-3*a-32*τ+5 := by clear * - hp;omega
 have f22 : 0 ≤ τ-1 ∨ 0 ≤ (8*a+20*ρ-8*τ)-a+0 := by clear * - pol;omega
 have f26 : 0 ≤ -a ∧ 0 ≤ -(if (1:ℤ) ≤ a then (1:ℤ) else 0) ∨ 0 ≤ a-1 ∧ 0 ≤ (if (1:ℤ) ≤ a then (1:ℤ) else 0)-1 ∧ 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f27 : 0 ≤ 1-(if (1:ℤ) ≤ a then (1:ℤ) else 0) := by split_ifs <;> omega
 have f36 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))-218210*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0) := by clear * - bad64;omega
 rcases f26 with f26|f26
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 13 bad f10 f13 f14 f15 f20.1 f20.2 f26.1 f26.2 f5 f9
  ·rcases lt_or_ge (t/2) (1) with hh4|hh4
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 5 f13 f20.2 f36.2 f6.1 f7 hh4
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 7 bad f10 f14 f15 f16 f19.2 f26.1 f26.2 f36.1 f5 f6.2 f9 hh4
 ·rcases lt_or_ge (t/2) (1) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 6 f13 f19.1 f26.1 f36.2 f6.1 hh1
  ·rcases f20 with f20|f20
   ·rcases f22 with f22|f22
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 f20.1 f22
    ·rcases lt_or_ge (a/2) (2) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 2 bad f10 f15 f20.1 f20.2 f22 f27 f3.1 f36.1 f4.2 f6.2 f9 hh1 hh4
     ·rcases lt_or_ge (2*a+5*ρ-2*τ) (2) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 8 bad f10 f13 f15 f20.1 f20.2 f22 f27 f3.2 f9 hh4 hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 14 bad f10 f13 f15 f20.1 f20.2 f22 f27 f4.2 f9 hh5
   ·rcases f21 with f21|f21|f21|f21
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 f20.1 f21
    ·rcases lt_or_ge ρ (1) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 15 bad f10 f14 f15 f19.2 f21 f27 f4.2 f5 f9 hh4
     ·rcases f17 with f17|f17|f17
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 8 bad f10 f16 f17 f19.2 f27 f36.1 f4.2 f5 f6.2 f9 hh1 hh4
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 9 bad f10 f16 f17 f19.2 f21 f27 f36.1 f4.2 f5 f6.2 f9 hh1
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 16 bad f10 f13 f17 f19.2 f21 f26.1 f26.2.2 f5 f9 hh4
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 10 bad f10 f13 f15 f19.2 f20.1 f21 f27 f36.1 f4.2 f6.2 f9 hh1
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 17 bad f10 f13 f15 f19.2 f20.1 f21 f27 f4.2 f5 f9

private theorem rowLater68_3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))-4145881:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0 : 0 ≤ (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ ∧ 0 ≤ -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ) := by omega
 have f4 : 0 ≤ (a%2) ∧ 0 ≤ 1-(a%2) := by omega
 have f5 : 0 ≤ a-(a%2) := by clear * - ha;omega
 have f6 : 0 ≤ 2*t-a-H-y ∧ 0 ≤ -(2*t-a-H-y) := by clear * - tt0;omega
 have f8 : 0 ≤ τ := by clear * - ht;omega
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
 have f25 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 by_contra! bad64
 have bad : 0 ≤ -1-(281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))-4145881) := by clear * - bad64;omega
 rcases lt_or_ge ρ (1) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 f14 f22.2 f8 hh0
 ·rcases f20 with f20|f20
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 8 bad f10 f13 f15 f20.1 f20.2 f22.1 f5 f9 hh0
  ·rcases lt_or_ge (τ/2) (1) with hh2|hh2
   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 f11.2 f20.1 hh2
   ·rcases lt_or_ge (t/2) (1) with hh3|hh3
    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 7 f13 f20.2 f22.1 f25.2 f6.1 hh3
    ·rcases lt_or_ge ρ (2) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 4 f11.1 f14 f22.2 hh2 hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 9 bad f10 f14 f16 f19.2 f22.2 f25.1 f4.2 f6.2 f9 hh3 hh4

private theorem rowLater68_4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:2 ≤ j) :
 0  ≤  281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.exterior66
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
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
 have f17 : 0 ≤ 3-τ ∨ 0 ≤ τ-5 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f18 : 0 ≤ 7-τ ∨ 0 ≤ τ-9 ∨ 0 ≤ (excess65 2 τ)-τ := by unfold excess65;split_ifs <;> omega
 have f19 : 0 ≤ y ∧ 0 ≤ 1-y := by clear * - yl yh;omega
 have f20 : 0 ≤ -τ ∨ 0 ≤ -y := by clear * - yu;omega
 have f22 : 0 ≤ (8*a+20*ρ-8*τ)-a+3*y ∨ 0 ≤ (8*a+20*ρ-8*τ)-4*a+4*H := by clear * - pol;omega
 have f24 : 0 ≤ -τ ∨ 0 ≤ (8*a+20*ρ-8*τ)-1 ∨ 0 ≤ -(a%2) ∨ 0 ≤ -ρ-2 ∧ 0 ≤ 3*a-8*τ := by clear * - pos d;omega
 have f31 : 0 ≤ (8*a+20*ρ-8*τ)+4*H-4*a-4*y ∨ 0 ≤ (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H ∨ 0 ≤ (8*a+20*ρ-8*τ)+5*y-3*a-32*τ := by clear * - ext0;omega
 have f33 : 0 ≤ (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2) ∧ 0 ≤ -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)) := by clear * - ze;omega
 have f34 : 0 ≤ t-2*(t/2) ∧ 0 ≤ -(t-2*(t/2)) := by clear * - te;omega
 have f35 : 0 ≤ ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2) := by omega
 have f36 : 0 ≤ ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2) ∧ 0 ≤ -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)) := by omega
 have f37 : 0 ≤ (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4) ∧ 0 ≤ 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4) := by omega
 have f40 : 0 ≤ (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1) ∧ 0 ≤ -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)) := by omega
 have f41 : 0 ≤ (t+4*τ-y)-(t+4*τ-y) ∧ 0 ≤ -((t+4*τ-y)-(t+4*τ-y)) := by omega
 have f42 : 0 ≤ (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ)) ∧ 0 ≤ -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))) := by omega
 have f44 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ (a+y+ρ-2*τ)+t ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 have f45 : 0 ≤ -τ ∨ 0 ≤ -t-1 ∨ 0 ≤ 1-a-ρ-6*τ ∨ 0 ≤ -(4*a+3*y+4*ρ+1)-1 ∨ 0 ≤ -(t+4*τ-y)-1 ∨ 0 ≤ -(t+4*τ-y+(a+y+ρ-2*τ))-1 ∨ 0 ≤ ((a+y+ρ-2*τ+t)/2) ∨ 0 ≤ 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2) := by
  clear * - info lev ha;by_cases eq:EarlyReady68 a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,root1] at law
   omega
  unfold EarlyReady68 levelBudget64 at eq
  omega
 by_contra! bad64
 have bad : 0 ≤ -1-(281455*((8*a+20*ρ-8*τ))+1859865*(H)-111505*(a)-46117*(y)-1747050*(τ)+2183813*((excess65 2 τ))+9229*(i)+24774*(m)-953121*((a%2))+0) := by clear * - bad64;omega
 rcases lt_or_ge (4*a+3*y+4*ρ+1) (2) with hh0|hh0
 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 9 bad f10 f13 f14 f15 f19.1 f5 f7 f9 hh0
 ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (1) with hh1|hh1
  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 f13 f14 f6.1 f7 f8 hh0 hh1
  ·rcases f22 with f22|f22
   ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (4) with hh3|hh3
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 8 f12.2 f19.1 f22 f8 hh3 hh4
     ·rcases f20 with f20|f20
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 10 bad f10 f12.1 f15 f19.1 f20 f5 f6.2 f9 hh1 hh3 hh4
      ·rcases lt_or_ge a (1) with hh7|hh7
       ·rcases lt_or_ge ρ (1) with hh9|hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 f20 hh0 hh7 hh9
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 f19.1 f7 hh3 hh9
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 5 f12.1 f19.1 hh3 hh4 hh7
    ·rcases lt_or_ge t (1) with hh4|hh4
     ·rcases lt_or_ge (τ/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 11 bad f10 f11.2 f13 f15 f19.1 f5 f6.1 f9 hh3 hh4 hh5
      ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 9 f11.1 f19.1 f22 f7 hh5 hh6
       ·rcases lt_or_ge τ (3) with hh7|hh7
        ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 10 f19.1 f33.2 hh6 hh7 hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 11 bad f10 f11.1 f13 f15 f33.1 f5 f6.1 f7 f9 hh4 hh5 hh8
        ·rcases lt_or_ge (τ/2) (2) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 f11.2 hh7 hh8
         ·rcases f17 with f17|f17|f17
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f11.1 f17 hh8
          ·rcases lt_or_ge (τ/2) (3) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh10
           ·rcases lt_or_ge ρ (3) with hh12|hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 6 f11.1 f13 f19.1 f22 f6.1 hh10 hh12 hh4
            ·rcases lt_or_ge (τ/2) (4) with hh13|hh13
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 12 bad f10 f11.2 f13 f16 f5 f6.1 f7 f9 hh12 hh13 hh4
             ·rcases lt_or_ge ρ (4) with hh14|hh14
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 7 f11.1 f13 f19.1 f22 f6.1 hh13 hh14 hh4
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 18 bad f10 f13 f14 f16 f22 f5 f6.1 f9 hh14 hh4
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 13 bad f10 f11.1 f13 f14 f17 f22 f5 f6.1 f9 hh4 hh8
     ·rcases lt_or_ge (t/2) (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f34.2 hh4 hh5
      ·rcases lt_or_ge (8*a+20*ρ-8*τ) (2) with hh6|hh6
       ·rcases lt_or_ge ρ (-1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 6 f19.2 f22 f8 hh6 hh7
        ·rcases f20 with f20|f20
         ·rcases lt_or_ge a (3) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 14 bad f10 f14 f15 f19.2 f20 f34.1 f4.2 f6.2 f9 hh5 hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 f20 hh6 hh7 hh9
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 15 bad f10 f15 f16 f20 f22 f34.1 f4.2 f6.2 f9 hh5 hh6
       ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh7|hh7
        ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 hh6 hh7
        ·rcases lt_or_ge (a+y+ρ-2*τ) (3) with hh8|hh8
         ·rcases f20 with f20|f20
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 16 bad f10 f15 f19.1 f20 f34.1 f4.2 f6.2 f9 hh5 hh7 hh8
          ·rcases f31 with f31|f31|f31
           ·rcases lt_or_ge H (2) with hh11|hh11
            ·rcases lt_or_ge (a/2) (2) with hh12|hh12
             ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (13) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 17 bad f10 f15 f19.1 f31 f34.1 f4.2 f6.2 f9 hh11 hh13 hh5
              ·rcases lt_or_ge (ρ/2) (0) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 19 bad f10 f12.2 f15 f19.1 f31 f4.2 f9 hh11 hh13 hh14
               ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh15|hh15
                ·rcases lt_or_ge (τ/2) (2) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 f11.2 f19.1 f33.2 hh13 hh15 hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 12 bad f10 f11.1 f16 f19.1 f31 f34.1 f4.2 f6.2 f9 hh11 hh16 hh5
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 1 bad f10 f12.1 f15 f20 f3.1 f33.1 f34.1 f4.2 f6.2 f9 hh12 hh14 hh15 hh5
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 20 bad f10 f13 f15 f16 f19.1 f3.2 f31 f4.1 f9 hh12
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 10 bad f10 f15 f16 f19.1 f31 f4.2 f9 hh11 hh7
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 18 bad f10 f13 f15 f20 f31 f34.1 f4.2 f6.2 f9 hh5 hh8
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 19 bad f10 f15 f20 f31 f34.1 f4.2 f6.2 f8 f9 hh5 hh8
         ·rcases lt_or_ge (a+y+ρ-2*τ) (6) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (3) with hh10|hh10
           ·rcases f20 with f20|f20
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 11 f33.2 hh12 hh8
             ·rcases lt_or_ge (t/2) (2) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 13 bad f10 f13 f15 f19.2 f33.1 f34.2 f4.2 f6.1 f8 f9 hh12 hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f12 _fqk13 14 bad f10 f15 f20 f22 f33.2 f34.1 f4.2 f6.2 f9 hh10 hh13 hh7
            ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (2) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 11 f33.2 hh12 hh8
             ·rcases f31 with f31|f31|f31
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 21 bad f10 f13 f15 f20 f31 f33.1 f4.2 f8 f9 hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.fB10 _fqk11 3 bad f10 f13 f15 f20 f22 f31 f33.1 f4.2 f9 hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 22 bad f10 f13 f15 f20 f31 f33.1 f4.2 f8 f9 hh12
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 12 f33.1 hh10 hh9
          ·rcases lt_or_ge t (5) with hh10|hh10
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 23 bad f10 f13 f15 f19.2 f4.2 f6.1 f8 f9 hh10 hh9
           ·rcases lt_or_ge (t/2) (3) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 7 f34.2 hh10 hh11
            ·rcases f31 with f31|f31|f31
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 24 bad f10 f15 f16 f19.2 f31 f4.2 f6.2 f9 hh10 hh9
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 20 bad f10 f13 f15 f19.2 f22 f31 f34.1 f4.2 f6.2 f9 hh11
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 21 bad f10 f13 f15 f19.2 f31 f34.1 f4.2 f6.2 f8 f9 hh11
   ·rcases f20 with f20|f20
    ·rcases lt_or_ge (a) (1) with ht0|ht0
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 25 bad f10 f14 f15 f19.2 f20 f5 f6.2 f9 hh1 ht0
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 11 bad f10 f13 f15 f19.2 f20 f22 f5 f9 ht0
    ·rcases lt_or_ge (ρ/2) (0) with hh4|hh4
     ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 26 bad f10 f12.2 f14 f15 f20 f22 f4.2 f5 f9 hh4
     ·rcases lt_or_ge τ (1) with hh5|hh5
      ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 22 bad f10 f12.1 f13 f15 f20 f5 f6.2 f9 hh1 hh4 hh5
      ·rcases lt_or_ge (τ/2) (1) with hh6|hh6
       ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f11.2 hh5 hh6
       ·rcases lt_or_ge (excess65 2 τ) (2) with hh7|hh7
        ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (5) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 13 f11.1 f14 f19.1 f7 hh6 hh8
         ·rcases lt_or_ge (ρ/2) (1) with hh9|hh9
          ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (-1) with hh10|hh10
           ·rcases lt_or_ge (τ/2) (2) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 f11.2 f19.1 f33.2 hh10 hh11 hh8
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 f11.1 f16 hh11 hh7
           ·rcases lt_or_ge t (1) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 12 f11.1 f12.2 f13 f33.1 f6.1 hh10 hh11 hh6 hh9
            ·rcases lt_or_ge (t/2) (1) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 6 f34.2 hh11 hh12
             ·rcases f24 with f24|f24|f24|f24
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 3 f24 hh5
              ·rcases lt_or_ge (2*a+5*ρ-2*τ) (1) with hh14|hh14
               ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 f24 hh14
               ·rcases lt_or_ge a (3) with hh15|hh15
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 23 bad f10 f15 f16 f20 f34.1 f4.2 f6.2 f9 hh12 hh14 hh15
                ·rcases lt_or_ge (a/2) (2) with hh16|hh16
                 ·rcases lt_or_ge (τ/2) (2) with hh17|hh17
                  ·rcases lt_or_ge ((a+y+ρ-2*τ)/2) (0) with hh18|hh18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 7 f11.2 f19.1 f33.2 hh14 hh15 hh17 hh18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk15 2 bad f10 f11.1 f15 f20 f3.1 f33.1 f34.1 f4.2 f6.2 f9 hh12 hh16 hh18 hh6
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 f11.1 f16 hh17 hh7
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 27 bad f10 f13 f15 f16 f20 f22 f3.2 f4.1 f9 hh16
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 24 bad f10 f14 f15 f16 f20 f22 f24 f34.1 f6.2 f9 hh12
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 13 bad f10 f14 f15 f20 f22 f24.1 f4.2 f9 hh5
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 28 bad f10 f12.1 f13 f16 f20 f5 f7 f9 hh7 hh9
        ·rcases lt_or_ge τ (3) with hh8|hh8
         ·exact ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 14 bad f10 f13 f14 f20 f22 f5 f9 hh7 hh8
         ·rcases lt_or_ge (τ/2) (2) with hh9|hh9
          ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 9 f11.2 hh8 hh9
          ·rcases f17 with f17|f17|f17
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 5 f11.1 f17 hh9
           ·rcases lt_or_ge (τ/2) (3) with hh11|hh11
            ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 3 f11.2 f17 hh11
            ·rcases lt_or_ge (4*a+3*y+4*ρ+1) (11) with hh12|hh12
             ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 14 f11.1 f14 f19.1 f7 hh11 hh12
             ·rcases lt_or_ge (t+4*τ-y+(a+y+ρ-2*τ)) (15) with hh13|hh13
              ·exact ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 8 f11.1 f13 f20 f6.1 f7 hh11 hh12 hh13
              ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/2) (-4) with hh14|hh14
               ·rcases f44 with f44|f44|f44|f44|f44|f44|f44|f44
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f17 f44
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 7 f13 f19.1 f44 f6.1 f7
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 8 f17 f35.2 f44 hh12 hh13 hh14
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 f44 hh12
                ·clear * - bad f0 f1 f10 f13 f35 f4 f41 f42 f44 f5 f6 f9 hh13 hh14 hh7;omega
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 15 f44 hh13
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 9 f35.2 f44 hh14
                ·rcases lt_or_ge ((a+y+ρ-2*τ+t)/4) (-2) with hh16|hh16
                 ·rcases f45 with f45|f45|f45|f45|f45|f45|f45|f45
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 4 f17 f45
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 7 f13 f19.1 f45 f6.1 f7
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 10 f17 f44 f45 hh12 hh13 hh14
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 f45 hh12
                  ·clear * - bad f0 f1 f10 f13 f4 f41 f42 f44 f45 f5 f6 f9 hh13 hh14 hh7;omega
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 15 f45 hh13
                  ·exact ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 5 f45 hh14
                  ·rcases f18 with f18|f18|f18
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 f13 f18 f19.1 f22 f44 f45 f6.1 f7 hh16
                   ·rcases lt_or_ge (τ/2) (5) with hh19|hh19
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 8 f11.2 f18 hh19
                    ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 29 bad f10 f11.1 f13 f14 f16 f20 f22 f5 f9 hh19
                   ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 25 bad f10 f13 f18 f22 f4.2 f44 f5 f6.2 f9 hh13 hh14
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 10 f37.1 hh14 hh16
               ·rcases lt_or_ge (a/2) (1) with hh15|hh15
                ·rcases lt_or_ge (t/2) (1) with hh16|hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 3 bad f10 f11.1 f13 f16 f20 f34.2 f35.1 f5 f6.1 f9 hh11 hh14 hh16
                 ·exact ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk14 4 bad f10 f11.1 f14 f16 f20 f3.1 f34.1 f4.2 f6.2 f9 hh11 hh15 hh16
                ·exact ProximityPrize.SubmissionBinaryLower.FQ.f11 _fqk12 26 bad f10 f11.1 f13 f16 f20 f22 f3.2 f4.1 f9 hh11 hh15
           ·exact ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk9 30 bad f10 f11.1 f13 f17 f20 f22 f5 f7 f9 hh9

theorem certLater68 {j:ℕ} (lev:2≤j) :
 CheckTape68 ⟨281455,1859865,-111505,-46117,-1747050,2183813,0⟩ corrected65 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=rowLater68_0 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 15 ζ v)
 ·have v:=rowLater68_1 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 16 ζ v)
 ·have v:=rowLater68_2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [corrected65,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=rowLater68_3 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 17 ζ v)
 ·have v:=rowLater68_4 s div info lev
  norm_num [corrected65,Rate.pen,Rate.node,Mix.eval] at v ⊢
  exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 18 ζ v)
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
