import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3256821182 (.sub (.v 0) (.v 1))) (.mul 3188639364 (.v 1))) (.mul (-4999997000) (.v 2))) (.mul 774843465 (.v 3))) (.mul 1725172535 (.sub (.v 4) (.v 5)))) (.mul (-2500000000) (.v 6))) (.mul (-695915598) (.sub (.v 7) (.v 5)))) (.mul 179184252 (.v 8))) (.mul 45455045 (.v 9))) (.mul 1500000006000 (.v 10))) (.mul 22709781 (.v 11))) (.mul 24934415 (.v 12))) (.mul 48366871 (.v 13))) (.mul 89591221 (.v 14))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr16:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def _fqr17:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def _fqr18:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def _fqr19:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def _fqr20:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr21:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr22:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def _fqr23:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr24:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def _fqr25:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def _fqr26:FQ.R:=.le (.mul (-3) (.k 64)) (.v 14)
private noncomputable def _fqr27:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr29:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr31:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def _fqr32:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr33:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def _fqr35:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def _fqr36:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr37:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr38:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr39:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def _fqr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr41:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr42:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr43:FQ.R:=.le (.add (.sub (.v 0) (.mul 2 (.v 1))) (.k 1)) (.v 2)
private noncomputable def _fqr44:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul 2 (.v 1)))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def _fqr49:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr51:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr52:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr53:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def _fqr54:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr55:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def _fqr56:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr57:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr58:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr59:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr60:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def _fqr61:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr62:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def _fqr63:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def _fqr64:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def _fqr65:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr66:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def _fqr67:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def _fqr68:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr69:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def _fqr70:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr71:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr72:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def _fqr73:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def _fqr74:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def _fqr75:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr76:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr77:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 64))
private noncomputable def _fqr78:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 15))
private noncomputable def _fqr79:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr80:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr81:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr82:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr83:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr84:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def _fqr85:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr86:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr87:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def _fqr88:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def _fqr89:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3256821182 (.sub (.v 0) (.v 1))) (.mul 3188639364 (.v 1))) (.mul (-4999997000) (.v 2))) (.mul 774843465 (.v 3))) (.mul 1725172535 (.sub (.v 4) (.v 5)))) (.mul (-2500000000) (.v 6))) (.mul (-695915598) (.sub (.v 7) (.v 5)))) (.mul 179184252 (.v 8))) (.mul 3123763115 (.v 6))) (.mul 45455045 (.v 9))) (.mul 1500000006000 (.v 10))) (.mul (-782379600) (.v 11))) (.mul 22709781 (.v 12))) (.mul 24934415 (.v 13))) (.mul 48366871 (.v 14))) (.mul 89591221 (.v 15))) (.k 0)
private noncomputable def _fqr90:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def _fqr91:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr92:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr93:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def _fqr94:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr95:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr96:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr97:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def _fqr98:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def _fqr99:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def _fqr100:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def _fqr101:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def _fqr102:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr103:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def _fqr104:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul 2 (.k 64))
private noncomputable def _fqr105:FQ.R:=.le (.add (.mul 2 (.v 0)) (.v 4)) (.add (.v 3) (.v 2))
private noncomputable def _fqr106:FQ.R:=.le (.v 2) (.k 65)
private noncomputable def _fqr107:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr108:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 1)) (.v 3))
private noncomputable def _fqr109:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 4)
private noncomputable def _fqr110:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def _fqr111:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr112:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr113:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr114:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr115:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def _fqr116:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def _fqr117:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
private noncomputable def _fqr118:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr119:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def _fqr120:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr121:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def _fqr122:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def _fqr123:FQ.R:=.le (.mul 1 (.k 64)) (.v 15)
private noncomputable def _fqr124:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def _fqr125:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def _fqr126:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def _fqr127:FQ.R:=.le (.mul 6 (.k 64)) (.v 15)
private noncomputable def _fqr128:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def _fqr129:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr130:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr131:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def _fqr132:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def _fqr133:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def _fqr134:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def _fqr135:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def _fqr136:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def _fqr137:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr138:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def _fqr139:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 14)
private noncomputable def _fqr140:FQ.R:=.le (.add (.mul (-2) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr141:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr142:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr143:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr144:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def _fqr145:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr146:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def _fqr148:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def _fqr149:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr150:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr151:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def _fqr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def _fqr153:FQ.R:=.le (.mul (-3) (.k 64)) (.v 15)
private noncomputable def _fqr154:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def _fqr156:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def _fqr157:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 3))
private noncomputable def _fqr158:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul 4 (.k 64))
private noncomputable def _fqr159:FQ.R:=.le (.v 3) (.k 52)
private noncomputable def _fqr160:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 4)) (.v 1))
private noncomputable def _fqr161:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def _fqr162:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def _fqr163:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def _fqr164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def _fqr165:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr166:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr167:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr168:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def _fqr170:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr171:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def _fqr172:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def _fqr173:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr174:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr175:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr176:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def _fqr177:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr178:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def _fqr179:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def _fqr180:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def _fqr181:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr182:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr183:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr184:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr185:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr186:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr187:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def _fqr188:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def _fqr189:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr190:FQ.R:=.le (.v 6) (.k 69)
private noncomputable def _fqr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 64))
private noncomputable def _fqr192:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def _fqr193:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def _fqr194:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr195:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr196:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr197:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr198:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def _fqr199:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def _fqr200:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr201:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def _fqr202:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def _fqr203:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 64))
private noncomputable def _fqr204:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 64))
private noncomputable def _fqr205:FQ.R:=.le (.mul 11 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr206:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def _fqr207:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def _fqr208:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 64))
private noncomputable def _fqr209:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 64))
private noncomputable def _fqr210:FQ.R:=.le (.mul 17 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr211:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def _fqr212:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3256821182 (.sub (.v 0) (.v 1))) (.mul 3188639364 (.v 1))) (.mul (-3060792455) (.v 2))) (.mul 793216240 (.v 3))) (.mul 1706799760 (.sub (.v 4) (.v 5)))) (.mul (-2500000000) (.v 6))) (.mul (-686120407) (.sub (.v 7) (.v 5)))) (.mul 172488307 (.v 8))) (.mul 45455045 (.v 9))) (.mul 1500000006000 (.v 10))) (.mul 17704855 (.v 11))) (.mul 27729164 (.v 12))) (.mul 54288195 (.v 13))) (.mul 86243154 (.v 14))) (.k 0)
private noncomputable def _fqr213:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3256821182 (.sub (.v 0) (.v 1))) (.mul 3188639364 (.v 1))) (.mul (-3060792455) (.v 2))) (.mul 793216240 (.v 3))) (.mul 1706799760 (.sub (.v 4) (.v 5)))) (.mul (-2500000000) (.v 6))) (.mul (-686120407) (.sub (.v 7) (.v 5)))) (.mul 172488307 (.v 8))) (.mul 1741660288 (.v 6))) (.mul 45455045 (.v 9))) (.mul 1500000006000 (.v 10))) (.mul (-791234161) (.v 11))) (.mul 17704855 (.v 12))) (.mul 27729164 (.v 13))) (.mul 54288195 (.v 14))) (.mul 86243154 (.v 15))) (.k 0)
private noncomputable def _fqr214:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr215:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def _fqr216:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def _fqr217:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul 2 (.k 20))
private noncomputable def _fqr218:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def _fqr219:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 1)) (.v 0)) (.v 3))
private noncomputable def _fqr220:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def _fqr221:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def _fqr222:FQ.R:=.le (.v 3) (.k 42)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr41,_fqr42],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr43,_fqr44],[1,1]⟩]
private theorem _fqk1:FQ.allOk 3 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr103,_fqr104,_fqr105,_fqr106,_fqr107,_fqr108],[12,1,6,10,(-6),2]⟩,⟨[_fqr103,_fqr157,_fqr158,_fqr159,_fqr54,_fqr160],[12,(-6),1,10,(-6),2]⟩,⟨[_fqr2,_fqr218,_fqr219,_fqr220,_fqr221,_fqr222],[2,2,(-1),1,1,4]⟩]
private theorem _fqk2:FQ.allOk 5 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr2,_fqr75,_fqr76,_fqr77,_fqr78],[4,4,4,1,4]⟩,⟨[_fqr184,_fqr79,_fqr194,_fqr195,_fqr107,_fqr196],[2,1,1,1,(-3),1]⟩,⟨[_fqr184,_fqr79,_fqr214,_fqr142,_fqr215,_fqr216,_fqr217],[5,3,3,3,4,1,6]⟩]
private theorem _fqk3:FQ.allOk 6 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr2,_fqr141,_fqr21,_fqr172,_fqr173,_fqr174,_fqr175,_fqr176],[3,3,5,6,1,(-1),1,9]⟩]
private theorem _fqk4:FQ.allOk 7 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr2,_fqr141,_fqr21,_fqr142,_fqr143,_fqr144,_fqr145,_fqr146,_fqr147],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr141,_fqr21,_fqr142,_fqr143,_fqr144,_fqr145,_fqr146,_fqr148],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr184,_fqr185,_fqr186,_fqr187,_fqr188,_fqr189,_fqr59,_fqr190],[14,4,12,8,3,6,6,12]⟩]
private theorem _fqk5:FQ.allOk 8 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[1,179184252,1717862801,68181818,22709781,45455045,1500000006000,1029223437,1500,1029239437,1470759063,16000,(-774827465),24934415,48366871,89591221]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[1,179184252,1717862801,68181818,45455045,1500000006000,1029223437,1500,1029239437,1470759063,16000,(-774827465),24934415,48366871,22709781,89591221]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr6,_fqr22,_fqr67,_fqr23,_fqr10,_fqr25,_fqr16,_fqr17],[12,2150211024,299212980,580402452,17035094644,15593450200,1441872444,818181816,17988369924978,7266462702,181820180,18476775088,28558319556,(-4142732195),272517372,1075094652]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr70,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr22,_fqr23,_fqr71,_fqr11,_fqr72,_fqr73,_fqr74],[4,716737008,99737660,1766084504,10988408952,272727272,90839124,181820180,5997941510126,2058513874,8233915496,5883036252,4117027748,1725172535,193467484,358364884]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr70,_fqr2,_fqr3,_fqr5,_fqr6,_fqr22,_fqr23,_fqr71,_fqr11,_fqr72,_fqr16,_fqr17],[4,716737008,99737660,193467484,1766084504,10988408952,272727272,181820180,5997941510126,2058513874,8233915496,5883036252,4117027748,1725172535,90839124,358364884]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr70,_fqr2,_fqr79,_fqr80,_fqr4,_fqr5,_fqr6,_fqr22,_fqr81,_fqr82,_fqr83,_fqr46],[1,179184252,24934415,48366871,1133192349,1786062119,269368896,337550714,22709781,45455045,1499714430992,285575008,458106921,89591221,1366807651,3649794144]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr84,_fqr82,_fqr85,_fqr54,_fqr86,_fqr56,_fqr57],[4,716737008,99737660,193467484,12754557456,272727272,90839124,181820180,6000000024000,1366807651,358364884,9117059748,19999988000,5000032000,4117027748,10000000000]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr22,_fqr23,_fqr84,_fqr82,_fqr83,_fqr87,_fqr88],[4,716737008,99737660,193467484,22754519456,272727272,90839124,181820180,5997941510126,2058513874,9999962000,1366798151,358364884,38000,5883036252,10000026000]⟩,⟨[_fqr212,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,344976614,1479365889,136363636,35409710,90910090,3000000012000,102087161,1939207545,102119161,2958673294,32000,(-1586400480),55458328,108576390,172486308]⟩,⟨[_fqr212,_fqr1,_fqr2,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[2,344976614,1479365889,136363636,90910090,3000000012000,102087161,1939207545,102119161,2958673294,32000,(-1586400480),55458328,108576390,35409710,172486308]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr6,_fqr22,_fqr67,_fqr23,_fqr10,_fqr25,_fqr16,_fqr17],[6,1034929842,166374984,325729170,8620478330,19586348882,669470718,409090908,8994210695241,3607498599,90910090,9289853048,14330625282,(-2098925260),106229130,517458924]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr70,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr22,_fqr23,_fqr71,_fqr11,_fqr72,_fqr73,_fqr74],[2,344976614,55458328,4795761678,1581485050,136363636,35409710,90910090,2998979332647,1020679353,204238322,2958673294,2041358706,853399880,108576390,172486308]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr70,_fqr2,_fqr3,_fqr5,_fqr6,_fqr22,_fqr23,_fqr71,_fqr11,_fqr72,_fqr16,_fqr17],[2,344976614,55458328,108576390,4795761678,1581485050,136363636,90910090,2998979332647,1020679353,204238322,2958673294,2041358706,853399880,35409710,172486308]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr70,_fqr2,_fqr79,_fqr80,_fqr4,_fqr5,_fqr6,_fqr22,_fqr23,_fqr71,_fqr82,_fqr83],[2,344976614,55458328,108576390,707516226,5123798556,545931946,682295582,35409710,90910090,2998979332647,1020679353,1568829486,911786548,172486308,2723654288]⟩]
private theorem _fqk6:FQ.allOk 15 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr4,_fqr5,_fqr6,_fqr22,_fqr23,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27],[4,716737008,99737660,193467484,100171264244,114580937362,272727272,90839124,181820180,5997941510126,2058513874,81644575378,26468174992,2058513874,(-4891871213),358364884,2058513874]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr28,_fqr29,_fqr30,_fqr3,_fqr4,_fqr31,_fqr10,_fqr25,_fqr26,_fqr32,_fqr33],[4,716737008,99737660,193467484,7701347952,18388471016,4037689596,480624148,142825584,272727272,90839124,766275316,16792247052,(-2593045265),358364884,5996727260760,181820180]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr36,_fqr6,_fqr7,_fqr37,_fqr23,_fqr9,_fqr25,_fqr26,_fqr38,_fqr39],[3,537552756,74803245,145100613,4429450007,204545454,68129343,6457754214,4500000018000,6363614875,6003146764,5548605314,1724119461,(-2820578021),268773663,45455045,7139579889]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr40],[4,716737008,99737660,193467484,1792192102,325994724,857093504,480624148,272727272,90839124,909100900,5997941510126,2058513874,11337641652,(-1683944365),358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr45],[4,716737008,99737660,193467484,5883146152,325994724,857093504,480624148,272727272,90839124,909100900,5997941510126,2058513874,11337641652,(-1683944365),358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr46,_fqr47],[4,716737008,99737660,193467484,428540752,325994724,2298825948,272727272,90839124,909100900,5997941510126,2058513874,7701238052,(-1683944365),358364884,4597511896,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr48,_fqr46,_fqr49],[4,716737008,99737660,193467484,201265527,1235095624,3207926848,272727272,90839124,5997941510126,2058513874,7701238052,(-1683944365),358364884,45455045,4597511896,45455045]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr46,_fqr50],[12,2150211024,299212980,580402452,2194723156,977984172,6896477844,818181816,272517372,1818201800,17993824530378,6175541622,23103714156,(-5051833095),1075094652,13792535688,45455045]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr46,_fqr51],[24,4300422048,598425960,1160804904,8025849912,1955968344,13792955688,1636363632,545034744,1818201800,35987649060756,12351083244,49843831912,(-10103666190),2150189304,20312264176,45455045]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr52,_fqr22,_fqr10,_fqr25,_fqr26,_fqr48,_fqr46,_fqr53,_fqr45],[68,12184529136,1695540220,3288947228,71906788008,4636363624,1544265108,101965005672142,59080772916,34994735858,90919583284,(-28627054205),6092203028,1272754060,163614978832,40909796500,272717470]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr46,_fqr53,_fqr47],[4,716737008,99737660,193467484,428540752,1235095624,2298825948,272727272,90839124,5997941510126,2058513874,7701238052,(-1683944365),358364884,4597511896,909100900,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr46,_fqr53,_fqr50],[12,2150211024,299212980,580402452,2194723156,2796185972,6896477844,818181816,272517372,17993824530378,6175541622,23103714156,(-5051833095),1075094652,13792535688,1818201800,45455045]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr46,_fqr53,_fqr51],[24,4300422048,598425960,1160804904,8025849912,3774170144,13792955688,1636363632,545034744,35987649060756,12351083244,49843831912,(-10103666190),2150189304,20312264176,1818201800,45455045]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr25,_fqr26,_fqr48,_fqr54,_fqr55,_fqr56,_fqr57,_fqr58,_fqr59],[4,716737008,99737660,193467484,8936333676,272727272,90839124,6000000024000,(-1683944365),358364884,90910090,19999988000,2727302700,4117027748,9545449550,13636467600,4064834452]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr22,_fqr37,_fqr31,_fqr23,_fqr10,_fqr25,_fqr26,_fqr60,_fqr61],[4,716737008,99737660,193467484,14205858,272727272,90839124,5999175334741,824689259,597300034,623449732,311660866,9233788684,(-1683944365),358364884,1051926484,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr64,_fqr46,_fqr49],[44,7884107088,1097114260,2128142324,19714113122,6313244664,25287085428,2999999992,999230364,65977356611386,22643652614,91986425772,(-18523388015),3942013724,272730270,36027016456,727280720]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr25,_fqr26,_fqr64,_fqr54,_fqr55,_fqr56,_fqr57,_fqr58,_fqr59],[4,716737008,99737660,193467484,8936333676,272727272,90839124,6000000024000,(-1683944365),358364884,90910090,19999988000,7272807200,4117027748,9545449550,17272871200,428430852]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr66,_fqr46,_fqr49],[4,716737008,99737660,193467484,1928557237,325994724,2298825948,272727272,90839124,5997941510126,2058513874,8610338952,(-1683944365),358364884,27273027,2779310096,63637063]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr25,_fqr26,_fqr66,_fqr54,_fqr55,_fqr56,_fqr57,_fqr58,_fqr59],[4,716737008,99737660,193467484,8936333676,272727272,90839124,6000000024000,(-1683944365),358364884,90910090,19999988000,6363706300,4117027748,9545449550,17272871200,2246632652]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr28,_fqr29,_fqr30,_fqr3,_fqr4,_fqr31,_fqr10,_fqr68,_fqr69,_fqr32,_fqr33],[4,716737008,99737660,193467484,7701347952,18388471016,4037689596,480624148,142825584,272727272,90839124,766275316,16792247052,2593045265,358364884,5996727260760,181820180]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr36,_fqr6,_fqr7,_fqr37,_fqr67,_fqr23,_fqr9,_fqr68,_fqr69,_fqr39],[3,537552756,74803245,145100613,2520338117,204545454,68129343,7139579889,4498909096920,4227227760,7139522889,45455045,7139531889,360468111,2820578021,268773663,7139579889]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr68,_fqr69,_fqr40],[4,716737008,99737660,193467484,1792192102,325994724,857093504,480624148,272727272,90839124,909100900,5997941510126,2058513874,11337641652,1683944365,358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr22,_fqr37,_fqr31,_fqr23,_fqr10,_fqr68,_fqr69,_fqr60,_fqr61],[4,716737008,99737660,193467484,14205858,272727272,90839124,5999175334741,824689259,597300034,623449732,311660866,9233788684,1683944365,358364884,1051926484,90910090]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr81,_fqr90,_fqr16,_fqr91,_fqr92,_fqr93],[1,24934415,48366871,4069048612,3026031029,269368896,337550714,22709781,45455045,1499714430992,285575008,458106921,179184252,2130419954,623763115,89591221,1366807651]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr91,_fqr97,_fqr98,_fqr99,_fqr100],[4,99737660,193467484,19300188140,5995628764,1688284812,1961012084,90839124,181820180,5997941510126,2058513874,716737008,6160310900,2412781392,3665258440,205662577,358364884]⟩,⟨[_fqr89,_fqr74,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr16,_fqr91,_fqr101,_fqr14,_fqr100,_fqr93],[4,193467484,13222148308,9660887204,1688284812,1961012084,90839124,181820180,5997941510126,2058513874,716737008,9743298272,2495052460,205662577,99737660,358364884,6078039832]⟩,⟨[_fqr89,_fqr74,_fqr20,_fqr2,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr16,_fqr102,_fqr97,_fqr101,_fqr14,_fqr100,_fqr46],[8,386934968,7931623046,14288496952,2396063582,181678248,363640360,11995883020252,4117027748,1433474016,6350010838,2941518126,11175573622,(-78927867),199475320,716729768,28233903496]⟩,⟨[_fqr89,_fqr1,_fqr20,_fqr2,_fqr129,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr113,_fqr114,_fqr130,_fqr131,_fqr132,_fqr133,_fqr127],[2,358368504,1247526230,3435760602,7000,136363636,45419562,90910090,2998970755063,1029256937,(-1549658930),980492042,3039012916,1564759200,49868830,96733742,179182442]⟩,⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr91,_fqr131,_fqr155,_fqr14,_fqr115,_fqr156,_fqr161],[4,716737008,19300188140,9660887204,1688284812,1961012084,90839124,181820180,5997941510126,2058513874,2495052460,3129518400,205662577,99737660,193467484,358364884,6078039832]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr91,_fqr131,_fqr162,_fqr15,_fqr163,_fqr165],[4,716737008,99737660,19300188140,3582847372,1688284812,1961012084,90839124,181820180,5997941510126,2058513874,8573092292,3129518400,205662577,193467484,358364884,6078039832]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr4,_fqr5,_fqr6,_fqr22,_fqr23,_fqr10,_fqr24,_fqr25,_fqr26,_fqr27],[2,344976614,55458328,108576390,49656752922,60679955483,136363636,35409710,90910090,2998979332647,1020679353,40470606745,13165466824,1020679353,(-2437966826),172486308,1020679353]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr28,_fqr29,_fqr30,_fqr3,_fqr4,_fqr31,_fqr10,_fqr25,_fqr26,_fqr32,_fqr33],[3,517464921,83187492,162864585,5801743716,19677587569,3053999949,334735359,115696772,204545454,53114565,566128903,12619918041,(-1958563530),258729462,4497545445570,136365135]⟩]
private theorem _fqk7:FQ.allOk 16 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr36,_fqr6,_fqr7,_fqr37,_fqr23,_fqr9,_fqr25,_fqr26,_fqr38,_fqr39],[12,2069859684,332749968,651458340,17717800028,818181816,212458260,25933947864,18000000072000,2184004960,845063524,22297352264,6793546836,(-11363163161),1034917848,181820180,28661250564]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr40],[2,344976614,55458328,108576390,913251219,145842194,4341266178,223156906,136363636,35409710,454550450,2998979332647,1020679353,5685975994,(-851158570),172486308,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr65,_fqr25,_fqr26,_fqr45],[2,344976614,55458328,108576390,788095155,145842194,223156906,136363636,35409710,454550450,2998979332647,1020679353,3515342905,2170633089,(-851158570),172486308,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr50],[12,2069859684,332749968,651458340,2297654164,875053164,9683780868,6793546836,818181816,212458260,1818201800,17993875995882,6124076118,23206645164,(-5106951420),1034917848,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr48,_fqr53,_fqr45],[250,43122076750,6932291000,13572048750,193398210260,128436318090,146243743010,17045454500,4426213750,374872416580875,127584919125,474048739730,(-106394821250),21560788500,2958728244,115993371130,2723152381]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr3,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr25,_fqr26,_fqr53,_fqr47],[2,344976614,55458328,108576390,1363683350,600392644,3878479090,136363636,35409710,3000000012000,223156906,1132257806,3867774194,(-851158570),172486308,454550450,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr31,_fqr10,_fqr25,_fqr26,_fqr48,_fqr49],[40,6899532280,1109166560,2171527800,21118028755,65300864980,10722422580,2727272720,708194200,59993095487430,6904752570,9005889660,89363336760,(-17023171400),3449726160,304452289,604648611]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr3,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr25,_fqr26,_fqr53,_fqr50],[12,2069859684,332749968,651458340,9091201000,2693254964,23270874540,818181816,212458260,18000000072000,1338941436,6793546836,23206645164,(-5106951420),1034917848,1818201800,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr10,_fqr25,_fqr26,_fqr64,_fqr49],[22,3794742754,610041608,1194340290,10045763409,2967915484,25026405458,12454835866,1499999996,389506810,32988772659117,11227472883,46181919734,(-9362744270),1897349388,136365135,363640360]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr3,_fqr4,_fqr36,_fqr6,_fqr7,_fqr9,_fqr10,_fqr25,_fqr26,_fqr50],[12,2069859684,332749968,651458340,9091201000,875053164,23270874540,818181816,212458260,1818201800,18000000072000,1338941436,6793546836,23206645164,(-5106951420),1034917848,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr3,_fqr4,_fqr6,_fqr7,_fqr9,_fqr10,_fqr25,_fqr26,_fqr66,_fqr49],[4,689953228,110916656,217152780,4227383185,291684388,9575159980,272727272,70819420,6000000024000,446313812,2264515612,8644649288,(-1702317140),344972616,27273027,63637063]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr8,_fqr10,_fqr25,_fqr26,_fqr51],[24,4139719368,665499936,1302916680,9981818256,26640368936,11836987344,1636363632,424916520,1818201800,35988627044928,11373099072,1750106328,50049693928,(-10213902840),2069835696,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr28,_fqr29,_fqr30,_fqr3,_fqr4,_fqr31,_fqr10,_fqr68,_fqr69,_fqr32,_fqr33],[3,517464921,83187492,162864585,5801743716,19677587569,3053999949,334735359,115696772,204545454,53114565,566128903,12619918041,1958563530,258729462,4497545445570,136365135]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr37,_fqr67,_fqr23,_fqr9,_fqr68,_fqr69,_fqr39],[12,2069859684,332749968,651458340,10081352468,818181816,212458260,28661250564,17992455615930,3180771750,5390568024,181820180,28661058564,1338941436,11363163161,1034917848,28661250564]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr2,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr22,_fqr10,_fqr68,_fqr69,_fqr40],[2,344976614,55458328,108576390,913251219,145842194,4341266178,223156906,136363636,35409710,454550450,2998979332647,1020679353,5685975994,851158570,172486308,45455045]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr81,_fqr90,_fqr16,_fqr92,_fqr93],[2,55458328,108576390,1516679424,4223717364,3392402582,545931946,682295582,35409710,90910090,2999435225921,564786079,911786548,344976614,4209816868,172486308,2723654288]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr91,_fqr97,_fqr98,_fqr99,_fqr100],[6,166374984,325729170,17194968764,5709825538,2549582386,2958673294,106229130,272730270,8996937997941,3062038059,1034929842,820236016,3712475124,5370274288,289512287,517458924]⟩,⟨[_fqr213,_fqr74,_fqr70,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr16,_fqr101,_fqr14,_fqr100,_fqr93],[6,325729170,4550038272,8112219352,6530061554,2549582386,2958673294,106229130,272730270,8996937997941,3062038059,1034929842,14453023700,289512287,166374984,517458924,9082749412]⟩,⟨[_fqr213,_fqr74,_fqr20,_fqr2,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr102,_fqr97,_fqr98,_fqr101,_fqr14,_fqr100,_fqr46],[8,434305560,3066096884,14219876280,2413218750,141638840,363640360,11995917330588,4082717412,1379906456,2958673294,4949966832,6174141286,(-107095833),221833312,689945232,12651646464]⟩,⟨[_fqr213,_fqr1,_fqr2,_fqr129,_fqr3,_fqr13,_fqr5,_fqr6,_fqr52,_fqr22,_fqr113,_fqr114,_fqr130,_fqr131,_fqr132,_fqr133,_fqr127],[30,5174649210,51279081510,1267680363,2045454540,531145650,1363651350,44984689989705,22750191360,15310190295,(-18725765748),12258005744,21395875337,23737024830,831874920,1628645850,2587294620]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr70,_fqr2,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr91,_fqr131,_fqr162,_fqr15,_fqr163,_fqr165],[6,1034929842,166374984,1997350414,17194968764,2549582386,2958673294,106229130,272730270,8996937997941,3062038059,6530061554,4747404966,289512287,325729170,517458924,9082749412]⟩]
private theorem _fqk8:FQ.allOk 16 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr28,_fqr29,_fqr3,_fqr4,_fqr31,_fqr34,_fqr35,_fqr10,_fqr25,_fqr26,_fqr32,_fqr33],[4,716737008,99737660,193467484,7701347952,18388471016,4037689596,480624148,272727272,90839124,766275316,142825584,142825584,16792247052,(-2593045265),358364884,5996727260760,181820180]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr22,_fqr63,_fqr10,_fqr25,_fqr26,_fqr45],[4,716737008,99737660,193467484,5883146152,857093504,480624148,272727272,90839124,583106176,5997941510126,325994724,2058513874,325994724,11337641652,(-1683944365),358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr22,_fqr63,_fqr10,_fqr25,_fqr26,_fqr46,_fqr47],[4,716737008,99737660,193467484,428540752,2298825948,272727272,90839124,583106176,5997941510126,325994724,2058513874,325994724,7701238052,(-1683944365),358364884,4597511896,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr29,_fqr3,_fqr4,_fqr6,_fqr62,_fqr22,_fqr34,_fqr63,_fqr10,_fqr65,_fqr25,_fqr26,_fqr46,_fqr51],[24,4300422048,598425960,1160804904,13655189144,1636363632,545034744,35987649060756,1887085072,12351083244,68883272,1818201800,41817982000,8025849912,(-10103666190),2150189304,36363964000,45455045]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr52,_fqr22,_fqr63,_fqr10,_fqr25,_fqr26,_fqr45],[4,716737008,99737660,193467484,6363770300,857093504,272727272,90839124,583106176,5997941510126,325994724,480624148,2058513874,325994724,11337641652,(-1683944365),358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr62,_fqr7,_fqr37,_fqr63,_fqr23,_fqr9,_fqr10,_fqr68,_fqr69,_fqr48],[4,716737008,99737660,193467484,780481174,272727272,90839124,6000000024000,2727302700,6389703998,2272676250,2727302700,1363587350,4117027748,4064834452,1683944365,358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr2,_fqr3,_fqr4,_fqr6,_fqr62,_fqr7,_fqr37,_fqr63,_fqr23,_fqr9,_fqr10,_fqr68,_fqr69,_fqr64],[4,716737008,99737660,193467484,780481174,272727272,90839124,6000000024000,7272807200,8207905798,7727281650,7272807200,6818192750,2298825948,428430852,1683944365,358364884,90910090]⟩,⟨[_fqr0,_fqr1,_fqr18,_fqr19,_fqr28,_fqr3,_fqr4,_fqr6,_fqr62,_fqr7,_fqr37,_fqr63,_fqr23,_fqr9,_fqr10,_fqr68,_fqr69,_fqr66],[4,716737008,99737660,193467484,1037720626,272727272,90839124,6000000024000,6363706300,5351983372,4871359224,6363706300,4999990950,2298825948,2246632652,1683944365,358364884,90910090]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr7,_fqr94,_fqr90,_fqr16,_fqr91,_fqr95,_fqr92,_fqr96],[20,498688300,967337420,35720542380,5758157196,14519463892,15883100252,454195620,909100900,30000000120000,34117219748,18234119496,3583685040,24404332032,12475262300,2275508381,1791824420,18234119496]⟩,⟨[_fqr89,_fqr74,_fqr2,_fqr28,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr94,_fqr90,_fqr91,_fqr101,_fqr14,_fqr100,_fqr96,_fqr109],[4,193467484,15278885820,6845975580,2090415044,2363142316,90839124,181820180,5999751096170,248927830,1206390696,716737008,2495052460,406727693,99737660,358364884,1206390696,4067388672]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr28,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr94,_fqr90,_fqr91,_fqr97,_fqr98,_fqr111,_fqr112,_fqr100],[4,99737660,193467484,26936299696,16164329544,272727272,90839124,5998214240396,181820180,1785783604,181820180,716737008,3653838276,2412781392,976965636,8064878412,1138483825,358364884]⟩,⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr91,_fqr113,_fqr114,_fqr14,_fqr115,_fqr119,_fqr117,_fqr120],[2,358368504,6474710518,4830443602,136363636,45419562,90910090,2998970755063,1029256937,4513280632,1247526230,(-1549686930),980506042,49868830,96733742,1519509958,179182442,1519509958]⟩,⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr91,_fqr113,_fqr114,_fqr124,_fqr122,_fqr15,_fqr123,_fqr120],[2,358368504,6474710518,4830443602,136363636,45419562,90910090,2998970755063,1029256937,4513280632,1247526230,(-1549686930),980506042,1519509958,49868830,96733742,179182442,1519509958]⟩,⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr91,_fqr113,_fqr114,_fqr128,_fqr122,_fqr126,_fqr127,_fqr120],[2,358368504,6474710518,4830443602,136363636,45419562,90910090,2998970755063,1029256937,4513280632,1247526230,(-1549686930),980506042,1519509958,49868830,96733742,179182442,1519509958]⟩,⟨[_fqr89,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr91,_fqr113,_fqr114,_fqr130,_fqr138,_fqr139,_fqr136,_fqr140,_fqr120],[2,4445625514,772273594,136363636,45419562,90910090,2998970755063,1029256937,358368504,1247526230,(-1549686930),980506042,2029085004,49868830,96733742,813479128,179182442,504967456]⟩,⟨[_fqr89,_fqr1,_fqr74,_fqr21,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr91,_fqr149,_fqr150,_fqr151,_fqr101,_fqr14,_fqr100],[4,716737008,193467484,7837084116,9546955196,528542324,90839124,181820180,5997941510126,2058513874,6161621744,7140622532,4645570072,4993730864,(-4645570072),1812212733,99737660,358364884]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr94,_fqr16,_fqr91,_fqr149,_fqr151,_fqr152,_fqr153],[20,3583685040,498688300,967337420,35720542380,5758157196,30402564144,454195620,909100900,29993234079496,6766040504,2351019244,20820646992,28358362552,15883100252,(-18234119496),4067332801,1791824420]⟩,⟨[_fqr89,_fqr1,_fqr20,_fqr2,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr149,_fqr151,_fqr155,_fqr14,_fqr115,_fqr156,_fqr46],[20,3583685040,28358362552,1604022632,2351019244,30402564144,454195620,909100900,29989707550630,10292569370,20820646992,15883100252,(-18234119496),4067332801,498688300,967337420,1791824420,36467538992]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr21,_fqr79,_fqr13,_fqr5,_fqr6,_fqr7,_fqr94,_fqr16,_fqr91,_fqr149,_fqr151,_fqr162,_fqr15,_fqr163,_fqr164],[4,716737008,99737660,346487820,7578632088,90839124,181820180,6000000024000,1787941576,1968323108,8658487176,2675433992,3925679680,(-5894002788),1187996375,193467484,358364884,3745298148]⟩,⟨[_fqr89,_fqr1,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr91,_fqr166,_fqr151,_fqr167,_fqr168,_fqr131,_fqr169,_fqr14,_fqr163],[4,716737008,193467484,3288503232,272727272,90839124,5997941510126,181820180,2058513874,4053429588,910052518,2911977734,3986639603,233252215,6246272656,(-1138483825),99737660,358364884]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr37,_fqr91,_fqr166,_fqr151,_fqr167,_fqr168,_fqr131,_fqr170,_fqr100,_fqr32,_fqr171],[12,2150211024,299212980,580402452,14411014196,818181816,272517372,6896477844,23796780284,12723922956,40899071568,7326676468,430198624,42011801008,7779135795,1075094652,17990181782280,545460540]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr154,_fqr3,_fqr13,_fqr6,_fqr22,_fqr151,_fqr131,_fqr170,_fqr100,_fqr177,_fqr178,_fqr46,_fqr179,_fqr180],[4,716737008,99737660,193467484,325994724,272727272,90839124,5997941510126,2058513874,5051273014,13232064428,1683944365,358364884,4468166838,90910090,15531821162,11431386136,17546389474]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr20,_fqr2,_fqr3,_fqr13,_fqr6,_fqr22,_fqr151,_fqr131,_fqr170,_fqr100,_fqr181,_fqr178,_fqr46,_fqr182],[4,716737008,99737660,193467484,4793878408,8936333676,272727272,90839124,5997941510126,2058513874,5214270376,13558059152,1683944365,358364884,4305169476,90910090,19999988000,6603995424]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr91,_fqr151,_fqr167,_fqr131,_fqr170,_fqr100,_fqr178,_fqr54,_fqr183,_fqr56],[4,716737008,99737660,193467484,4924884852,272727272,90839124,6000000024000,2495052460,3012938568,6506501284,9155395536,1683944365,358364884,90910090,(-8521069596),2103837668,4117027748]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr70,_fqr2,_fqr154,_fqr3,_fqr13,_fqr6,_fqr22,_fqr151,_fqr131,_fqr100,_fqr191,_fqr192,_fqr46,_fqr193],[8,1433474016,199475320,386934968,2282702280,25145474552,480624148,545454544,181678248,11995883020252,4117027748,(-2298825948),1661384904,716729768,2875638583,181820180,43636379600,24974109252]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr22,_fqr91,_fqr166,_fqr151,_fqr131,_fqr170,_fqr100,_fqr197,_fqr198,_fqr199],[12,2150211024,299212980,580402452,22877239038,818181816,272517372,17993824530378,6175541622,59170186718,20480798048,57273219000,42011801008,7779135795,1075094652,6896477844,829777282,545460540]⟩,⟨[_fqr89,_fqr1,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr91,_fqr166,_fqr151,_fqr167,_fqr168,_fqr131,_fqr100,_fqr200],[4,716737008,99737660,193467484,3288503232,272727272,90839124,5997941510126,181820180,2058513874,4053429588,910052518,2911977734,3986639603,233252215,6246272656,358364884,1138483825]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr94,_fqr91,_fqr149,_fqr151,_fqr201,_fqr202,_fqr156,_fqr203],[20,498688300,967337420,35720542380,5758157196,30402564144,454195620,909100900,29993234079496,6766040504,2351019244,28358362552,15883100252,(-18234119496),(-24404332032),(-3583685040),1791824420,4067332801]⟩,⟨[_fqr89,_fqr74,_fqr2,_fqr28,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr94,_fqr91,_fqr149,_fqr151,_fqr201,_fqr202,_fqr156,_fqr204,_fqr14],[20,967337420,35720542380,5758157196,30402564144,454195620,909100900,29993234079496,6766040504,2351019244,28358362552,15883100252,(-18234119496),(-24404332032),(-3583685040),1791824420,4067332801,498688300]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr91,_fqr166,_fqr151,_fqr167,_fqr168,_fqr201,_fqr202,_fqr156,_fqr205],[4,99737660,193467484,3288503232,272727272,90839124,5997941510126,181820180,2058513874,4053429588,910052518,2911977734,3986639603,233252215,5529535648,(-716737008),358364884,1138483825]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr28,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr94,_fqr91,_fqr149,_fqr151,_fqr206,_fqr207,_fqr156,_fqr208],[20,498688300,967337420,35720542380,5758157196,30402564144,454195620,909100900,29993234079496,6766040504,2351019244,28358362552,15883100252,(-18234119496),(-23209770352),1194561680,1791824420,4067332801]⟩,⟨[_fqr89,_fqr20,_fqr2,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr166,_fqr151,_fqr167,_fqr206,_fqr207,_fqr156,_fqr209,_fqr14,_fqr115],[6,3742613690,10716372714,253136031,662226939,136258686,272730270,8996912265189,3087770811,35000,105000,6837768561,3977610592,358368504,537547326,(-831151728),149606490,290201226]⟩]
private theorem _fqk9:FQ.allOk 17 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr89,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr91,_fqr166,_fqr151,_fqr167,_fqr168,_fqr206,_fqr207,_fqr156,_fqr210],[4,99737660,193467484,3288503232,272727272,90839124,5997941510126,181820180,2058513874,4053429588,910052518,2911977734,3986639603,233252215,5768447984,238912336,358364884,1138483825]⟩,⟨[_fqr89,_fqr73,_fqr74,_fqr20,_fqr2,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr91,_fqr149,_fqr151,_fqr167,_fqr211,_fqr156],[6,149606490,290201226,1526419082,10716162714,4131809095,108160787,136258686,272730270,8996912265189,3087770811,261538384,4432529216,2216369608,(-2216369608),4067332801,813567128,537547326]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr22,_fqr63,_fqr10,_fqr25,_fqr26,_fqr47],[2,344976614,55458328,108576390,231425544,1613963478,1132257806,136363636,35409710,308708256,2998979332647,145842194,1020679353,145842194,3867774194,(-851158570),172486308,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr6,_fqr22,_fqr34,_fqr35,_fqr10,_fqr25,_fqr26,_fqr48,_fqr49],[40,6899532280,1109166560,2171527800,21118028755,56294975320,10722422580,2727272720,708194200,59979586652940,20413587060,9005889660,9005889660,89363336760,(-17023171400),3449726160,304452289,604648611]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr22,_fqr63,_fqr10,_fqr25,_fqr26,_fqr51],[24,4139719368,665499936,1302916680,8231711928,26640368936,13587093672,1636363632,424916520,68095472,35987751991764,1750106328,12248152236,1750106328,50049693928,(-10213902840),2069835696,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr6,_fqr62,_fqr22,_fqr34,_fqr10,_fqr25,_fqr26,_fqr53,_fqr51],[24,4139719368,665499936,1302916680,8231711928,26640368936,10018785544,1636363632,424916520,35987751991764,1784154064,12248152236,1784154064,50049693928,(-10213902840),2069835696,1818201800,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr21,_fqr3,_fqr4,_fqr6,_fqr52,_fqr22,_fqr8,_fqr34,_fqr35,_fqr10,_fqr25,_fqr26,_fqr60,_fqr61],[2,344976614,55458328,108576390,2523192378,136363636,35409710,2999052221744,304557937,947790256,145778194,64000,64000,4322388644,(-851158570),172486308,681793675,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr20,_fqr21,_fqr29,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr22,_fqr63,_fqr10,_fqr25,_fqr26,_fqr45],[2,344976614,55458328,108576390,2958728244,4341266178,223156906,136363636,35409710,308708256,2998979332647,145842194,1020679353,145842194,5685975994,(-851158570),172486308,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr70,_fqr21,_fqr3,_fqr4,_fqr6,_fqr62,_fqr7,_fqr63,_fqr23,_fqr9,_fqr10,_fqr68,_fqr69,_fqr48],[2,344976614,55458328,108576390,373085419,2368985546,136363636,35409710,3000000012000,1363651350,2041358706,1363651350,308708256,2041358706,2049572394,851158570,172486308,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr21,_fqr3,_fqr4,_fqr6,_fqr52,_fqr22,_fqr8,_fqr34,_fqr35,_fqr10,_fqr68,_fqr69,_fqr60,_fqr61],[2,344976614,55458328,108576390,2523192378,136363636,35409710,2999052221744,304557937,947790256,145778194,64000,64000,4322388644,851158570,172486308,681793675,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr70,_fqr2,_fqr3,_fqr4,_fqr6,_fqr62,_fqr7,_fqr63,_fqr23,_fqr9,_fqr10,_fqr68,_fqr69,_fqr64],[2,344976614,55458328,108576390,14768265,358317154,136363636,35409710,3000000012000,3636403600,223156906,3636403600,3394328110,1132257806,231370594,851158570,172486308,45455045]⟩,⟨[_fqr212,_fqr1,_fqr18,_fqr19,_fqr21,_fqr3,_fqr4,_fqr36,_fqr6,_fqr62,_fqr7,_fqr63,_fqr23,_fqr9,_fqr10,_fqr68,_fqr69,_fqr66],[2,344976614,55458328,108576390,923869165,136363636,35409710,536015481,3000000012000,2645837669,223156906,2645837669,2499995475,1132257806,1140471494,851158570,172486308,45455045]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr2,_fqr21,_fqr154,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr16,_fqr95,_fqr92,_fqr96],[10,277291640,542881950,7583397120,8692095938,1226896626,9082749412,7276887114,7958705294,177048550,454550450,14994896663235,5103396765,1724883070,11978040284,1133880507,862431540,9082749412]⟩,⟨[_fqr213,_fqr74,_fqr70,_fqr2,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr90,_fqr16,_fqr101,_fqr14,_fqr100,_fqr96,_fqr54,_fqr183,_fqr56],[10,542881950,7583397120,8692095938,7276887114,7958705294,177048550,454550450,15000000060000,1724883070,11978040284,1996312047,277291640,862431540,9082749412,(-1226896626),(-9082749412),10206793530]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr2,_fqr28,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr94,_fqr90,_fqr97,_fqr98,_fqr111,_fqr112,_fqr100],[1,27729164,54288195,492771348,4794870379,3015337410,68181818,17704855,1499557848891,45455045,442157109,45455045,172488307,618745854,220113319,2024797187,289214150,86243154]⟩,⟨[_fqr213,_fqr1,_fqr70,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr113,_fqr114,_fqr14,_fqr115,_fqr119,_fqr117,_fqr120],[6,1034929842,4550038272,7703128444,6530061554,409090908,106229130,272730270,8996937997941,3062038059,13418093858,(-4759297440),2958673294,166374984,325729170,4541374706,517458924,4541374706]⟩,⟨[_fqr213,_fqr1,_fqr70,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr113,_fqr114,_fqr124,_fqr122,_fqr15,_fqr123,_fqr120],[6,1034929842,4550038272,7703128444,6530061554,409090908,106229130,272730270,8996937997941,3062038059,13418093858,(-4759297440),2958673294,4541374706,166374984,325729170,517458924,4541374706]⟩,⟨[_fqr213,_fqr1,_fqr70,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr113,_fqr114,_fqr128,_fqr122,_fqr126,_fqr127,_fqr120],[6,1034929842,4550038272,7703128444,6530061554,409090908,106229130,272730270,8996937997941,3062038059,13418093858,(-4759297440),2958673294,4541374706,166374984,325729170,517458924,4541374706]⟩,⟨[_fqr213,_fqr70,_fqr2,_fqr3,_fqr13,_fqr5,_fqr6,_fqr52,_fqr22,_fqr90,_fqr113,_fqr114,_fqr130,_fqr138,_fqr139,_fqr136,_fqr140,_fqr120],[6,1786363641,7201772298,409090908,106229130,272730270,8996937997941,2763674631,3062038059,1034929842,(-4759297440),2958673294,3265030777,166374984,325729170,2395612884,517458924,1527022002]⟩,⟨[_fqr213,_fqr1,_fqr74,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr91,_fqr149,_fqr150,_fqr151,_fqr101,_fqr14,_fqr100],[6,1034929842,325729170,2070021698,563556589,9584834972,106229130,272730270,8996937997941,3062038059,6373634092,446924668,4996962940,554349409,(-5560519529),1308657110,166374984,517458924]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr20,_fqr2,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr149,_fqr151,_fqr152,_fqr153],[10,1724883070,277291640,542881950,375308174,733390644,1226896626,1124044118,15235592408,177048550,454550450,14994896663235,5103396765,10253157214,7958705294,(-9082749412),1996312047,862431540]⟩,⟨[_fqr213,_fqr1,_fqr20,_fqr2,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr149,_fqr151,_fqr155,_fqr14,_fqr115,_fqr156],[10,1724883070,375308174,733390644,1226896626,1124044118,15235592408,177048550,454550450,14994896663235,5103396765,10253157214,7958705294,(-9082749412),1996312047,277291640,542881950,862431540]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr2,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr149,_fqr151,_fqr162,_fqr15,_fqr163,_fqr164],[8,1379906456,221833312,286465976,1281763840,1049358564,12338597196,141638840,363640360,11995917330588,4082717412,8652895580,6442025870,(-7491384434),1634580455,434305560,689945232,375308174]⟩,⟨[_fqr213,_fqr1,_fqr74,_fqr70,_fqr21,_fqr28,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr166,_fqr151,_fqr167,_fqr131,_fqr169,_fqr14,_fqr163],[6,1034929842,325729170,2178162244,5148562620,1198855038,409090908,106229130,8996937997941,272730270,3062038059,2099145758,6570167544,5578615578,9491157022,(-1735284900),166374984,517458924]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr28,_fqr3,_fqr13,_fqr37,_fqr94,_fqr91,_fqr166,_fqr151,_fqr167,_fqr131,_fqr170,_fqr100,_fqr32,_fqr171],[9,1552394763,249562476,488593755,1656397548,613636362,159343695,3413429673,560576818,6020702092,10800282475,33885747632,3974006491,31691472813,5875690590,776188386,13492636336710,409095405]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr2,_fqr3,_fqr13,_fqr6,_fqr22,_fqr166,_fqr151,_fqr131,_fqr170,_fqr100,_fqr177,_fqr178,_fqr46,_fqr180],[2,344976614,55458328,108576390,145842194,136363636,35409710,2998979332647,1020679353,1402822610,4719946687,5411071256,851158570,172486308,56928407,45455045,6064656503,1189186213]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr70,_fqr2,_fqr3,_fqr13,_fqr6,_fqr151,_fqr167,_fqr131,_fqr170,_fqr100,_fqr178,_fqr54,_fqr183,_fqr56],[6,1034929842,166374984,325729170,4550038272,3627593420,409090908,106229130,9000000036000,4553718188,9776907094,13854841342,2553475710,517458924,136365135,(-20742873646),3190066838,6124076118]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr70,_fqr2,_fqr154,_fqr3,_fqr13,_fqr6,_fqr22,_fqr151,_fqr131,_fqr100,_fqr191,_fqr192,_fqr46,_fqr193],[8,1379906456,221833312,434305560,13339524896,25145474552,446313812,545454544,141638840,11995917330588,4082717412,(-2264515612),1800842064,689945232,2847470617,181820180,28122743240,25008419588]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr20,_fqr2,_fqr3,_fqr13,_fqr6,_fqr22,_fqr91,_fqr166,_fqr151,_fqr131,_fqr170,_fqr100,_fqr197,_fqr199],[2,344976614,55458328,108576390,538145024,366507892,136363636,35409710,2998979332647,1020679353,6121584910,3407747952,9545536500,7042549514,1305709020,172486308,1132257806,90910090]⟩,⟨[_fqr213,_fqr1,_fqr73,_fqr74,_fqr70,_fqr28,_fqr154,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr166,_fqr151,_fqr167,_fqr131,_fqr100,_fqr200],[42,7244508894,1164624888,2280104190,10098573088,13540547886,5148562620,2863636356,743603910,62978565985587,1909111890,21434266413,19842582926,56288298048,28753183806,66438099154,3622212468,12146994300]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr20,_fqr2,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr149,_fqr151,_fqr201,_fqr202,_fqr156,_fqr203],[10,277291640,542881950,375308174,733390644,1226896626,1124044118,15235592408,177048550,454550450,14994896663235,5103396765,7958705294,(-9082749412),(-11978040284),(-1724883070),862431540,1996312047]⟩,⟨[_fqr213,_fqr74,_fqr20,_fqr2,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr149,_fqr151,_fqr201,_fqr202,_fqr156,_fqr204,_fqr14],[10,542881950,375308174,733390644,1226896626,1124044118,15235592408,177048550,454550450,14994896663235,5103396765,7958705294,(-9082749412),(-11978040284),(-1724883070),862431540,1996312047,277291640]⟩]
private theorem _fqk10:FQ.allOk 17 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr213,_fqr73,_fqr74,_fqr154,_fqr3,_fqr13,_fqr5,_fqr6,_fqr110,_fqr22,_fqr166,_fqr151,_fqr167,_fqr201,_fqr202,_fqr156,_fqr46,_fqr205],[110,3050208040,5971701450,48938353892,7499999980,1947534050,1688508641,164943863295585,3311546309,56137364415,80105822011,194690658450,7774928428,137020072796,(-18973713770),9486746940,305587456338,28436539218]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr2,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr151,_fqr201,_fqr202,_fqr156,_fqr54,_fqr183,_fqr56,_fqr203],[10,277291640,542881950,7583397120,8692095938,7276887114,7958705294,177048550,454550450,15000000060000,(-9082749412),(-11978040284),(-1724883070),862431540,(-1226896626),(-9082749412),10206793530,1996312047]⟩,⟨[_fqr213,_fqr74,_fqr70,_fqr2,_fqr79,_fqr80,_fqr13,_fqr5,_fqr6,_fqr151,_fqr201,_fqr202,_fqr156,_fqr54,_fqr183,_fqr56,_fqr204,_fqr14],[10,542881950,7583397120,8692095938,7276887114,7958705294,177048550,454550450,15000000060000,(-9082749412),(-11978040284),(-1724883070),862431540,(-1226896626),(-9082749412),10206793530,1996312047,277291640]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr2,_fqr3,_fqr13,_fqr6,_fqr110,_fqr151,_fqr167,_fqr201,_fqr202,_fqr156,_fqr54,_fqr183,_fqr56,_fqr205],[3,83187492,162864585,2138654001,450145360,204545454,53114565,4500000018000,136365135,1185938014,4888453547,4228113590,(-517464921),258729462,(-10371436823),1049572879,3062038059,867642450]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr20,_fqr2,_fqr21,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr149,_fqr151,_fqr206,_fqr207,_fqr156,_fqr208],[30,831874920,1628645850,1125924522,2200171932,3680689878,3372132354,45706777224,531145650,1363651350,44984689989705,15310190295,23876115882,(-27248248236),(-34209237782),1724883070,2587294620,5988936141]⟩,⟨[_fqr213,_fqr2,_fqr154,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr166,_fqr149,_fqr151,_fqr167,_fqr206,_fqr207,_fqr156,_fqr209,_fqr14,_fqr115],[96,20793977496,12263099484,131035983852,1699666080,4363684320,143951007967056,48992608944,4009893162,68790719190,(-69024139188),4668299730,(-89168623216),5519625824,8279342784,15358169835,2661999744,5211666720]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr28,_fqr154,_fqr3,_fqr13,_fqr6,_fqr110,_fqr22,_fqr166,_fqr151,_fqr167,_fqr206,_fqr207,_fqr156,_fqr210],[42,1164624888,2280104190,10098573088,13540547886,5148562620,2863636356,743603910,62978565985587,1909111890,21434266413,19842582926,56288298048,28753183806,61608426558,2414836298,3622212468,12146994300]⟩,⟨[_fqr213,_fqr73,_fqr74,_fqr70,_fqr2,_fqr79,_fqr13,_fqr5,_fqr6,_fqr22,_fqr94,_fqr90,_fqr166,_fqr149,_fqr151,_fqr167,_fqr211,_fqr156],[7,194104148,380017365,1365414781,5867953108,5075240954,123933985,318185315,10497960551700,2039490300,1021924957,275688259,1166706363,2776256840,(-298062708),2324648717,931729890,603702078]⟩]
private theorem _fqk11:FQ.allOk 17 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr7,_fqr94,_fqr16,_fqr91,_fqr113,_fqr114,_fqr14,_fqr115,_fqr116,_fqr117,_fqr118],[10,1791842520,17178453010,2879078598,681818180,227097810,454550450,15000000060000,17058609874,9117059748,10410323496,6237631150,(-7748434650),7941550126,249344150,483668710,2279264937,895912210,2279264937]⟩,⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr7,_fqr94,_fqr16,_fqr91,_fqr113,_fqr114,_fqr121,_fqr122,_fqr15,_fqr123,_fqr118],[10,1791842520,17178453010,2879078598,681818180,227097810,454550450,15000000060000,17058609874,9117059748,10410323496,6237631150,(-7748434650),7941550126,2279264937,249344150,483668710,895912210,2279264937]⟩,⟨[_fqr89,_fqr1,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr7,_fqr94,_fqr16,_fqr91,_fqr113,_fqr114,_fqr125,_fqr122,_fqr126,_fqr127,_fqr118],[10,1791842520,17178453010,2879078598,681818180,227097810,454550450,15000000060000,17058609874,9117059748,10410323496,6237631150,(-7748434650),7941550126,2279264937,249344150,483668710,895912210,2279264937]⟩,⟨[_fqr89,_fqr2,_fqr28,_fqr3,_fqr13,_fqr5,_fqr6,_fqr7,_fqr94,_fqr90,_fqr91,_fqr113,_fqr114,_fqr115,_fqr134,_fqr135,_fqr136,_fqr137,_fqr118],[10,17178453010,2879078598,681818180,227097810,454550450,15000000060000,17058609874,9117059748,1791842520,6237631150,(-7748434650),7941550126,245572343,249344150,238096367,12202166016,895912210,2279264937]⟩,⟨[_fqr213,_fqr1,_fqr70,_fqr2,_fqr21,_fqr154,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr113,_fqr114,_fqr14,_fqr115,_fqr116,_fqr117,_fqr118],[10,1724883070,7583397120,8010277758,1226896626,9082749412,681818180,177048550,454550450,14994896663235,5103396765,10253157214,(-7932162400),7958705294,277291640,542881950,2270687353,862431540,2270687353]⟩,⟨[_fqr213,_fqr1,_fqr70,_fqr2,_fqr21,_fqr154,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr113,_fqr114,_fqr121,_fqr122,_fqr15,_fqr123,_fqr118],[10,1724883070,7583397120,8010277758,1226896626,9082749412,681818180,177048550,454550450,14994896663235,5103396765,10253157214,(-7932162400),7958705294,2270687353,277291640,542881950,862431540,2270687353]⟩,⟨[_fqr213,_fqr1,_fqr70,_fqr2,_fqr21,_fqr154,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr16,_fqr113,_fqr114,_fqr125,_fqr122,_fqr126,_fqr127,_fqr118],[10,1724883070,7583397120,8010277758,1226896626,9082749412,681818180,177048550,454550450,14994896663235,5103396765,10253157214,(-7932162400),7958705294,2270687353,277291640,542881950,862431540,2270687353]⟩,⟨[_fqr213,_fqr70,_fqr2,_fqr21,_fqr154,_fqr3,_fqr13,_fqr5,_fqr6,_fqr22,_fqr90,_fqr113,_fqr114,_fqr14,_fqr134,_fqr135,_fqr136,_fqr137,_fqr118],[10,7583397120,8010277758,1226896626,9082749412,681818180,177048550,454550450,14994896663235,5103396765,1724883070,(-7932162400),7958705294,274349317,2942323,542881950,11978040284,862431540,2270687353]⟩]
private theorem _fqk12:FQ.allOk 18 _fqc12=true:=by decide +kernel
end _FQCerts

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71PX85smallx0q0:Rules53 .p 64 ⟨3256821182,3188639364,-4999997000,774843465,1725172535,-2500000000,-695915598,0,179184252,3123763115,45455045,1500000006000,-782379600,22709781,24934415,48366871,89591221⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3 z0x4)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ut ez erz az z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz av erz z0x0 z0x1 d0x0 d0x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av yn ya erz z0x0 z0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d1x3)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d4x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 re ut erz z0x0 z0x1 d1x3 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0 d4x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut uv av ez erz z0x0 z0x1 d1x2 d1x3)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 h.oddLimit ut yn ay erz hz.hw z0x0 z0x1 d2x0 d3x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit re ut ay erz z0x0 z0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 h.oddLimit ut yn ay erz hz.hw z0x0 z0x1 d2x0 d3x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d2x1 d2x5 ve vr vw)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pole.1 ut rb ez erz z0x0 z0x1 z0x2)
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz av erz z0x0 z0x1 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv rb ez ezr z0x0 z0x1 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut uv av ez erz z0x0 z0x1 d0x2 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz h.pay.pole.1 h.oddLimit un uv ay ez ezr erz z0x0 z0x1 d0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ez kz kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut ez kz kwz z0x0 z0x1 z0x2)
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 0 h.q.hv.1 ez kwz z0x0 d0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk z0x1 d0x0 d2x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d1x0 d2x0 d2x3 d2x5 ve)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ez z0x0 z0x1 d0x0 d1x0 d1x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 23 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 8 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 24 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x1 z0x2)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 25 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg ie z0x0 z0x1 z0x2 d0x0)
   ·rcases step53 r (65) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 26 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut cm hg ef gr z0x0 z0x1 z0x2 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk2 0 hg z0x0 d0x0 d1x0 d2x1 d2x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 9 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm ie z0x0 z0x1 z0x2 d0x0 d1x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 10 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av cm ie gr her hw z0x0 z0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 0 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs hL hX wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 11 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg ie hk hs hL hX wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 1 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 12 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg ie hk hs wax0 wax1 wax2 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 2 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 13 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg ie hk hs wax0 wax1 wax2 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 27 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 ut hk hs rv g0x0 wax0 wax1 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 3 ζ h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av cm ie hk hs hX lmu xmu g0x0 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 14 ζ h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut cm ie hk hs rv lmu xmu g0x0 y d0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 15 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut hg ie la hw high.eq wax0 wax1 wax2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg ie la high.eq wax0 wax1)
   ·rcases step53 r (52) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hg la high.eq wax0 wax1 wax2 wax3 d1x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk2 1 hg high.eq wax0 d0x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 28 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie g0x0 wax0 wax1 wax2 wax3 d0x0)
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 18 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 29 ζ h.q.hc h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie g0x0 wax0 wax1 wax2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 19 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut ie lm high.eq high.w2 high.w5 g0x0 wax0 wax1 wax2)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz uv ie lm high.eq high.w2 high.w5 g0x0 wax0 wax1 d0x0 d0x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 21 ζ h.q.hc h.q.hL h.q.hX h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x2 d0x3 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x0 d1x1 d1x5)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax1 eq7 d0x3 d1x0 d2x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2 d0x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d0x1 d0x2 d0x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 27 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av ie la high.eq g0x0 g0x1 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 28 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av ie la high.eq g0x0 g0x1 y d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 29 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 30 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av ie la high.eq g0x0 g0x1 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 31 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 0 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie la high.eq high.w2 g0x1 y)
theorem pay71PX85mediumx0q0:Rules53 .p 64 ⟨3256821182,3188639364,-3060792455,793216240,1706799760,-2500000000,-686120407,0,172488307,1741660288,45455045,1500000006000,-791234161,17704855,27729164,54288195,86243154⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 9 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3 z0x4)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ut ez erz az z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz av erz z0x0 z0x1 d0x0 d0x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk7 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz av erz z0x0 z0x1 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d1x3)
    ·rcases h.zero66 with d2x0|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d2x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz hz.hw z0x0 z0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut yn ya erz z0x0 z0x1 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d3x0)
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d3x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut av erz z0x0 z0x1 d1x3 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 h.oddLimit ut yn erz z0x0 z0x1 d2x0 d3x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 re ut ue yn ya erz z0x0 z0x1 d1x2 d1x3)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 ut erz z0x0 z0x1 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x0)
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d1x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 h.oddLimit ut ay erz z0x0 z0x1 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ue erz z0x0 z0x1 d2x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.pay.pole.1 ut rb ez erz z0x0 z0x1 z0x2)
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz av erz z0x0 z0x1 d0x0 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut uv rb ez ezr z0x0 z0x1 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 re ut ue yn ya erz z0x0 z0x1 d0x2 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut ez kz kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut ez kz kwz z0x0 z0x1 z0x2)
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 0 h.q.hv.1 ez kwz z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ez kz z0x1 d0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg z0x0 z0x1 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 16 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm ie gr her z0x1 z0x2)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 17 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut cm hg z0x0 z0x1 z0x2 d0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 18 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut cm ef gr her z0x0 z0x1 z0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 13 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 cm hg z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av cm gr her hw z0x0 z0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs hL hX wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs hL hX wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs wax0 wax1 wax2 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut hg hk hs wax0 wax1 wax2 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 19 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 re ut hk hs rv g0x0 wax0 wax1 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 ut cm hk hs hL lmu xmu g0x0 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 18 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 re ut cm hk hs rv lmu xmu g0x0 y d0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 19 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hg ie la hw high.eq wax0 wax1 wax2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hg la high.eq wax0 wax1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hg la high.eq wax0 wax1 wax2 wax3)
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 22 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut hg la high.eq wax0 wax1 wax2 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ie g0x0 wax0 wax1 wax2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut lm high.eq high.w2 g0x0 wax0 wax1 wax2)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 24 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz uv av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x1)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (20) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
       ·rcases step53 r (42) with d3x0|d3x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk2 2 h.q.ha hg high.eq d0x1 d2x0 d3x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 d0x2 d0x3 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 d0x3 d1x0 d1x1 d1x5)
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (69) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 2 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax1 eq7 d0x3 d1x0 d2x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d0x1 d0x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 d0x1 d0x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 30 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut la high.eq g0x0 g0x1 y d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 31 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut la high.eq g0x0 g0x1 y d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 0 ζ h.q.hL h.q.hX h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0)
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut la high.eq g0x0 g0x1 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 5 ζ h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 ut lm la high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor ut lm high.eq high.w2 g0x0 g0x1 y d0x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
