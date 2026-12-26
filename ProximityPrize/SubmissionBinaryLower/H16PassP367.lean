import ProximityPrize.SubmissionBinaryLower.LocalF128At1024x65
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 5944339829 (.sub (.v 0) (.v 1))) (.mul 5944339829 (.v 1))) (.mul (-5395520094) (.v 2))) (.mul 1905129942 (.v 3))) (.mul 2625802761 (.sub (.v 4) (.v 5)))) (.mul (-1413420126) (.v 6))) (.mul (-1290702487) (.sub (.v 7) (.v 5)))) (.mul 227329968 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 333246026 (.v 11))) (.mul 36952774 (.v 12))) (.mul 252056128 (.v 10))) (.mul 100 (.v 13))) (.mul 153868385 (.v 14))) (.mul 135954744 (.v 15))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr5:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr9:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def _fqr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr15:FQ.R:=.le (.k 16) (.v 13)
private noncomputable def _fqr16:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def _fqr17:FQ.R:=.le (.neg (.k 16)) (.v 14)
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr19:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr20:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def _fqr22:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)
private noncomputable def _fqr23:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr24:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr25:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr26:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def _fqr27:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def _fqr28:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def _fqr29:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr30:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def _fqr32:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def _fqr33:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def _fqr34:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def _fqr35:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 8)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def _fqr36:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 8)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def _fqr37:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def _fqr38:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 12) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def _fqr39:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr40:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def _fqr41:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr42:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr43:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr44:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def _fqr45:FQ.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def _fqr46:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr47:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr48:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (-2) (.k 16))
private noncomputable def _fqr49:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 3))
private noncomputable def _fqr50:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr51:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr52:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def _fqr53:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr54:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr55:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 5944339829 (.sub (.v 0) (.v 1))) (.mul 5944339829 (.v 1))) (.mul (-5395520094) (.v 2))) (.mul 1905129942 (.v 3))) (.mul 2625802761 (.sub (.v 4) (.v 5)))) (.mul (-1413420126) (.v 6))) (.mul (-1290702487) (.sub (.v 7) (.v 5)))) (.mul 227329968 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 333246026 (.v 11))) (.mul 5000 (.v 6))) (.mul 36952774 (.v 12))) (.mul 252056128 (.v 10))) (.mul (-1431196006) (.v 13))) (.mul 100 (.v 14))) (.mul 153868385 (.v 15))) (.mul 135954744 (.v 16))) (.k 0)
private noncomputable def _fqr56:FQ.R:=.le (.neg (.k 16)) (.v 15)
private noncomputable def _fqr57:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def _fqr58:FQ.R:=.le (.sub (.v 13) (.k 16)) (.v 11)
private noncomputable def _fqr59:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def _fqr60:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def _fqr61:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr62:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr63:FQ.R:=.le (.add (.mul 2 (.v 13)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def _fqr64:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def _fqr65:FQ.R:=.le (.mul (-6) (.k 16)) (.v 16)
private noncomputable def _fqr66:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def _fqr67:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr68:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def _fqr69:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr70:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr71:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr72:FQ.R:=.eq (.v 13) (.k 16)
private noncomputable def _fqr73:FQ.R:=.eq (.v 13) (.mul 2 (.k 16))
private noncomputable def _fqr74:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def _fqr75:FQ.R:=.eq (.v 13) (.mul 3 (.k 16))
private noncomputable def _fqr76:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def _fqr77:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def _fqr78:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def _fqr79:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr80:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def _fqr81:FQ.R:=.le (.mul (-4) (.k 16)) (.v 16)
private noncomputable def _fqr82:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 13))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr83:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr84:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def _fqr85:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def _fqr86:FQ.R:=.le (.mul 1 (.k 16)) (.v 16)
private noncomputable def _fqr87:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def _fqr88:FQ.R:=.le (.mul 6 (.k 16)) (.v 16)
private noncomputable def _fqr89:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr90:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr91:FQ.R:=.le (.mul 4 (.k 16)) (.v 15)
private noncomputable def _fqr92:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 15)
private noncomputable def _fqr93:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def _fqr94:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def _fqr95:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr96:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr97:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr98:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr99:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def _fqr100:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr101:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr102:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def _fqr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 16))
private noncomputable def _fqr104:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def _fqr105:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def _fqr106:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr107:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr108:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 4)) (.sub (.mul 2 (.v 5)) (.v 6))
private noncomputable def _fqr109:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def _fqr110:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 3)) (.v 8))
private noncomputable def _fqr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 3 (.k 16))
private noncomputable def _fqr112:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 6))
private noncomputable def _fqr113:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def _fqr115:FQ.R:=.le (.mul (-3) (.k 16)) (.v 16)
private noncomputable def _fqr116:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr117:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr118:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def _fqr119:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def _fqr120:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr121:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def _fqr122:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 4 (.k 16))
private noncomputable def _fqr123:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 5))
private noncomputable def _fqr124:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.v 2)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr125:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def _fqr126:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 8))
private noncomputable def _fqr127:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 4 (.k 16))
private noncomputable def _fqr128:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def _fqr129:FQ.R:=.le (.v 8) (.k 12)
private noncomputable def _fqr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def _fqr131:FQ.R:=.le (.mul (-2) (.k 16)) (.v 16)
private noncomputable def _fqr132:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def _fqr133:FQ.R:=.le (.v 7) (.k 19)
private noncomputable def _fqr134:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 7)
private noncomputable def _fqr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def _fqr136:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def _fqr137:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def _fqr138:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 3 (.v 7))) (.mul 4 (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def _fqr139:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 2)) (.v 8))
private noncomputable def _fqr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def _fqr141:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def _fqr143:FQ.R:=.le (.mul 0 (.k 16)) (.v 16)
private noncomputable def _fqr144:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def _fqr145:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def _fqr146:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def _fqr147:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr148:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr149:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr150:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def _fqr151:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def _fqr152:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr153:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 7))
private noncomputable def _fqr154:FQ.R:=.eq (.v 5) (.k 16)
private noncomputable def _fqr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul 5 (.k 16))
private noncomputable def _fqr156:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def _fqr157:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def _fqr158:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 3)) (.v 5)) (.v 6))
private noncomputable def _fqr159:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def _fqr160:FQ.R:=.le (.sub (.add (.mul 3 (.v 0)) (.v 1)) (.mul 2 (.v 2))) (.sub (.add (.add (.sub (.mul 2 (.v 6)) (.v 4)) (.k 1)) (.v 0)) (.v 5))
private noncomputable def _fqr161:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul 2 (.k 5))
private noncomputable def _fqr162:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr163:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def _fqr164:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def _fqr166:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr167:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def _fqr168:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr169:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr170:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr171:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def _fqr172:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def _fqr173:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def _fqr174:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def _fqr175:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def _fqr176:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 16))
private noncomputable def _fqr178:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def _fqr179:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr180:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr181:FQ.R:=.eq (.v 2) (.k 16)
private noncomputable def _fqr182:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5)))
private noncomputable def _fqr183:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr184:FQ.R:=.le (.v 6) (.k 17)
private noncomputable def _fqr185:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def _fqr186:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def _fqr187:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def _fqr188:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr189:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr190:FQ.R:=.le (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.mul 4 (.v 4)))
private noncomputable def _fqr191:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def _fqr192:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def _fqr193:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul 3 (.v 0)) (.v 4)) (.mul 2 (.v 1)))
private noncomputable def _fqr194:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def _fqr195:FQ.R:=.le (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def _fqr196:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def _fqr197:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 3)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def _fqr198:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr199:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 16))
private noncomputable def _fqr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 16))
private noncomputable def _fqr201:FQ.R:=.le (.mul 11 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr202:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def _fqr203:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr204:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def _fqr205:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 278412983 (.sub (.v 0) (.v 1))) (.mul 275743634 (.v 1))) (.mul (-282665429) (.v 2))) (.mul 100000200 (.v 3))) (.mul 118268338 (.sub (.v 4) (.v 5)))) (.mul (-57475176) (.v 6))) (.mul (-71822490) (.sub (.v 7) (.v 5)))) (.mul 5514864 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17966444 (.v 11))) (.mul 17707885 (.v 10))) (.mul 15812170 (.v 12))) (.mul 5450237 (.v 13))) (.mul 3166738 (.v 14))) (.mul 4405429 (.v 15))) (.k 0)
private noncomputable def _fqr206:FQ.R:=.le (.k 16) (.v 12)
private noncomputable def _fqr207:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def _fqr208:FQ.R:=.le (.mul (-2) (.k 16)) (.v 14)
private noncomputable def _fqr209:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr210:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 278412983 (.sub (.v 0) (.v 1))) (.mul 275743634 (.v 1))) (.mul (-282665429) (.v 2))) (.mul 100000200 (.v 3))) (.mul 118268338 (.sub (.v 4) (.v 5)))) (.mul (-57475176) (.v 6))) (.mul (-71822490) (.sub (.v 7) (.v 5)))) (.mul 5514864 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17966444 (.v 11))) (.mul 50 (.v 6))) (.mul 17707885 (.v 10))) (.mul (-57733685) (.v 12))) (.mul 15812170 (.v 13))) (.mul 5450237 (.v 14))) (.mul 3166738 (.v 15))) (.mul 4405429 (.v 16))) (.k 0)
private noncomputable def _fqr212:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr213:FQ.R:=.le (.sub (.v 12) (.k 16)) (.v 11)
private noncomputable def _fqr214:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def _fqr215:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 12))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr216:FQ.R:=.le (.sub (.mul 4 (.v 12)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr217:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def _fqr218:FQ.R:=.le (.k 16) (.v 15)
private noncomputable def _fqr219:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr220:FQ.R:=.eq (.v 12) (.k 16)
private noncomputable def _fqr221:FQ.R:=.le (.mul 4 (.k 16)) (.v 14)
private noncomputable def _fqr222:FQ.R:=.le (.mul 3 (.k 16)) (.v 15)
private noncomputable def _fqr223:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 14)
private noncomputable def _fqr224:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 16))) (.v 15)
private noncomputable def _fqr225:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def _fqr226:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def _fqr227:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def _fqr228:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 3))) (.mul 5 (.k 16))
private noncomputable def _fqr229:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def _fqr230:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 1)
private noncomputable def _fqr231:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul 2 (.k 5))
private noncomputable def _fqr232:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def _fqr233:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def _fqr234:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def _fqr235:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def _fqr236:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def _fqr237:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def _fqr238:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def _fqr239:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 5))
private noncomputable def _fqr240:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def _fqr241:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def _fqr242:FQ.R:=.le (.sub (.v 2) (.v 3)) (.v 2)
private noncomputable def _fqr243:FQ.R:=.le (.add (.v 5) (.v 1)) (.v 0)
private noncomputable def _fqr244:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 2)) (.v 7))
private noncomputable def _fqr245:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 8) (.v 7)) (.v 6)))
private noncomputable def _fqr246:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 8)) (.mul 4 (.v 6))) (.v 2)) (.v 0))) (.mul 35 (.v 0))) (.k 25)) (.mul 21 (.v 5))) (.v 9)
private noncomputable def _fqr247:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def _fqr248:FQ.R:=.le (.v 9) (.k 231)
private noncomputable def _fqr249:FQ.R:=.le (.v 6) (.k 22)
private noncomputable def _fqr250:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
private noncomputable def _fqr251:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def _fqr252:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 6)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr253:FQ.R:=.le (.v 6) (.k 11)
private noncomputable def _fqr254:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def _fqr255:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 4)
private noncomputable def _fqr256:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr257:FQ.R:=.eq (.v 12) (.mul 2 (.k 16))
private noncomputable def _fqr258:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def _fqr259:FQ.R:=.eq (.v 12) (.mul 3 (.k 16))
private noncomputable def _fqr260:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr188,_fqr189],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr106,_fqr228,_fqr229,_fqr230,_fqr231],[4,1,4,4,4]⟩]
private theorem _fqk1:FQ.allOk 4 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr2,_fqr96,_fqr29,_fqr152,_fqr156,_fqr227],[7,3,1,1,1,2]⟩]
private theorem _fqk2:FQ.allOk 5 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr2,_fqr46,_fqr47,_fqr48,_fqr49],[4,4,4,1,4]⟩,⟨[_fqr106,_fqr50,_fqr190,_fqr191,_fqr192,_fqr193],[2,1,1,(-3),1,1]⟩,⟨[_fqr194,_fqr195,_fqr196,_fqr192,_fqr197],[1,1,(-5),1,1]⟩]
private theorem _fqk3:FQ.allOk 6 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr106,_fqr50,_fqr107,_fqr157,_fqr158,_fqr159,_fqr160,_fqr161],[1,3,2,2,(-1),2,1,3]⟩,⟨[_fqr2,_fqr96,_fqr29,_fqr157,_fqr168,_fqr169,_fqr170,_fqr171],[3,3,5,6,1,(-1),1,9]⟩,⟨[_fqr2,_fqr96,_fqr242,_fqr137,_fqr251,_fqr252,_fqr247,_fqr253],[3,2,3,4,1,1,3,6]⟩]
private theorem _fqk4:FQ.allOk 7 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr2,_fqr96,_fqr29,_fqr97,_fqr98,_fqr99,_fqr100,_fqr101,_fqr102],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr96,_fqr29,_fqr97,_fqr98,_fqr99,_fqr100,_fqr101,_fqr103],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr96,_fqr29,_fqr97,_fqr98,_fqr99,_fqr101,_fqr135,_fqr136],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr2,_fqr96,_fqr29,_fqr152,_fqr153,_fqr154,_fqr155,_fqr156,_fqr41],[14,6,2,2,4,8,1,10,4]⟩,⟨[_fqr106,_fqr179,_fqr180,_fqr181,_fqr182,_fqr141,_fqr183,_fqr184],[14,4,12,8,3,6,6,12]⟩,⟨[_fqr2,_fqr236,_fqr237,_fqr238,_fqr239,_fqr240,_fqr241],[3,1,3,1,2,2,1]⟩]
private theorem _fqk5:FQ.allOk 8 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr106,_fqr50,_fqr107,_fqr97,_fqr3,_fqr108,_fqr109,_fqr110,_fqr111,_fqr112],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr106,_fqr50,_fqr107,_fqr97,_fqr3,_fqr108,_fqr109,_fqr110,_fqr122,_fqr123],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr2,_fqr50,_fqr29,_fqr124,_fqr99,_fqr125,_fqr126,_fqr127,_fqr128,_fqr129],[14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[_fqr106,_fqr50,_fqr29,_fqr97,_fqr137,_fqr138,_fqr139,_fqr140,_fqr123,_fqr141],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem _fqk6:FQ.allOk 9 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr50,_fqr242,_fqr137,_fqr243,_fqr244,_fqr245,_fqr246,_fqr247,_fqr248,_fqr249],[19,21,45,80,21,(-40),10,1,45,1,100]⟩]
private theorem _fqk7:FQ.allOk 10 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14],[3,999738078,8245522200,720786698,955746254,300,110858322,2120148192,3111240126,681989904,4240260378,3853019763,1960614953,461605155,407864232]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr15,_fqr16],[3,999738078,8245522200,720786698,955746254,110858322,2120148192,3111240126,681989904,4240260378,3853019763,1960614953,461605155,300,407864232]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr5,_fqr6,_fqr8,_fqr9,_fqr10,_fqr19,_fqr20,_fqr21,_fqr22,_fqr23],[2,666492052,307736770,2568679842,5497014800,200,73905548,1760880676,454659936,2670200548,2725319546,3666345312,(-952564971),271909488,1413432128]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr24,_fqr5,_fqr25,_fqr7,_fqr26,_fqr8,_fqr27,_fqr10,_fqr21,_fqr22,_fqr28],[4,1332984104,615473540,1357549240,13550526520,7855243080,400,13499931900,2826864256,147811096,6567796456,909319872,6863418648,(-5840017851),543818976,14557062868]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr29,_fqr5,_fqr25,_fqr7,_fqr30,_fqr9,_fqr27,_fqr19,_fqr21,_fqr22,_fqr31],[2,666492052,307736770,7629629746,1345490173,5687566928,200,70692429,1413432128,1789760210,155824625,298835311,8608831298,(-1322092711),271909488,36952774]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr5,_fqr25,_fqr7,_fqr8,_fqr9,_fqr10,_fqr19,_fqr20,_fqr21,_fqr22,_fqr32],[2,666492052,307736770,3677263062,2836415072,200,369527740,1413432128,282769716,454659936,1931145068,3464375026,3666345312,(-1322092711),271909488,36952774]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr19,_fqr33,_fqr20,_fqr21,_fqr22,_fqr34],[2,666492052,307736770,4416318542,1727831852,200,1413432128,282769716,454659936,1931145068,3464375026,1108583220,2927289832,(-1322092711),271909488,36952774]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr5,_fqr7,_fqr8,_fqr9,_fqr27,_fqr10,_fqr19,_fqr20,_fqr21,_fqr22,_fqr35],[6,1999476156,923210310,11401316926,9248300696,600,4240296384,3804531068,624924328,739055480,7271546164,8915014118,12477146896,(-3966278133),815728464,18476387]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr5,_fqr7,_fqr8,_fqr9,_fqr27,_fqr10,_fqr19,_fqr20,_fqr21,_fqr22,_fqr36],[12,3998952312,1846420620,22802633852,17757545912,1200,8480592768,4652840216,1988904136,739055480,13064981368,19308139196,24954293792,(-7932556266),1631456928,18476387]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr19,_fqr20,_fqr21,_fqr15,_fqr16],[2,666492052,307736770,2568679842,5497014800,73905548,1413432128,1760880676,454659936,2670200548,2725319546,3666345312,(-952564971),200,271909488]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr18,_fqr2,_fqr5,_fqr7,_fqr37,_fqr9,_fqr38,_fqr10,_fqr19,_fqr20,_fqr39,_fqr40],[6,1999476156,923210310,7706039526,601351580,600,230118078,2236445154,1363979808,73905548,3576268764,12610291518,10999035936,3596750393,815728464]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr41,_fqr2,_fqr5,_fqr6,_fqr7,_fqr37,_fqr42,_fqr9,_fqr11,_fqr43,_fqr44,_fqr45],[4,1332984104,615473540,5653680504,5653628504,400,147811096,243488600,2583375656,1992289528,909319872,10791040188,5340401096,2625802761,543818976]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr41,_fqr2,_fqr6,_fqr7,_fqr37,_fqr42,_fqr9,_fqr11,_fqr43,_fqr44,_fqr15,_fqr16],[4,1332984104,615473540,5653680504,5653628504,147811096,243488600,2583375656,1992289528,909319872,10791040188,5340401096,2625802761,400,543818976]⟩,⟨[_fqr0,_fqr1,_fqr17,_fqr2,_fqr50,_fqr51,_fqr5,_fqr6,_fqr7,_fqr37,_fqr42,_fqr9,_fqr11,_fqr52,_fqr53,_fqr54],[4,1332984104,615473540,10994029600,313279408,313279408,400,147811096,86848896,2740015360,1679010120,909319872,10164481372,668563659,543818976,5653680504]⟩,⟨[_fqr205,_fqr1,_fqr18,_fqr2,_fqr3,_fqr50,_fqr51,_fqr6,_fqr37,_fqr30,_fqr9,_fqr19,_fqr12,_fqr5,_fqr13,_fqr14],[2,35932888,45755175,213180236,153871297,55641253,60979951,31624340,57475226,350,11029728,160705527,(-78040498),10900474,6333476,8810858]⟩,⟨[_fqr205,_fqr1,_fqr18,_fqr2,_fqr3,_fqr50,_fqr51,_fqr37,_fqr30,_fqr9,_fqr19,_fqr12,_fqr5,_fqr13,_fqr206,_fqr16],[2,35932888,45755175,213180236,153871297,55641253,60979951,57475226,350,11029728,160705527,(-78040498),10900474,6333476,31624340,8810858]⟩,⟨[_fqr205,_fqr1,_fqr207,_fqr208,_fqr18,_fqr2,_fqr3,_fqr209,_fqr6,_fqr37,_fqr30,_fqr9,_fqr19,_fqr20,_fqr21,_fqr22],[2,35932888,10900474,6333476,167715077,207841538,92891346,5338698,31624340,57475226,350,11029728,282665429,60979951,(-50000100),8810858]⟩,⟨[_fqr205,_fqr1,_fqr207,_fqr208,_fqr18,_fqr2,_fqr3,_fqr209,_fqr37,_fqr30,_fqr9,_fqr19,_fqr20,_fqr21,_fqr206,_fqr16],[2,35932888,10900474,6333476,167715077,207841538,92891346,5338698,57475226,350,11029728,282665429,60979951,(-50000100),31624340,8810858]⟩,⟨[_fqr205,_fqr1,_fqr207,_fqr208,_fqr18,_fqr2,_fqr3,_fqr209,_fqr6,_fqr37,_fqr30,_fqr9,_fqr19,_fqr20,_fqr39,_fqr40],[2,35932888,10900474,6333476,167715077,207841538,92891346,5338698,31624340,57475226,350,11029728,282665429,60979951,50000100,8810858]⟩,⟨[_fqr205,_fqr1,_fqr207,_fqr41,_fqr2,_fqr50,_fqr51,_fqr6,_fqr37,_fqr42,_fqr9,_fqr210,_fqr43,_fqr44,_fqr17,_fqr45],[6,107798664,32701422,23437202,338635844,327628586,343644680,94873020,172425678,2100,33089184,321413854,622319768,177402507,19000428,26432574]⟩,⟨[_fqr205,_fqr1,_fqr207,_fqr208,_fqr41,_fqr2,_fqr50,_fqr51,_fqr37,_fqr42,_fqr9,_fqr210,_fqr43,_fqr44,_fqr206,_fqr16],[6,107798664,32701422,19000428,23437202,338635844,327628586,343644680,172425678,2100,33089184,321413854,622319768,177402507,94873020,26432574]⟩,⟨[_fqr205,_fqr1,_fqr207,_fqr208,_fqr41,_fqr2,_fqr50,_fqr51,_fqr6,_fqr37,_fqr42,_fqr9,_fqr210,_fqr43,_fqr52,_fqr53],[6,107798664,32701422,19000428,23437202,338635844,327628586,343644680,94873020,172425678,2100,33089184,321413854,622319768,150969933,26432574]⟩]
private theorem _fqk8:FQ.allOk 16 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr42,_fqr27,_fqr58,_fqr15,_fqr59,_fqr60],[1,153868385,1413415126,2847179697,2180656082,746883511,746883511,100,36952774,630421859,76294205,227329968,955181896,227329968,333246026,3066017590,135954744,2081983785]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr58,_fqr15,_fqr62,_fqr59,_fqr63],[30,4616051550,42402453780,39248422494,41474362448,25309197406,46360590792,46360590792,3000,1108583220,21201481920,17897602100,6819899040,9997380780,53475099612,4813178511,4078642320,43206799506]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr27,_fqr58,_fqr15,_fqr64,_fqr65,_fqr60],[3,461605155,4240245378,3765629611,2721240662,3195832429,3195832429,300,110858322,458492733,1661655459,681989904,681989904,999738078,11108416562,169068758,407864232,7201133251]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr58,_fqr15,_fqr64,_fqr65,_fqr63],[30,4616051550,42402453780,39248422494,41474362448,25309197406,46360590792,46360590792,3000,1108583220,21201481920,17897602100,6819899040,9997380780,53475099612,8891820831,4078642320,43206799506]⟩,⟨[_fqr55,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr27,_fqr58,_fqr15,_fqr66,_fqr14,_fqr65,_fqr60],[3,4240245378,3765629611,2721240662,3195832429,3195832429,300,110858322,458492733,1661655459,681989904,681989904,999738078,11108416562,169068758,461605155,407864232,7201133251]⟩,⟨[_fqr55,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr8,_fqr57,_fqr9,_fqr58,_fqr15,_fqr67,_fqr68,_fqr66,_fqr14,_fqr65,_fqr63],[4,7635969360,4556005034,2082630180,400,147811096,2826864256,2915139880,3358060240,909319872,1332984104,2324320560,2473374854,3180285650,372872575,615473540,543818976,3358060240]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr27,_fqr58,_fqr15,_fqr67,_fqr65,_fqr60],[1,153868385,1075277610,1818772397,1357930242,952564971,614427455,100,36952774,152830911,553885153,227329968,227329968,333246026,3477380510,338137516,135954744,2287665245]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr24,_fqr13,_fqr6,_fqr7,_fqr69,_fqr57,_fqr27,_fqr68,_fqr70,_fqr71,_fqr65,_fqr72],[2,666492052,307736770,156629704,20009519298,8120839640,200,73905548,1413432128,2215540612,454659936,454659936,2670200548,6391664858,952564971,271909488,2862392012]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr24,_fqr50,_fqr13,_fqr6,_fqr7,_fqr8,_fqr57,_fqr9,_fqr67,_fqr70,_fqr65,_fqr63,_fqr73,_fqr74],[2,307736770,921700310,5151015065,882855175,1905129942,200,73905548,1413432128,3283475315,2287665245,454659936,1905129942,1058810335,271909488,2287665245,(-2379430530),(-666492052)]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr24,_fqr50,_fqr13,_fqr6,_fqr7,_fqr8,_fqr57,_fqr9,_fqr67,_fqr70,_fqr65,_fqr63,_fqr75,_fqr76],[6,923210310,2765100930,15453045195,2648565525,5715389826,600,221716644,4240296384,9850425945,6862995735,1363979808,5715389826,3176431005,815728464,6862995735,(-6471799538),666492052]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr24,_fqr50,_fqr13,_fqr6,_fqr7,_fqr8,_fqr57,_fqr9,_fqr67,_fqr70,_fqr65,_fqr63,_fqr77,_fqr78],[2,307736770,921700310,5151015065,882855175,1905129942,200,73905548,1413432128,3283475315,2287665245,454659936,1905129942,1058810335,271909488,2287665245,1712938478,666492052]⟩,⟨[_fqr55,_fqr1,_fqr2,_fqr4,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr42,_fqr89,_fqr9,_fqr79,_fqr90,_fqr72,_fqr91,_fqr88],[5,1666230130,6675461370,43412446,4612320683,4612320683,500,184763870,3533580320,1881725420,7067075630,1136649840,1754366860,4264158869,7155980030,769341925,679773720]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr9,_fqr15,_fqr104,_fqr105,_fqr66,_fqr14,_fqr65],[10,3332460260,1051343762,9178379120,28536337762,2370722766,1000,369527740,97548096,6969612544,1319459004,2273299680,14492572944,13082807498,(-14402266502),2963940277,1538683850,1359547440]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr27,_fqr113,_fqr105,_fqr72,_fqr114,_fqr115,_fqr116,_fqr117,_fqr118],[8,2665968208,1230947080,86260298180,25282739652,25282739652,800,295622192,5653728512,1818639744,28293500324,1818639744,15086847536,(-4193939875),1087637952,39600821332,14318081680,52100199268]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr9,_fqr15,_fqr104,_fqr105,_fqr114,_fqr115,_fqr117,_fqr119],[16,5331936416,2461894160,1142799636,8891353756,43053922756,110237996,1600,591244384,11307457024,3637279488,20044548664,21471842380,(-21471842380),5135250449,2175275904,28636163360,7858920116]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr120,_fqr27,_fqr15,_fqr105,_fqr114,_fqr115,_fqr23,_fqr121],[10,3332460260,1538683850,14134151260,13082807498,7858920116,15453530264,15453530264,1000,369527740,17897602100,2273299680,14492572944,(-14402266502),2963940277,1359547440,7067160640,16675566182]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr50,_fqr13,_fqr6,_fqr7,_fqr9,_fqr15,_fqr104,_fqr105,_fqr130,_fqr14,_fqr131,_fqr117,_fqr132,_fqr133],[4,1332984104,258140410,2195278940,10791040188,400,147811096,2826864256,909319872,5066256164,5395520094,(-5395520094),792630105,615473540,543818976,7159040840,1937170530,1992289528]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr9,_fqr72,_fqr130,_fqr14,_fqr131,_fqr117,_fqr132,_fqr134],[3,999738078,4240245378,7590799034,5944339829,5944339829,300,110858322,2120148192,681989904,4293588018,1543322458,461605155,407864232,5369280630,1704118451,8245522200]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr120,_fqr27,_fqr15,_fqr105,_fqr130,_fqr14,_fqr131,_fqr23,_fqr121],[10,3332460260,14134151260,13082807498,7858920116,15453530264,15453530264,1000,369527740,17897602100,2273299680,14492572944,(-14402266502),2963940277,1538683850,1359547440,7067160640,16675566182]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr24,_fqr13,_fqr6,_fqr7,_fqr9,_fqr72,_fqr142,_fqr143,_fqr144,_fqr117,_fqr145,_fqr146],[2,666492052,307736770,2826830252,10791040188,200,73905548,1413432128,454659936,2862392012,(-952564971),271909488,9061865406,3579520420,6391664858,22679719846]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr18,_fqr2,_fqr13,_fqr6,_fqr7,_fqr9,_fqr72,_fqr142,_fqr143,_fqr117,_fqr145,_fqr147,_fqr148],[2,666492052,307736770,6235035154,11888679658,200,73905548,1413432128,454659936,2862392012,(-952564971),271909488,3579520420,6391664858,9061865406,10791040188]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr2,_fqr13,_fqr6,_fqr7,_fqr9,_fqr113,_fqr105,_fqr72,_fqr142,_fqr143,_fqr117,_fqr147,_fqr149,_fqr150],[2,666492052,307736770,24515379670,200,73905548,1413432128,454659936,12626700012,6391664858,15645721728,(-952564971),271909488,3579520420,15453530264,(-1835659824),6391664858]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr29,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr27,_fqr105,_fqr72,_fqr142,_fqr143,_fqr117,_fqr151,_fqr23],[4,1332984104,615473540,5653660504,21256237702,4772216710,9516525342,9516525342,400,147811096,909319872,909319872,7543423768,2853132729,543818976,7159040840,16675566182,2826864256]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr2,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr27,_fqr105,_fqr72,_fqr142,_fqr143,_fqr117,_fqr151,_fqr147],[4,1332984104,615473540,3708274046,5176699984,6689695090,6689695090,400,147811096,2826864256,909319872,909319872,7543423768,1439717603,543818976,7159040840,8195075426,5653660504]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr27,_fqr15,_fqr105,_fqr142,_fqr143,_fqr117,_fqr151,_fqr162],[1,333246026,153868385,6185631836,6507113603,3572185513,3572185513,100,36952774,706716064,227329968,2886360768,(-2158778387),1309810271,135954744,1789760210,2975837368,2386108355]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr29,_fqr50,_fqr51,_fqr13,_fqr6,_fqr120,_fqr27,_fqr15,_fqr105,_fqr142,_fqr143,_fqr23,_fqr121],[10,3332460260,1538683850,14134151260,13082807498,7858920116,15453530264,15453530264,1000,369527740,17897602100,2273299680,14492572944,(-14402266502),2963940277,1359547440,7067160640,16675566182]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr13,_fqr6,_fqr37,_fqr57,_fqr9,_fqr27,_fqr163,_fqr105,_fqr164,_fqr72,_fqr165,_fqr14,_fqr143],[6,1999476156,4706283674,16438301628,600,221716644,4240296384,752656164,664066416,699913392,3774207082,11269878474,7905116100,16030104656,(-2857694913),923210310,815728464]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr18,_fqr2,_fqr13,_fqr57,_fqr9,_fqr163,_fqr105,_fqr164,_fqr72,_fqr166,_fqr65,_fqr148,_fqr23,_fqr167],[6,1999476156,923210310,3993882334,1456164040,600,2840464940,1363979808,11365789870,32365487890,112505324,27854992336,5074861353,815728464,29082634328,249396792,221716644]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr13,_fqr37,_fqr9,_fqr105,_fqr72,_fqr166,_fqr65,_fqr148,_fqr172,_fqr173,_fqr174,_fqr175,_fqr176,_fqr144],[2,666492052,307736770,200,1789760210,454659936,13047692213,28957776438,5786112928,271909488,5622708613,376328082,7509832898,5168331575,36952774,17856080868,14609309541]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr61,_fqr13,_fqr37,_fqr9,_fqr105,_fqr72,_fqr65,_fqr177,_fqr148,_fqr172,_fqr175,_fqr178],[1,333246026,153868385,1413415126,5168331575,482786267,100,894880105,227329968,(-298022397),835151212,135954744,397181221,5395520094,188164041,18476387,4232910306]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr61,_fqr13,_fqr37,_fqr9,_fqr105,_fqr72,_fqr65,_fqr177,_fqr148,_fqr172,_fqr185,_fqr178],[2,666492052,307736770,4304941212,11814774110,596044794,200,1789760210,454659936,(-965572534),931246944,271909488,1071508247,11530095668,376328082,36952774,9574403832]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr18,_fqr13,_fqr37,_fqr27,_fqr113,_fqr163,_fqr105,_fqr72,_fqr166,_fqr65,_fqr148,_fqr172,_fqr186,_fqr187],[6,1999476156,923210310,8554079390,600,5369280630,1363979808,16038230376,15682739942,40999388034,27854992336,5074861353,815728464,16334890188,1128984246,8521394820,221716644]⟩]
private theorem _fqk9:FQ.allOk 17 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr13,_fqr7,_fqr9,_fqr105,_fqr164,_fqr72,_fqr166,_fqr65,_fqr149,_fqr150,_fqr117,_fqr175],[2,666492052,307736770,2826830252,4692782742,200,1413432128,454659936,2225895410,5643880408,7314182832,1322092711,271909488,(-11784481444),1856367670,3579520420,36952774]⟩,⟨[_fqr55,_fqr1,_fqr56,_fqr41,_fqr2,_fqr13,_fqr26,_fqr37,_fqr57,_fqr9,_fqr27,_fqr163,_fqr105,_fqr164,_fqr72,_fqr65,_fqr198],[2,666492052,307736770,1248503850,2449306408,200,73905548,1413432128,250885388,147449924,307210012,1504420854,4643492734,2635038700,6131694064,271909488,1100376067]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr37,_fqr57,_fqr9,_fqr104,_fqr105,_fqr73,_fqr74,_fqr131,_fqr199],[10,1538683850,1051343762,9113347056,65032064,28536337762,2370722766,1000,369527740,7067160640,1254426940,2273299680,13082807498,(-14402266502),(-17825033204),(-3332460260),1359547440,2963940277]⟩,⟨[_fqr55,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr37,_fqr57,_fqr9,_fqr104,_fqr105,_fqr73,_fqr74,_fqr131,_fqr200,_fqr14],[10,1051343762,9113347056,65032064,28536337762,2370722766,1000,369527740,7067160640,1254426940,2273299680,13082807498,(-14402266502),(-17825033204),(-3332460260),1359547440,2963940277,1538683850]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr61,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr163,_fqr105,_fqr73,_fqr74,_fqr131,_fqr148,_fqr201],[6,923210310,753725624,12485743578,425780402,600,221716644,4240296384,3579520420,1363979808,7726765132,19174994574,14030628500,(-1999476156),815728464,28793600144,2857694913]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr9,_fqr105,_fqr164,_fqr73,_fqr74,_fqr131,_fqr149,_fqr150,_fqr117],[3,461605155,4240245378,6295994471,2857694913,2857694913,300,110858322,2120148192,681989904,(-1949527729),2963940277,(-605205518),(-999738078),407864232,(-7099980478),(-1949527729),5369280630]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr37,_fqr57,_fqr9,_fqr104,_fqr105,_fqr75,_fqr76,_fqr131,_fqr202],[30,4616051550,3154031286,27340041168,195096192,85609013286,7112168298,3000,1108583220,21201481920,3763280820,6819899040,39248422494,(-43206799506),(-50142639352),3332460260,4078642320,8891820831]⟩,⟨[_fqr55,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr9,_fqr163,_fqr104,_fqr105,_fqr75,_fqr76,_fqr131,_fqr148,_fqr14],[6,4111498186,11231940305,198839347,600,221716644,890683638,3349612746,1346445256,1363979808,2963940277,5516550479,2028825096,(-543918984),666492052,815728464,8165116004,923210310]⟩,⟨[_fqr55,_fqr56,_fqr2,_fqr61,_fqr13,_fqr6,_fqr26,_fqr37,_fqr57,_fqr9,_fqr163,_fqr105,_fqr75,_fqr76,_fqr131,_fqr148,_fqr203],[78,12001734030,69606414762,40023203682,7800,621139500,2261176872,55123852992,9784530132,17731737504,107985202956,276409051926,215181787144,8664396676,10604470032,411066037200,41672387613]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr9,_fqr105,_fqr75,_fqr76,_fqr131,_fqr149,_fqr150,_fqr117,_fqr202],[30,4616051550,42402453780,39248422494,46360590792,46360590792,3000,1108583220,21201481920,6819899040,(-43206799506),(-50142639352),3332460260,4078642320,(-23576760348),(-43206799506),53692806300,8891820831]⟩,⟨[_fqr55,_fqr41,_fqr2,_fqr13,_fqr6,_fqr7,_fqr9,_fqr105,_fqr164,_fqr75,_fqr76,_fqr131,_fqr149,_fqr150,_fqr117,_fqr204,_fqr14],[6,8480490756,20212508710,600,221716644,4240296384,1363979808,3721464310,15453530264,14697120552,666492052,815728464,(-29441000492),3721464310,10738561260,(-2857694913),923210310]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr13,_fqr7,_fqr26,_fqr9,_fqr105,_fqr164,_fqr75,_fqr76,_fqr131,_fqr149,_fqr150,_fqr117,_fqr203],[6,923210310,8258774112,11861181786,600,4240296384,221716644,1363979808,4903953078,16931641224,17062098088,666492052,815728464,(-35353444332),4682236434,10738561260,3301128201]⟩,⟨[_fqr55,_fqr56,_fqr41,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr37,_fqr57,_fqr9,_fqr58,_fqr163,_fqr104,_fqr105,_fqr164,_fqr78,_fqr131],[3,461605155,797968591,2853717684,5365433130,349956696,300,110858322,2120148192,376328082,681989904,394532560,934538570,2507738217,(-80450589),1094863137,605205518,407864232]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr212,_fqr50,_fqr51,_fqr5,_fqr37,_fqr42,_fqr9,_fqr213,_fqr113,_fqr214,_fqr68,_fqr59],[1,5450237,3166738,62458078,172452626,9220018,51531425,54200774,15812170,28737613,350,5514864,17966444,65862333,39767241,60879381,4405429]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr27,_fqr213,_fqr113,_fqr214,_fqr68,_fqr64,_fqr65],[3,16350711,9500214,141272044,480476056,163814643,171822690,47436510,86212839,350,16544242,350,53899332,160705177,119301723,191858511,10911195,13216287]⟩,⟨[_fqr211,_fqr45,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr27,_fqr213,_fqr113,_fqr214,_fqr68,_fqr66,_fqr13,_fqr65],[3,9500214,141272044,480476056,163814643,171822690,47436510,86212839,350,16544242,350,53899332,160705177,119301723,191858511,10911195,16350711,13216287]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr209,_fqr5,_fqr37,_fqr57,_fqr9,_fqr27,_fqr213,_fqr113,_fqr214,_fqr68,_fqr70,_fqr71,_fqr65],[3,16350711,9500214,1000385494,1675226839,8008047,47436510,86212839,350,16544242,350,53899332,847995937,119301723,20035821,515468070,75000150,13216287]⟩,⟨[_fqr211,_fqr1,_fqr2,_fqr3,_fqr50,_fqr51,_fqr5,_fqr219,_fqr37,_fqr30,_fqr9,_fqr95,_fqr90,_fqr220,_fqr221,_fqr222,_fqr88],[2,35932888,213180236,38921045,94661502,100000200,31624340,114950252,57475226,350,11029728,14548260,53568509,115467370,10900474,6333476,8810858]⟩,⟨[_fqr211,_fqr1,_fqr45,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr206,_fqr104,_fqr226,_fqr66,_fqr13,_fqr65],[15,269496660,47501070,196753197,441115051,268105259,1795607142,504899991,237182550,431064195,1750,82722960,1000956129,665373693,(-933480702),210136092,81753555,66081435]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr29,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr27,_fqr113,_fqr226,_fqr220,_fqr114,_fqr115,_fqr116,_fqr118],[24,431194656,130805688,76001712,9920829684,3276894020,3340958396,379492080,689702712,2800,132356736,3340963596,132353936,1650316312,(-437393143),105730296,4720366620,6031484564]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr41,_fqr2,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr226,_fqr220,_fqr114,_fqr115,_fqr116,_fqr119,_fqr148],[12,215597328,65402844,38000856,100321948,3244859232,32032188,189746040,344851356,1400,66178368,(-1400),692801420,207459773,52865148,589379564,1965777116,3263854996]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr7,_fqr9,_fqr206,_fqr226,_fqr114,_fqr115,_fqr149,_fqr150,_fqr117],[5,89832220,27251185,15833690,287375630,221791231,376744483,390091228,79060850,143688065,27574320,333652043,(-311160234),70045364,22027145,(-147037767),(-311160234),287377880]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr220,_fqr130,_fqr13,_fqr56,_fqr131,_fqr132,_fqr117,_fqr133,_fqr148],[1,17966444,57475126,275743634,2669349,15812170,28737613,5514864,57733685,(-25000050),5450237,3166738,4405429,218268538,57475576,171822690,282665429]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr7,_fqr9,_fqr206,_fqr226,_fqr130,_fqr13,_fqr56,_fqr131,_fqr117,_fqr149,_fqr150],[5,89832220,287375630,221791231,376744483,390091228,79060850,143688065,27574320,333652043,(-311160234),70045364,27251185,15833690,22027145,287377880,(-147037767),(-311160234)]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr29,_fqr50,_fqr51,_fqr5,_fqr7,_fqr9,_fqr220,_fqr130,_fqr13,_fqr56,_fqr131,_fqr132,_fqr117,_fqr134],[6,107798664,344850756,531311290,540809872,556825966,94873020,172425678,33089184,346402110,128412683,32701422,19000428,26432574,195959296,344853456,639541758]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr29,_fqr50,_fqr51,_fqr5,_fqr120,_fqr27,_fqr206,_fqr226,_fqr130,_fqr13,_fqr56,_fqr131,_fqr23,_fqr121],[5,89832220,287375630,221791231,147037767,376744483,390091228,79060850,287377880,27574320,333652043,(-311160234),70045364,27251185,15833690,22027145,143688065,338734554]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr41,_fqr24,_fqr209,_fqr5,_fqr7,_fqr9,_fqr220,_fqr142,_fqr14,_fqr143,_fqr144,_fqr117,_fqr145,_fqr146],[1,17966444,5450237,57475126,282665429,2669349,15812170,28737613,5514864,57733685,(-25000050),3166738,4405429,218268538,57475576,171822690,558409063]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr18,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr220,_fqr142,_fqr14,_fqr143,_fqr117,_fqr145,_fqr147,_fqr148],[1,17966444,5450237,160793412,275743634,2669349,15812170,28737613,5514864,57733685,(-25000050),3166738,4405429,57475576,171822690,218268538,282665429]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr113,_fqr226,_fqr220,_fqr142,_fqr14,_fqr143,_fqr117,_fqr147,_fqr149,_fqr150],[1,17966444,5450237,608359736,2669349,15812170,28737613,5514864,332616102,171822690,401379065,(-25000050),3166738,4405429,57475576,390091228,(-49950673),171822690]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr41,_fqr29,_fqr50,_fqr51,_fqr5,_fqr7,_fqr27,_fqr226,_fqr220,_fqr142,_fqr14,_fqr143,_fqr117,_fqr151,_fqr147],[6,107798664,32701422,115802276,531311290,540809872,556825966,94873020,172425678,33089184,33089184,412580478,128412683,19000428,26432574,344853456,672630942,229048480]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr41,_fqr2,_fqr29,_fqr50,_fqr51,_fqr5,_fqr120,_fqr27,_fqr206,_fqr226,_fqr142,_fqr14,_fqr143,_fqr23,_fqr121],[5,89832220,27251185,287375630,221791231,147037767,376744483,390091228,79060850,287377880,27574320,333652043,(-311160234),70045364,15833690,22027145,143688065,338734554]⟩,⟨[_fqr211,_fqr1,_fqr45,_fqr2,_fqr61,_fqr209,_fqr5,_fqr37,_fqr57,_fqr9,_fqr232,_fqr226,_fqr164,_fqr220,_fqr165,_fqr13,_fqr143,_fqr148],[3,53899332,9500214,264714296,47048186,8008047,47436510,86212839,350,16544592,172425378,470227598,45240472,423954739,(-75000150),16350711,13216287,667034049]⟩]
private theorem _fqk10:FQ.allOk 17 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr211,_fqr1,_fqr45,_fqr41,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr226,_fqr164,_fqr220,_fqr165,_fqr13,_fqr143,_fqr149,_fqr150,_fqr117],[3,53899332,9500214,172425378,437139674,8008047,47436510,86212839,16544592,125376842,390091228,423954739,(-75000150),16350711,13216287,(-712368625),125376842,172426728]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr18,_fqr2,_fqr209,_fqr5,_fqr57,_fqr27,_fqr232,_fqr226,_fqr220,_fqr166,_fqr65,_fqr148,_fqr23,_fqr233],[3,53899332,16350711,9500214,22620236,242094060,8008047,47436510,86213364,16544592,195045614,515468070,423954739,75000150,13216287,761782923,129319521,43106682]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr2,_fqr61,_fqr209,_fqr5,_fqr57,_fqr9,_fqr232,_fqr226,_fqr164,_fqr220,_fqr166,_fqr65,_fqr148,_fqr234],[3,53899332,16350711,9500214,264714296,47048186,8008047,47436510,350,16544592,172425378,470227598,45240472,423954739,75000150,13216287,667034049,86212839]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr209,_fqr5,_fqr37,_fqr9,_fqr226,_fqr220,_fqr166,_fqr65,_fqr148,_fqr172,_fqr174,_fqr235,_fqr176,_fqr144],[1,17966444,5450237,3166738,2669349,15812170,28737788,5514864,137871817,333477319,50980286,4405429,144793612,175,137871817,218268508,103920944,402586173]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr41,_fqr2,_fqr61,_fqr209,_fqr5,_fqr37,_fqr9,_fqr226,_fqr220,_fqr65,_fqr177,_fqr148,_fqr172,_fqr178],[2,35932888,10900474,6333476,114950252,551487268,46445848,5338698,31624340,57475576,11029728,(-46445848),22575674,8810858,47522707,565330858,350,390091228]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr18,_fqr2,_fqr209,_fqr5,_fqr37,_fqr27,_fqr226,_fqr220,_fqr166,_fqr65,_fqr148,_fqr172,_fqr173,_fqr147],[1,17966444,5450237,3166738,450,275743634,2669349,15812170,28737788,5514864,88668777,235071239,25000050,4405429,282665429,175,83153913,140629489]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr18,_fqr2,_fqr209,_fqr5,_fqr37,_fqr27,_fqr232,_fqr226,_fqr220,_fqr166,_fqr65,_fqr148,_fqr172,_fqr250],[3,53899332,16350711,9500214,51358024,155880696,8008047,47436510,86213364,16544592,223783402,687894798,653857043,75000150,13216287,847996287,525,172426728]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr2,_fqr209,_fqr5,_fqr37,_fqr232,_fqr226,_fqr220,_fqr166,_fqr65,_fqr148,_fqr172,_fqr186,_fqr254,_fqr255],[5,89832220,27251185,15833690,518399344,13346745,79060850,143688940,286772942,859716138,861008933,125000250,22027145,1413327145,875,602688,27574320,231626552]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr41,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr226,_fqr164,_fqr220,_fqr166,_fqr65,_fqr149,_fqr150,_fqr117],[3,53899332,16350711,9500214,172425378,437139674,8008047,47436510,86212839,16544592,125376842,390091228,423954739,75000150,13216287,(-712368625),125376842,172426728]⟩,⟨[_fqr211,_fqr1,_fqr17,_fqr45,_fqr41,_fqr2,_fqr209,_fqr5,_fqr37,_fqr69,_fqr27,_fqr232,_fqr226,_fqr164,_fqr256,_fqr220,_fqr65,_fqr198],[12,215597328,65402844,38000856,254372512,1313229696,32032188,189746040,344851356,4200,66178368,118752350,422435418,847995237,158288325,1695818956,52865148,300000600]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr104,_fqr226,_fqr257,_fqr258,_fqr131,_fqr199],[15,81753555,47501070,196753197,441115051,268105259,1795607142,504899991,237182550,431064195,1750,82722960,665373693,(-933480702),(-1270452789),(-269496660),66081435,210136092]⟩,⟨[_fqr211,_fqr45,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr104,_fqr226,_fqr257,_fqr258,_fqr131,_fqr200,_fqr13],[15,47501070,196753197,441115051,268105259,1795607142,504899991,237182550,431064195,1750,82722960,665373693,(-933480702),(-1270452789),(-269496660),66081435,210136092,81753555]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr2,_fqr61,_fqr209,_fqr5,_fqr37,_fqr57,_fqr9,_fqr232,_fqr226,_fqr164,_fqr257,_fqr258,_fqr131,_fqr148,_fqr201],[3,16350711,9500214,264714296,47048186,8008047,47436510,86212839,350,16544592,172425378,470227598,45240472,370055407,(-53899332),13216287,667034049,75000150]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr7,_fqr9,_fqr226,_fqr164,_fqr257,_fqr258,_fqr131,_fqr149,_fqr150,_fqr117],[3,16350711,9500214,172425378,245147321,141992253,150000300,47436510,86212839,16544592,(-74623558),140090728,(-29945393),(-53899332),13216287,(-312367825),(-74623558),172426728]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr104,_fqr226,_fqr259,_fqr260,_fqr131,_fqr202],[15,81753555,47501070,196753197,441115051,268105259,1795607142,504899991,237182550,431064195,1750,82722960,665373693,(-933480702),(-1180620569),89832220,66081435,210136092]⟩,⟨[_fqr211,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr232,_fqr104,_fqr164,_fqr259,_fqr260,_fqr131,_fqr148,_fqr204,_fqr13,_fqr56],[12,244530548,1120012714,117493334,189746040,344851356,1400,66178368,172425728,517275784,157564926,(-140630244),71865776,52865148,222647572,17383959,65402844,38000856]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr2,_fqr61,_fqr209,_fqr5,_fqr37,_fqr57,_fqr9,_fqr232,_fqr226,_fqr164,_fqr259,_fqr260,_fqr131,_fqr148,_fqr203],[3,16350711,9500214,264714296,47048186,8008047,47436510,86212839,350,16544592,172425378,470227598,45240472,388021851,17966444,13216287,667034049,75000150]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr7,_fqr9,_fqr226,_fqr259,_fqr260,_fqr131,_fqr149,_fqr150,_fqr117,_fqr202],[15,81753555,47501070,862126890,665373693,1130233449,1170273684,237182550,431064195,82722960,(-933480702),(-1180620569),89832220,66081435,(-441113301),(-933480702),862133640,210136092]⟩,⟨[_fqr211,_fqr41,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr226,_fqr164,_fqr259,_fqr260,_fqr131,_fqr149,_fqr150,_fqr117,_fqr204,_fqr13,_fqr56],[3,172425378,437139674,8008047,47436510,86212839,16544592,125376842,390091228,388021851,17966444,13216287,(-712368625),125376842,172426728,(-75000150),16350711,9500214]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr209,_fqr5,_fqr7,_fqr9,_fqr226,_fqr164,_fqr259,_fqr260,_fqr131,_fqr149,_fqr150,_fqr117,_fqr203],[3,16350711,9500214,172425378,437139674,8008047,47436510,86212839,16544592,125376842,390091228,388021851,17966444,13216287,(-712368625),125376842,172426728,75000150]⟩,⟨[_fqr211,_fqr17,_fqr45,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr213,_fqr232,_fqr104,_fqr226,_fqr164,_fqr78,_fqr131],[24,130805688,76001712,157681010,739456554,2045291863,290648561,379492080,689702712,2800,132356736,191631512,312368175,909353839,27747886,495989474,239563144,105730296]⟩]
private theorem _fqk11:FQ.allOk 17 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr15,_fqr79,_fqr14,_fqr80,_fqr81,_fqr82],[60,19994761560,84804907560,78496844988,82948724896,50618394812,92721181584,92721181584,6000,2217166440,42402963840,35795204200,13639798080,86955437664,71134566648,9232103100,21603399753,8157284640,21603399753]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr27,_fqr15,_fqr79,_fqr14,_fqr80,_fqr81,_fqr83],[6,1999476156,8480490756,7531259222,5442481324,6391664858,6391664858,600,221716644,916985466,3323310918,1363979808,1363979808,20217356968,1352550064,923210310,7201133251,815728464,7201133251]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr15,_fqr79,_fqr84,_fqr85,_fqr86,_fqr82],[60,19994761560,84804907560,78496844988,82948724896,50618394812,92721181584,92721181584,6000,2217166440,42402963840,35795204200,13639798080,86955437664,71134566648,21603399753,9232103100,8157284640,21603399753]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr27,_fqr15,_fqr79,_fqr84,_fqr85,_fqr86,_fqr83],[6,1999476156,8480490756,7531259222,5442481324,6391664858,6391664858,600,221716644,916985466,3323310918,1363979808,1363979808,20217356968,1352550064,7201133251,923210310,815728464,7201133251]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr15,_fqr79,_fqr87,_fqr85,_fqr88,_fqr82],[60,19994761560,84804907560,78496844988,82948724896,50618394812,92721181584,92721181584,6000,2217166440,42402963840,35795204200,13639798080,86955437664,71134566648,21603399753,9232103100,8157284640,21603399753]⟩,⟨[_fqr55,_fqr1,_fqr41,_fqr2,_fqr24,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr57,_fqr27,_fqr15,_fqr79,_fqr87,_fqr85,_fqr88,_fqr83],[6,1999476156,8480490756,7531259222,5442481324,6391664858,6391664858,600,221716644,916985466,3323310918,1363979808,1363979808,20217356968,1352550064,7201133251,923210310,815728464,7201133251]⟩,⟨[_fqr55,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr57,_fqr9,_fqr58,_fqr79,_fqr14,_fqr92,_fqr93,_fqr94,_fqr82],[60,84804907560,78496844988,82948724896,50618394812,92721181584,92721181584,6000,2217166440,42402963840,35795204200,13639798080,19994761560,71134566648,3943272627,5288830473,106950199224,8157284640,21603399753]⟩,⟨[_fqr55,_fqr41,_fqr2,_fqr50,_fqr51,_fqr13,_fqr6,_fqr7,_fqr37,_fqr89,_fqr9,_fqr58,_fqr95,_fqr90,_fqr92,_fqr93,_fqr94,_fqr83],[3,1295394648,2746004232,2857694913,2857694913,300,110858322,907933242,1212214950,2944850730,681989904,999738078,338137516,1701615283,461605155,1815484536,407864232,1277333619]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr206,_fqr95,_fqr13,_fqr56,_fqr80,_fqr81,_fqr215],[30,538993320,1724253780,1330747386,882230102,1866957904,1419922530,1500003000,474365100,862128390,3500,165445920,2001912258,840544368,163507110,95002140,466740351,132162870,466740351]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr27,_fqr206,_fqr113,_fqr95,_fqr13,_fqr56,_fqr80,_fqr81,_fqr216],[3,53899332,333130555,169315822,141992253,150000300,47436510,86212839,350,16544242,350,449119413,160705177,21822390,16350711,9500214,155580117,13216287,155580117]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr206,_fqr95,_fqr84,_fqr217,_fqr14,_fqr86,_fqr215],[30,538993320,1724253780,1330747386,882230102,1866957904,1419922530,1500003000,474365100,862128390,3500,165445920,2001912258,840544368,466740351,163507110,95002140,132162870,466740351]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr27,_fqr206,_fqr113,_fqr95,_fqr84,_fqr217,_fqr14,_fqr86,_fqr216],[3,53899332,333130555,169315822,141992253,150000300,47436510,86212839,350,16544242,350,449119413,160705177,21822390,155580117,16350711,9500214,13216287,155580117]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr206,_fqr95,_fqr87,_fqr217,_fqr218,_fqr88,_fqr215],[30,538993320,1724253780,1330747386,882230102,1866957904,1419922530,1500003000,474365100,862128390,3500,165445920,2001912258,840544368,466740351,163507110,95002140,132162870,466740351]⟩,⟨[_fqr211,_fqr1,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr27,_fqr206,_fqr113,_fqr95,_fqr87,_fqr217,_fqr218,_fqr88,_fqr216],[3,53899332,333130555,169315822,141992253,150000300,47436510,86212839,350,16544242,350,449119413,160705177,21822390,155580117,16350711,9500214,13216287,155580117]⟩,⟨[_fqr211,_fqr41,_fqr2,_fqr29,_fqr61,_fqr50,_fqr51,_fqr5,_fqr37,_fqr57,_fqr9,_fqr213,_fqr95,_fqr56,_fqr223,_fqr224,_fqr225,_fqr94,_fqr215],[30,1724253780,1330747386,882230102,1866957904,1419922530,1500003000,474365100,862128390,3500,165445920,538993320,840544368,56094639,163507110,38907501,2540905578,132162870,466740351]⟩,⟨[_fqr211,_fqr41,_fqr2,_fqr50,_fqr51,_fqr5,_fqr219,_fqr37,_fqr89,_fqr9,_fqr213,_fqr95,_fqr90,_fqr223,_fqr224,_fqr225,_fqr94,_fqr216],[2,30789937,143468554,94661502,100000200,31624340,84159615,57475226,700,11029728,35932888,14548260,53568509,10900474,6333476,59888182,8810858,34855666]⟩]
private theorem _fqk12:FQ.allOk 18 _fqc12=true:=by decide +kernel
end _FQCerts

set_option linter.all false
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71H16PassP367x217q0:Rules53 .p 16 ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 0 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.cz h.pay.pos h.pay.pole.1 un yn ezr kz z0x0 z0x1 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 1 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.pay.pos h.pay.pole.1 un yn ezr kz z0x0 z0x1 z0x3 z0x4)
  ·rcases h.zero67 with d0x0|d0x0|d0x0|⟨d0x0,d0x1⟩|d0x0|d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos un yn ezr erz hz.hw z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.2 h.cz h.limit h.pay.pole.1 h.pay.floor un ay ezr z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz h.limit h.pay.pole.1 ur yn ay erz z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.limit h.pay.pole.1 un yn ezr erz hz.hw z0x0 z0x1 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 un yn ezr erz az hz.hw z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 un yn ay ezr erz hz.hw z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 un yn ay ezr erz hz.hw z0x0 z0x1 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.pay.pos h.pay.pole.1 un yn ezr erz hz.hw z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pole.1 ut yn rb ezr erz hz.hw z0x0 z0x1)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk yn kz kwz z0x0 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.pay.pos h.pay.pole.1 ut uk yn kz kwz z0x0 z0x1 z0x2)
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 0 h.q.hv.1 ez kwz z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk yn kz z0x0 z0x1 d0x0)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av uk ay cm hg z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn cm hg z0x0 z0x1 d0x0)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ay cm hg z0x1 z0x2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn cm hg z0x1 z0x2 d0x0)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 4 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ay cm hg z0x0 z0x1 z0x2 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 5 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av yn cm hg ef her z0x0 z0x1 z0x2 d0x0)
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ay cm hg ef z0x1 d0x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 uv av ay her hw z0x0 z0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av yn ef hw z0x1 d0x0 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av yn ef hw z0x1 d0x0 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 10 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av yn ef hw z0x1 d0x0 d1x0 d1x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hg hk hL wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ay hg hk hL wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hg hk wax0 wax1 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ay hg hk wax0 wax1 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn hg hk wax0 wax1 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ay hg hk wax0 wax1 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 11 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uk ue yn hk rv g0x0 wax0 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av yn cm hk hL lmu g0x0 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue yn cm hs rv lmu g0x0 y d0x0)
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av yn hg la high.eq wax0 wax1 wax2)
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (8) with d2x0|d2x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay ie high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 d1x1 d1x2)
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 r (12) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d2x0)
      ·rcases step53 w (19) with d3x0|d3x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 yn hg la high.eq wax0 wax1 wax3 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax1 wax3 d1x0 d2x0 d3x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 wax3 d1x1 d1x2)
   ·rcases step53 r (10) with d0x0|d0x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (21) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax2 d0x0 d1x0 d2x0 d4x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax2 d1x0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 21 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 yn ie high.eq g0x0 wax0 wax2 d1x0 d3x0 d4x0 d4x1)
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ay high.eq g0x0 wax0 wax2 d1x0 d2x0 d3x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 3 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq g0x0 wax0 d2x0 d3x0)
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 hg high.eq d3x1 d3x2 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay high.eq g0x0 wax0 wax2 d1x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay hg high.eq wax0 wax2 d1x0 d2x0 d3x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax2 d1x1 d1x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 26 ζ h.q.hc h.q.he.2 h.q.hi h.cz h.pay.pos ut av yn ay lm high.eq high.w2 g0x0 wax0 wax1 wax2)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz av yn lm high.eq high.w2 g0x0 wax0 wax1 d0x0 d1x0 d1x1)
      ·rcases step53 k (17) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 28 ζ h.q.hc h.q.hL h.cz ut yn high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d1x2 d1x3 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut yn high.eq g0x0 wax1 eq7 d0x0 d1x0 d1x3 d2x0)
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz ut yn high.eq g0x0 wax1 eq7 d0x0 d1x0 d1x3 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 31 ζ h.q.hc h.q.hL h.q.he.1 h.cz ut ay ie lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d1x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk9 31 ζ h.q.hc h.q.hL h.q.he.1 h.cz ut ay ie lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d1x3)
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x4 d1x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x1 d0x5 d1x3)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 1 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d1x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 2 ie high.w2 d0x0 d0x1 d1x1)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk3 2 ie high.w2 d0x0 d0x1 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.floor ut av yn ay lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 2 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av yn la high.eq g0x0 g0x1 y d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 3 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av yn la high.eq g0x0 g0x1 y d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.cz h.pay.pos h.pay.pole.1 av yn lm high.eq g0x0 g0x1 y d0x0 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 6 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av yn la high.eq g0x0 g0x1 y d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 7 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av yn lm la high.eq g0x0 g0x1 y d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 8 ζ h.q.hL h.q.hi h.q.ha h.cz h.pay.pos h.pay.floor ut av yn lm high.eq g0x0 g0x1 y d0x0 d1x0)
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 10 ζ h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 11 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 12 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av yn cm lm la high.eq high.w2 g0x1 y)
theorem payP367:Rules53 .p 16 ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz ut ur yn erz z0x0 z0x1 z0x2 z0x3)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so ut ur yn erz z0x0 z0x1 z0x2 z0x3 z0x4)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut ur yn erz hz.hw z0x0 z0x1)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi ut ur yn erz hz.hw z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut ur yn erz hz.hw z0x0 z0x1)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut uk yn ez kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so ut uk yn ez kwz z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut uk yn ez kwz z0x0 z0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.cz ut uk yn cm ie gr her z0x1)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn ay cm ie gr her z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 15 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn ay cm ie gr her z0x0 z0x1 z0x2)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut av yn ay cm ie gr her hw z0x0 z0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hs hL hX wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn ay hg ie hs hL hX wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn ay hg ie hs wax0 wax1 wax2 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hs wax0 wax1 wax2 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn ay hg ie hs wax0 wax1 wax2 wax3 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 17 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz re ut ur yn hs rv g0x0 wax0 wax1 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 14 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hs hX lmu xmu g0x0 y d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk12 15 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re ut ue yn cm hs rv lmu xmu g0x0 y d0x0)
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg la high.eq wax0 wax1 wax2)
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases step53 k (8) with d1x0|d1x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz ut av ay ie high.eq g0x0 wax0 wax1 d0x0 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.so h.cz ut av yn high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hg high.eq wax0 wax1 d2x0 d2x1 d2x5)
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases step53 r (12) with d1x0|d1x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 w (19) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hg high.eq wax0 wax1 wax2 wax3 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 yn g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 25 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um ay hg high.eq wax0 wax1 wax2 wax3 d2x1 d2x2)
   ·rcases step53 r (10) with d0x0|d0x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (21) with d2x0|d2x0
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk6 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 yn g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 yn g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 28 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn ie high.eq g0x0 wax0 wax1 wax2 d1x0 d3x0 d4x0 d4x1)
      ·rcases step53 k (9) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk2 0 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0)
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk1 0 h.q.he.2 wax0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ay high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um ay hg high.eq wax0 wax1 wax2 d1x1 d1x2)
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk10 31 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut av yn lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz av ay lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz av yn lm high.eq high.w2 g0x0 wax0 wax1 d0x0 d2x0)
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 k (17) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d4x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 3 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut yn high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x2 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut yn high.eq g0x0 wax1 eq7 d0x0 d1x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d2x0)
      ·rcases step53 k (17) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut yn high.eq g0x0 wax1 eq7 d0x0 d1x0 d2x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 5 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d1x3 d2x0 d3x0 d4x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d4x0)
        ·rcases step53 r (11) with d4x0|d4x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk4 2 h.q.hv.1 h.q.hv.2 ya hg ie lm d2x0 d4x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d2x0 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk5 5 h.q.hv.1 ay ie lm high.eq d1x1 d2x0)
       ·rcases step53 p (231) with d3x0|d3x0
        ·rcases step53 w (22) with d4x0|d4x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f10 _fqk7 0 h.q.he.1 h.q.hv.1 ya hg ie high.eq wax0 d1x3 d2x0 d3x0 d4x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d4x0)
        ·rcases step53 r (11) with d4x0|d4x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk4 2 h.q.hv.1 h.q.hv.2 ya hg ie lm d2x0 d4x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d1x0 d1x1 d2x0 d4x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 d0x0 d0x1 d0x5)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut uv ay lm high.eq high.w2 high.w5 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn la high.eq g0x0 g0x1 y d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 11 ζ h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn la high.eq g0x0 g0x1 y d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 12 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut av yn lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn la high.eq g0x0 g0x1 y d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 15 ζ h.q.hi h.b0 h.so h.cz ut av yn lm la high.w2 g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 16 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut av yn lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x0)
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn high.eq g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 18 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0 d1x1 d1x2)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x5 d1x0)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk11 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn cm lm la high.eq high.w2 g0x1 y)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
theorem passP367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .p ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .p 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have row:=prices ⟨278412983,275743634,-282665429,100000200,118268338,-57475176,-71822490,5514864,17966444,50,0,17707885,-57733685,15812170,5450237,3166738,4405429⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payP367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.dn,b.un,b.ht,b.r0,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p10,b.cor,b.dn,b.tn,b.un,b.ixn,b.r6,gate.short41b,gate.cross13,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p10,b.bn,b.dn,b.tn,b.un,b.ixn,b.r6,gate.cross3,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have pp:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
    norm_num[Line53.total,Line53.offset] at pp
    right;right;left;linarith only[b.n3,b.p8,b.p14,b.p15,b.p16,b.dn,b.tn,b.un,b.sn,b.ha,b.hb,b.ixn,b.r0,b.r6,fit.range,fit.volume,gate.short41b,gate.cross15,band.cap,band.cc,fee,h1,h4,h5,h7,pp]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n1,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,gate.cross13,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n1,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.cross3,mn,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·have pp:=prices ⟨5944339829,5944339829,-5395520094,1905129942,2625802761,-1413420126,-1290702487,227329968,333246026,5000,36952774,252056128,-1431196006,100,153868385,0,135954744⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact pay71H16PassP367x217q0⟩
    norm_num[Line53.total,Line53.offset] at pp
    right;right;left;linarith only[b.n3,b.p14,b.p15,b.tn,b.un,b.sn,b.ha,b.hb,b.hm,b.ixn,fit.range,gate.short41b,gate.cross15,band.cap,band.cc,fee,mn,sig,h1,h4,h5,h6,h7,pp]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,gate.cross3,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
