import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 649183233 (.sub (.v 0) (.v 1))) (.mul 649183153 (.v 1))) (.mul (-370624376) (.v 2))) (.mul 100000200 (.v 3))) (.mul 340266722 (.sub (.v 4) (.v 5)))) (.mul (-208280097) (.v 6))) (.mul (-38638251) (.sub (.v 7) (.v 5)))) (.mul 69319125 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 81948844 (.v 11))) (.mul 38187220 (.v 12))) (.mul (-34498177) (.v 10))) (.mul 20 (.v 13))) (.mul 24599524 (.v 14))) (.mul 4552711 (.v 15))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr9:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr10:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def _fqr11:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def _fqr12:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr13:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def _fqr16:FQ.R:=.le (.neg (.k 16)) (.v 14)
private noncomputable def _fqr17:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr19:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr20:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def _fqr21:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr22:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr23:FQ.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr24:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def _fqr25:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def _fqr26:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def _fqr27:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def _fqr28:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def _fqr29:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def _fqr30:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def _fqr31:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def _fqr32:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def _fqr33:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def _fqr34:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr35:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def _fqr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 12))
private noncomputable def _fqr37:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr38:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr39:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr40:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def _fqr41:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def _fqr42:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def _fqr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def _fqr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def _fqr45:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr46:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr47:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def _fqr48:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr49:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def _fqr50:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def _fqr51:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def _fqr52:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def _fqr53:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 1)
private noncomputable def _fqr54:FQ.R:=.le (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 0))) (.mul 16 (.k 1))
private noncomputable def _fqr55:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr56:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr57:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr58:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def _fqr59:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 6)) (.mul 4 (.v 7))) (.v 4)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 2))) (.k 1))
private noncomputable def _fqr60:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def _fqr61:FQ.R:=.le (.mul 16 (.add (.k 1) (.k 1))) (.mul 4 (.add (.sub (.v 6) (.v 3)) (.v 7)))
private noncomputable def _fqr62:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def _fqr63:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def _fqr64:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def _fqr65:FQ.R:=.le (.add (.add (.v 3) (.v 4)) (.v 0)) (.k 1)
private noncomputable def _fqr66:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 5)) (.mul 4 (.v 6))) (.v 1)) (.v 3)) (.sub (.add (.k 34) (.mul 31 (.v 4))) (.k 1))
private noncomputable def _fqr67:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def _fqr68:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 5)
private noncomputable def _fqr69:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def _fqr70:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def _fqr71:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def _fqr72:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr73:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def _fqr74:FQ.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5)))
private noncomputable def _fqr75:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 1))) (.k 1))
private noncomputable def _fqr76:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 5))) (.mul 2 (.v 6))
private noncomputable def _fqr77:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr78:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr79:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr80:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def _fqr81:FQ.R:=.le (.v 3) (.k 5)
private noncomputable def _fqr82:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr83:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 3)
private noncomputable def _fqr84:FQ.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 2) (.v 1)) (.v 3)))
private noncomputable def _fqr85:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 3))) (.v 4)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 5))) (.k 1))
private noncomputable def _fqr86:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def _fqr87:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def _fqr88:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def _fqr89:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def _fqr90:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def _fqr91:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def _fqr92:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def _fqr93:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def _fqr94:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def _fqr95:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr96:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 0))) (.add (.sub (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr97:FQ.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 5) (.v 3)) (.v 4)))
private noncomputable def _fqr98:FQ.R:=.le (.v 5) (.k 4)
private noncomputable def _fqr99:FQ.R:=.le (.sub (.v 3) (.v 1)) (.mul 2 (.k 0))
private noncomputable def _fqr100:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def _fqr101:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def _fqr102:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def _fqr103:FQ.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 3) (.v 1)) (.v 4)))
private noncomputable def _fqr104:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 4))) (.v 2)) (.v 0)) (.sub (.add (.k 34) (.mul 31 (.v 5))) (.k 1))
private noncomputable def _fqr105:FQ.R:=.le (.v 4) (.neg (.k 1))
private noncomputable def _fqr106:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def _fqr107:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 8))) (.k 2)) (.mul 3 (.add (.add (.v 12) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def _fqr108:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def _fqr109:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def _fqr110:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def _fqr111:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 16))
private noncomputable def _fqr113:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 1))
private noncomputable def _fqr114:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr115:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr116:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr117:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def _fqr118:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr119:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr120:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr121:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def _fqr122:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def _fqr123:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def _fqr124:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr125:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr126:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 649183233 (.sub (.v 0) (.v 1))) (.mul 649183153 (.v 1))) (.mul (-370624376) (.v 2))) (.mul 100000200 (.v 3))) (.mul 340266722 (.sub (.v 4) (.v 5)))) (.mul (-208280097) (.v 6))) (.mul (-38638251) (.sub (.v 7) (.v 5)))) (.mul 69319125 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 81948844 (.v 11))) (.mul 50 (.v 6))) (.mul 38187220 (.v 12))) (.mul (-34498177) (.v 10))) (.mul (-234979369) (.v 13))) (.mul 20 (.v 14))) (.mul 24599524 (.v 15))) (.mul 4552711 (.v 16))) (.k 0)
private noncomputable def _fqr127:FQ.R:=.le (.neg (.k 16)) (.v 15)
private noncomputable def _fqr128:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr129:FQ.R:=.le (.sub (.v 13) (.k 16)) (.v 11)
private noncomputable def _fqr130:FQ.R:=.le (.k 16) (.v 13)
private noncomputable def _fqr131:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 16)
private noncomputable def _fqr132:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def _fqr133:FQ.R:=.le (.add (.v 8) (.mul 2 (.v 13))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def _fqr134:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr135:FQ.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def _fqr136:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def _fqr137:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def _fqr138:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr139:FQ.R:=.le (.mul (-15) (.k 16)) (.v 16)
private noncomputable def _fqr140:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr141:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr142:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def _fqr143:FQ.R:=.le (.mul (-10) (.k 16)) (.v 16)
private noncomputable def _fqr144:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 13))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr145:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr146:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def _fqr147:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def _fqr148:FQ.R:=.le (.mul (-2) (.k 16)) (.v 16)
private noncomputable def _fqr149:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def _fqr150:FQ.R:=.le (.mul 6 (.k 16)) (.v 16)
private noncomputable def _fqr151:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr152:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def _fqr153:FQ.R:=.eq (.v 13) (.k 16)
private noncomputable def _fqr154:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr155:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr156:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr157:FQ.R:=.le (.mul 4 (.k 16)) (.v 15)
private noncomputable def _fqr158:FQ.R:=.le (.mul 30 (.k 16)) (.v 16)
private noncomputable def _fqr159:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 15)
private noncomputable def _fqr160:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def _fqr161:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 17))) (.v 16)
private noncomputable def _fqr162:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def _fqr163:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def _fqr164:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def _fqr165:FQ.R:=.eq (.v 13) (.mul 3 (.k 16))
private noncomputable def _fqr166:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def _fqr167:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 13)) (.k 16))
private noncomputable def _fqr168:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
private noncomputable def _fqr169:FQ.R:=.le (.mul 4 (.v 13)) (.v 17)
private noncomputable def _fqr170:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def _fqr171:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr172:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr173:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def _fqr174:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr175:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 16))
private noncomputable def _fqr178:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def _fqr179:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr180:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def _fqr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def _fqr182:FQ.R:=.le (.mul 0 (.k 16)) (.v 16)
private noncomputable def _fqr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def _fqr184:FQ.R:=.le (.mul (-13) (.k 16)) (.v 16)
private noncomputable def _fqr185:FQ.R:=.le (.v 4) (.k 14)
private noncomputable def _fqr186:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def _fqr187:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def _fqr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def _fqr189:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 3))) (.v 2)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr190:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 7))
private noncomputable def _fqr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def _fqr192:FQ.R:=.le (.v 7) (.k 11)
private noncomputable def _fqr193:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def _fqr194:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def _fqr195:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def _fqr196:FQ.R:=.le (.mul (-3) (.k 16)) (.v 16)
private noncomputable def _fqr197:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def _fqr198:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def _fqr199:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul 5 (.k 16))
private noncomputable def _fqr201:FQ.R:=.le (.v 5) (.k 11)
private noncomputable def _fqr202:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def _fqr203:FQ.R:=.le (.k 16) (.v 2)
private noncomputable def _fqr204:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def _fqr205:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def _fqr206:FQ.R:=.le (.v 4) (.k 11)
private noncomputable def _fqr207:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def _fqr208:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr209:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 1)
private noncomputable def _fqr210:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul 2 (.k 5))
private noncomputable def _fqr211:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 4)
private noncomputable def _fqr212:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr213:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def _fqr214:FQ.R:=.le (.k 16) (.v 0)
private noncomputable def _fqr215:FQ.R:=.eq (.v 1) (.sub (.add (.mul 2 (.v 0)) (.v 2)) (.v 3))
private noncomputable def _fqr216:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul 5 (.k 16))
private noncomputable def _fqr217:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 4)) (.v 1))
private noncomputable def _fqr218:FQ.R:=.le (.v 3) (.k 12)
private noncomputable def _fqr219:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def _fqr220:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def _fqr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def _fqr222:FQ.R:=.le (.mul (-12) (.k 16)) (.v 16)
private noncomputable def _fqr223:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def _fqr224:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def _fqr225:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul 2 (.k 4))
private noncomputable def _fqr226:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr227:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def _fqr228:FQ.R:=.le (.mul 2 (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr229:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def _fqr230:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def _fqr231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def _fqr232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def _fqr233:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def _fqr234:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr235:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 1)) (.mul 2 (.v 2)))
private noncomputable def _fqr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def _fqr237:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def _fqr238:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 3)) (.mul 2 (.v 2)))
private noncomputable def _fqr239:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def _fqr240:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def _fqr241:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def _fqr242:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr243:FQ.R:=.le (.mul (-9) (.k 16)) (.v 16)
private noncomputable def _fqr244:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr245:FQ.R:=.eq (.v 13) (.mul 2 (.k 16))
private noncomputable def _fqr246:FQ.R:=.le (.mul (-6) (.k 16)) (.v 16)
private noncomputable def _fqr247:FQ.R:=.le (.mul 4 (.k 16)) (.v 13)
private noncomputable def _fqr248:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.sub (.v 0) (.v 1))) (.mul 305746660 (.v 1))) (.mul (-288208737) (.v 2))) (.mul 100000200 (.v 3))) (.mul 133320828 (.sub (.v 4) (.v 5)))) (.mul (-72425712) (.v 6))) (.mul (-49016583) (.sub (.v 7) (.v 5)))) (.mul 30890910 (.v 8))) (.mul 36212881 (.v 9))) (.mul 17624393 (.v 10))) (.mul 9554570 (.v 11))) (.mul 1716159 (.v 12))) (.k 0)
private noncomputable def _fqr249:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def _fqr250:FQ.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def _fqr251:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def _fqr252:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def _fqr253:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.sub (.v 0) (.v 1))) (.mul 305746660 (.v 1))) (.mul (-288208737) (.v 2))) (.mul 100000200 (.v 3))) (.mul 133320828 (.sub (.v 4) (.v 5)))) (.mul (-72425712) (.v 6))) (.mul (-49016583) (.sub (.v 7) (.v 5)))) (.mul 30890910 (.v 8))) (.mul 50 (.v 6))) (.mul 36212881 (.v 9))) (.mul (-89702997) (.v 10))) (.mul 17624393 (.v 11))) (.mul 9554570 (.v 12))) (.mul 1716159 (.v 13))) (.k 0)
private noncomputable def _fqr254:FQ.R:=.le (.neg (.k 16)) (.v 12)
private noncomputable def _fqr255:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def _fqr256:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def _fqr257:FQ.R:=.le (.sub (.v 14) (.v 15)) (.v 14)
private noncomputable def _fqr258:FQ.R:=.le (.sub (.v 10) (.k 16)) (.v 8)
private noncomputable def _fqr259:FQ.R:=.le (.k 16) (.v 10)
private noncomputable def _fqr260:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 13)
private noncomputable def _fqr261:FQ.R:=.le (.add (.v 14) (.mul 2 (.v 10))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def _fqr262:FQ.R:=.le (.sub (.add (.mul 2 (.v 10)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def _fqr263:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def _fqr264:FQ.R:=.le (.mul (-15) (.k 16)) (.v 13)
private noncomputable def _fqr265:FQ.R:=.le (.v 15) (.k 16)
private noncomputable def _fqr266:FQ.R:=.le (.mul (-10) (.k 16)) (.v 13)
private noncomputable def _fqr267:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def _fqr268:FQ.R:=.le (.v 14) (.k 16)
private noncomputable def _fqr269:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def _fqr270:FQ.R:=.le (.v 15) (.mul 2 (.k 16))
private noncomputable def _fqr271:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def _fqr272:FQ.R:=.le (.mul (-2) (.k 16)) (.v 13)
private noncomputable def _fqr273:FQ.R:=.le (.v 14) (.mul 2 (.k 16))
private noncomputable def _fqr274:FQ.R:=.le (.v 15) (.mul 3 (.k 16))
private noncomputable def _fqr275:FQ.R:=.le (.mul 6 (.k 16)) (.v 13)
private noncomputable def _fqr276:FQ.R:=.le (.v 14) (.mul 3 (.k 16))
private noncomputable def _fqr277:FQ.R:=.eq (.v 10) (.k 16)
private noncomputable def _fqr278:FQ.R:=.le (.mul 4 (.k 16)) (.v 12)
private noncomputable def _fqr279:FQ.R:=.le (.mul 30 (.k 16)) (.v 13)
private noncomputable def _fqr280:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 12)
private noncomputable def _fqr281:FQ.R:=.le (.mul 2 (.k 16)) (.v 10)
private noncomputable def _fqr282:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def _fqr283:FQ.R:=.le (.sub (.v 14) (.k 16)) (.v 12)
private noncomputable def _fqr284:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 14))) (.v 13)
private noncomputable def _fqr285:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def _fqr286:FQ.R:=.eq (.v 10) (.mul 3 (.k 16))
private noncomputable def _fqr287:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 8))
private noncomputable def _fqr288:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 10)) (.k 16))
private noncomputable def _fqr289:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def _fqr290:FQ.R:=.le (.mul 4 (.v 10)) (.v 14)
private noncomputable def _fqr291:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr292:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)
private noncomputable def _fqr293:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def _fqr294:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 10)) (.v 14)) (.v 4))
private noncomputable def _fqr295:FQ.R:=.le (.mul 0 (.k 16)) (.v 13)
private noncomputable def _fqr296:FQ.R:=.le (.mul (-13) (.k 16)) (.v 13)
private noncomputable def _fqr297:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr298:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def _fqr299:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 3 (.v 7))) (.mul 4 (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def _fqr300:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 2)) (.v 8))
private noncomputable def _fqr301:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def _fqr302:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 5))
private noncomputable def _fqr303:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 5)
private noncomputable def _fqr304:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def _fqr305:FQ.R:=.le (.mul (-3) (.k 16)) (.v 13)
private noncomputable def _fqr306:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def _fqr307:FQ.R:=.le (.add (.sub (.mul 4 (.v 1)) (.mul 3 (.v 2))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr308:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 8))
private noncomputable def _fqr309:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def _fqr310:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def _fqr311:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def _fqr312:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def _fqr313:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def _fqr314:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def _fqr315:FQ.R:=.le (.mul (-12) (.k 16)) (.v 13)
private noncomputable def _fqr316:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def _fqr317:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr318:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr319:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr320:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def _fqr321:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def _fqr322:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def _fqr323:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def _fqr324:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def _fqr325:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def _fqr326:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr327:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr328:FQ.R:=.eq (.v 2) (.k 16)
private noncomputable def _fqr329:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def _fqr330:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr331:FQ.R:=.le (.v 6) (.k 13)
private noncomputable def _fqr332:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def _fqr333:FQ.R:=.le (.mul (-9) (.k 16)) (.v 13)
private noncomputable def _fqr334:FQ.R:=.eq (.v 10) (.mul 2 (.k 16))
private noncomputable def _fqr335:FQ.R:=.le (.mul (-6) (.k 16)) (.v 13)
private noncomputable def _fqr336:FQ.R:=.le (.mul 4 (.k 16)) (.v 10)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr91,_fqr102],[1,1]⟩,⟨[_fqr162,_fqr163],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr90,_fqr91,_fqr92],[1,1,1]⟩,⟨[_fqr109,_fqr110,_fqr102],[1,1,1]⟩,⟨[_fqr208,_fqr209,_fqr210],[1,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr2,_fqr53,_fqr46,_fqr54],[4,4,4,1]⟩,⟨[_fqr208,_fqr37,_fqr235,_fqr236],[3,1,1,2]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr208,_fqr237,_fqr193,_fqr238,_fqr41],[3,2,1,1,2]⟩]
private theorem _fqk3:FQ.allOk 4 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr214,_fqr215,_fqr216,_fqr77,_fqr217,_fqr218],[12,(-6),1,(-6),2,10]⟩]
private theorem _fqk4:FQ.allOk 5 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr2,_fqr55,_fqr84,_fqr85,_fqr86,_fqr62,_fqr79],[1,8,2,1,12,1,31]⟩,⟨[_fqr2,_fqr95,_fqr96,_fqr97,_fqr98,_fqr69,_fqr99],[12,4,4,1,4,8,8]⟩,⟨[_fqr2,_fqr55,_fqr18,_fqr103,_fqr104,_fqr105,_fqr79],[1,8,1,2,1,12,31]⟩,⟨[_fqr2,_fqr95,_fqr111,_fqr112,_fqr113],[4,4,4,1,4]⟩,⟨[_fqr2,_fqr171,_fqr18,_fqr199,_fqr200,_fqr201,_fqr202],[14,6,2,2,1,4,6]⟩,⟨[_fqr2,_fqr171,_fqr203,_fqr204,_fqr205,_fqr206,_fqr207],[3,2,4,1,1,6,3]⟩,⟨[_fqr208,_fqr55,_fqr56,_fqr57,_fqr223,_fqr224,_fqr225],[5,3,3,3,4,1,6]⟩,⟨[_fqr2,_fqr171,_fqr18,_fqr199,_fqr200,_fqr303,_fqr304],[28,12,4,4,(-1),4,12]⟩]
private theorem _fqk5:FQ.allOk 6 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr64,_fqr65,_fqr66,_fqr67,_fqr63,_fqr68,_fqr69],[31,1,31,1,1,4,8,32]⟩,⟨[_fqr2,_fqr73,_fqr74,_fqr75,_fqr76,_fqr77,_fqr78,_fqr79],[2,62,4,2,1,(-62),17,22]⟩,⟨[_fqr2,_fqr171,_fqr18,_fqr316,_fqr317,_fqr318,_fqr319,_fqr320],[3,3,5,6,1,(-1),1,9]⟩]
private theorem _fqk6:FQ.allOk 7 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr55,_fqr56,_fqr57,_fqr58,_fqr59,_fqr60,_fqr48,_fqr61],[1,31,31,8,1,1,1,12,2]⟩,⟨[_fqr2,_fqr171,_fqr18,_fqr57,_fqr172,_fqr173,_fqr174,_fqr175,_fqr176],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr171,_fqr18,_fqr57,_fqr172,_fqr173,_fqr174,_fqr175,_fqr177],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr55,_fqr18,_fqr189,_fqr173,_fqr190,_fqr191,_fqr192,_fqr193],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[_fqr2,_fqr171,_fqr18,_fqr57,_fqr172,_fqr173,_fqr175,_fqr191,_fqr194],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr208,_fqr326,_fqr327,_fqr328,_fqr329,_fqr48,_fqr330,_fqr331],[14,4,12,8,(-3),6,6,12]⟩]
private theorem _fqk7:FQ.allOk 8 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr208,_fqr55,_fqr18,_fqr57,_fqr223,_fqr299,_fqr300,_fqr301,_fqr302,_fqr48],[8,8,4,4,12,2,(-6),1,10,8]⟩,⟨[_fqr208,_fqr55,_fqr56,_fqr57,_fqr307,_fqr173,_fqr308,_fqr309,_fqr302,_fqr310],[10,14,6,2,2,12,(-6),1,10,6]⟩]
private theorem _fqk8:FQ.allOk 9 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr248,_fqr19,_fqr2,_fqr3,_fqr55,_fqr128,_fqr8,_fqr82,_fqr249,_fqr155,_fqr12,_fqr116,_fqr1,_fqr7],[2,61781820,320770871,121790232,35390318,99344522,35248786,210614151,72425762,55331731,89519693,1311356,19109140,3432318]⟩,⟨[_fqr248,_fqr19,_fqr250,_fqr17,_fqr2,_fqr3,_fqr5,_fqr8,_fqr249,_fqr21,_fqr22,_fqr71,_fqr23,_fqr251],[2,61781820,19109140,143357313,301581271,156730007,63954204,35248786,72425762,11878483,288208737,9824829,19109238,3432318]⟩,⟨[_fqr248,_fqr19,_fqr250,_fqr2,_fqr5,_fqr128,_fqr8,_fqr249,_fqr120,_fqr39,_fqr124,_fqr116,_fqr121,_fqr252],[2,61781820,19109140,289702688,5460629,58493575,35248786,72425762,23756966,144851424,98795875,227102065,28904916,3432318]⟩]
private theorem _fqk9:FQ.allOk 13 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr253,_fqr254,_fqr114,_fqr2,_fqr34,_fqr55,_fqr128,_fqr1,_fqr249,_fqr134,_fqr258,_fqr259,_fqr121,_fqr260,_fqr262],[2,19109140,144851324,264743366,155282420,35390318,99344522,35248786,72425762,23756966,61781820,418281850,95893169,3432318,267953012]⟩,⟨[_fqr253,_fqr254,_fqr2,_fqr34,_fqr55,_fqr128,_fqr1,_fqr249,_fqr134,_fqr258,_fqr151,_fqr263,_fqr137,_fqr138,_fqr264],[2,19109140,532696378,149804906,35390318,99344522,35248786,72425762,23756966,61781820,5477514,117624174,150328838,327839,3432318]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr249,_fqr134,_fqr151,_fqr140,_fqr277,_fqr271,_fqr275,_fqr154],[1,30890910,16090366,266348189,17695159,49672261,17624393,36212881,11878483,77641210,(-655678),89702997,9554570,1716159,133976506]⟩,⟨[_fqr253,_fqr19,_fqr2,_fqr3,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr155,_fqr140,_fqr156,_fqr277,_fqr278,_fqr279],[2,61781820,232562634,33581995,35390318,99344522,35248786,121094358,72425762,144851324,(-1311356),89519693,179405994,19109140,3432318]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr114,_fqr34,_fqr5,_fqr1,_fqr291,_fqr277,_fqr195,_fqr305,_fqr40,_fqr197,_fqr79,_fqr306],[4,123563640,38218280,289702648,1152834948,127908408,70497572,144851524,358811988,49016583,6864636,2375821588,337216980,337216980,596067132]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr18,_fqr55,_fqr128,_fqr1,_fqr291,_fqr151,_fqr277,_fqr195,_fqr305,_fqr212,_fqr79,_fqr311],[8,247127280,76436560,4781405668,1142592564,1398409380,140995144,289703048,1493438044,717623976,(-251569179),13729272,2072843340,674433960,3003093876]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr17,_fqr2,_fqr5,_fqr1,_fqr291,_fqr277,_fqr195,_fqr305,_fqr212,_fqr46,_fqr79,_fqr312],[4,123563640,38218280,47514332,1222986640,127908408,70497572,144851524,358811988,49016583,6864636,337216980,1152834948,337216980,596067132]⟩]
private theorem _fqk10:FQ.allOk 14 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr134,_fqr259,_fqr140,_fqr7,_fqr268,_fqr266,_fqr269],[1,30890910,72425662,54730473,17695159,49672261,17624393,77641210,36212881,89519693,178250015,(-655678),9554570,66988253,1716159,66988253]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr134,_fqr259,_fqr140,_fqr273,_fqr271,_fqr272,_fqr269],[1,30890910,72425662,54730473,17695159,49672261,17624393,77641210,36212881,89519693,178250015,(-655678),66988253,9554570,1716159,66988253]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr55,_fqr128,_fqr1,_fqr249,_fqr134,_fqr259,_fqr151,_fqr140,_fqr276,_fqr271,_fqr275,_fqr269,_fqr152],[2,61781820,564877110,35390318,99344522,35248786,72425762,23756966,885986762,155282420,(-1311356),266348189,19109140,3432318,266348189,264743366]⟩,⟨[_fqr253,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr155,_fqr140,_fqr156,_fqr283,_fqr281,_fqr284,_fqr269,_fqr285],[2,38959465,198980639,35390318,99344522,35248786,82134893,72425762,105891859,(-1311356),89519693,19109140,27458746,3432318,36270730,(-61781820)]⟩,⟨[_fqr253,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr119,_fqr249,_fqr140,_fqr283,_fqr284,_fqr269,_fqr286,_fqr287,_fqr46,_fqr288],[1,72425662,54730473,17695159,49672261,17624393,11878483,36212881,(-655678),9554570,1716159,66988253,(-3432403),10296970,89519693,48852888]⟩,⟨[_fqr253,_fqr2,_fqr3,_fqr4,_fqr5,_fqr1,_fqr82,_fqr249,_fqr155,_fqr140,_fqr284,_fqr286,_fqr287,_fqr46,_fqr289,_fqr290],[2,168608430,73429427,49672261,63954204,35248786,121094358,72425762,144851324,(-1311356),3432318,(-6864806),20593940,576417474,19109140,17161590]⟩,⟨[_fqr253,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr291,_fqr140,_fqr283,_fqr284,_fqr269,_fqr286,_fqr287,_fqr77,_fqr79,_fqr288],[1,72425662,54730473,17695159,49672261,17624393,36212881,(-655678),9554570,1716159,66988253,(-3432403),10296970,89519693,84304245,48852888]⟩,⟨[_fqr253,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr291,_fqr140,_fqr284,_fqr286,_fqr287,_fqr77,_fqr79,_fqr78,_fqr289,_fqr290],[1,72425662,188706979,17695159,49672261,17624393,36212881,(-655678),1716159,(-3432403),10296970,89519693,84304245,133976506,9554570,8580795]⟩,⟨[_fqr253,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr155,_fqr258,_fqr140,_fqr156,_fqr283,_fqr284,_fqr269,_fqr292],[2,38959465,198980639,35390318,99344522,35248786,82134893,72425762,105891859,34323074,(-1311356),89519693,19109140,3432318,36270730,27458746]⟩,⟨[_fqr253,_fqr19,_fqr18,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr255,_fqr259,_fqr293,_fqr179,_fqr294,_fqr181,_fqr7,_fqr295],[2,61781820,158929747,257762520,32014076,35248786,59899897,72425762,27885621,166067896,144851324,59825689,(-172736945),38432600,19109140,3432318]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr18,_fqr55,_fqr1,_fqr82,_fqr249,_fqr255,_fqr259,_fqr151,_fqr293,_fqr294,_fqr183,_fqr296,_fqr185],[1,30890910,9554570,109377718,144888298,17624393,71667368,36212881,27848617,142859637,16007038,88432700,(-116281317),19216300,1716159,59825689]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr114,_fqr2,_fqr55,_fqr128,_fqr1,_fqr291,_fqr259,_fqr293,_fqr294,_fqr183,_fqr296,_fqr186,_fqr79],[8,247127280,76436560,42287138,435419516,857718816,39299316,140995144,289703048,356612340,537118158,(-537118158),88208337,13729272,176615118,674433960]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr1,_fqr119,_fqr259,_fqr294,_fqr183,_fqr296,_fqr297,_fqr298],[10,308909100,95545700,724256620,1083210754,176615118,444904602,764675622,176243930,843042450,710688102,(-803859036),132337311,17161590,362128810,803859036]⟩,⟨[_fqr253,_fqr19,_fqr17,_fqr2,_fqr18,_fqr55,_fqr128,_fqr1,_fqr249,_fqr255,_fqr259,_fqr293,_fqr294,_fqr188,_fqr7,_fqr272],[30,926727300,120022418,956839984,648630184,3627506084,1234588,528731790,1086386430,118784830,2132064306,2292792278,(-2411577108),397011933,286637100,51484770]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr1,_fqr119,_fqr259,_fqr294,_fqr195,_fqr305,_fqr297,_fqr298],[10,308909100,95545700,724256620,1083210754,176615118,444904602,764675622,176243930,843042450,710688102,(-803859036),132337311,17161590,362128810,803859036]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr2,_fqr5,_fqr1,_fqr291,_fqr151,_fqr294,_fqr277,_fqr195,_fqr305,_fqr212,_fqr77,_fqr313,_fqr79],[1,30890910,9554570,615658809,31977102,17624393,36212881,309912149,149016783,387736563,(-25000050),1716159,382337811,(-21703412),149016783,84304245]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr14,_fqr5,_fqr1,_fqr255,_fqr314,_fqr294,_fqr277,_fqr221,_fqr7,_fqr315,_fqr46,_fqr297],[2,61781820,17405387,229155509,28101415,63954204,35248786,56202830,127445937,298033566,265689378,(-50000100),19109140,3432318,520214644,72425762]⟩,⟨[_fqr253,_fqr19,_fqr5,_fqr1,_fqr249,_fqr294,_fqr277,_fqr221,_fqr7,_fqr315,_fqr46,_fqr321,_fqr322,_fqr323,_fqr324,_fqr197],[4,123563640,127908408,70497572,168608490,1544777312,3448366612,(-723372073),38218280,6864636,541341628,23756966,933283992,611493320,2493487492,1881994292]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr14,_fqr5,_fqr1,_fqr249,_fqr294,_fqr277,_fqr221,_fqr7,_fqr315,_fqr46,_fqr321,_fqr325],[8,247127280,579405296,2445973280,337216980,255816816,140995144,337216980,(-337216980),43190016,182337411,76436560,13729272,2305669896,47513932,1529351244]⟩,⟨[_fqr253,_fqr19,_fqr17,_fqr5,_fqr1,_fqr249,_fqr151,_fqr314,_fqr294,_fqr277,_fqr221,_fqr7,_fqr315,_fqr46,_fqr321,_fqr332],[2,61781820,211750122,63954204,35248786,84304245,23757226,211750182,466642056,265689378,(-50000100),19109140,3432318,552660248,11878483,168608490]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr5,_fqr1,_fqr291,_fqr294,_fqr226,_fqr277,_fqr221,_fqr7,_fqr315,_fqr77,_fqr313,_fqr79],[1,30890910,72425662,178300723,31977102,17624393,36212881,21570846,127445937,132844689,(-25000050),9554570,1716159,(-221575011),21570846,84304245]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr114,_fqr2,_fqr5,_fqr1,_fqr82,_fqr249,_fqr255,_fqr314,_fqr294,_fqr226,_fqr277,_fqr242,_fqr333],[7,216236370,66881990,306975469,1048100896,223839714,123370751,63875348,253490167,49008243,200004165,551004252,492113229,929912823,175000350,12013113]⟩,⟨[_fqr253,_fqr19,_fqr254,_fqr114,_fqr2,_fqr5,_fqr1,_fqr82,_fqr249,_fqr255,_fqr314,_fqr294,_fqr226,_fqr277,_fqr264,_fqr244],[7,216236370,66881990,306975469,1048100896,223839714,123370751,63875348,253490167,49008243,200004165,551004252,492113229,929912823,12013113,175000350]⟩,⟨[_fqr253,_fqr254,_fqr114,_fqr2,_fqr55,_fqr1,_fqr82,_fqr249,_fqr255,_fqr314,_fqr293,_fqr294,_fqr226,_fqr334,_fqr285,_fqr335],[7,66881990,73641669,571939210,476161686,123370751,63875348,253490167,49008243,83337265,350000700,(-148997148),142112529,(-219658747),(-216236370),12013113]⟩,⟨[_fqr253,_fqr254,_fqr114,_fqr2,_fqr55,_fqr1,_fqr82,_fqr249,_fqr255,_fqr314,_fqr293,_fqr294,_fqr226,_fqr286,_fqr287,_fqr335],[7,66881990,73641669,571939210,476161686,123370751,63875348,253490167,49008243,83337265,350000700,(-148997148),142112529,(-147579957),72078790,12013113]⟩,⟨[_fqr253,_fqr254,_fqr114,_fqr2,_fqr55,_fqr1,_fqr82,_fqr249,_fqr255,_fqr314,_fqr293,_fqr294,_fqr226,_fqr336,_fqr292,_fqr335],[7,66881990,73641669,571939210,476161686,123370751,63875348,253490167,49008243,83337265,350000700,(-148997148),142112529,3422377,216236370,12013113]⟩]
private theorem _fqk11:FQ.allOk 15 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[2,163897688,1021089404,232909565,46212817,160,40,76374440,138637801,45935818,69642345,138638250,370624376,(-15149132),49199048,9105422]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr3,_fqr19,_fqr5,_fqr6,_fqr7,_fqr20,_fqr21,_fqr11,_fqr22,_fqr23,_fqr24,_fqr25],[54,4425237576,1328374296,16546665351,33450262420,1215332286,561501359,4320,1080,1749689661,1000599736,8824200768,3743232750,26231689494,2261587344,245846394,312420219]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr5,_fqr6,_fqr26,_fqr7,_fqr8,_fqr9,_fqr10,_fqr27,_fqr12,_fqr23,_fqr24,_fqr28,_fqr29],[84,6883702896,2066360016,18327148762,6720,1680,18579827578,3207726480,5822787642,769576702,2924978490,5822806500,15566223792,7368200425,382427724,1159727654,25562361732]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr22,_fqr23,_fqr24,_fqr30,_fqr31,_fqr32,_fqr33],[2,163897688,49199048,996367772,938990580,1859289896,160,40,440266721,1728390436,1221991866,349923502,9105422,231986575,673259118,38187220,1589752186]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr34,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr22,_fqr23,_fqr24,_fqr30,_fqr32,_fqr35],[40,3277953760,983980960,16820184775,27724409972,1295461832,3200,800,3016284710,924231858,8805334420,23643246300,2377310750,182108440,4639731500,301628471,2772765000]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr3,_fqr6,_fqr26,_fqr8,_fqr10,_fqr11,_fqr12,_fqr23,_fqr24,_fqr28,_fqr36,_fqr37,_fqr38],[12,983386128,295194288,1113235441,909327898,240,6630465851,831826806,417854070,831829500,2223746256,2586008510,54632532,243233749,229123320,960,16003692714]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr7,_fqr10,_fqr27,_fqr39,_fqr23,_fqr24,_fqr30,_fqr36,_fqr37,_fqr40,_fqr33],[20,1638976880,491990480,3940077835,14350876480,400,486467498,4402667210,4159153530,3472409685,1066897530,91054220,2319865750,138638451,1600,14573337238,2772771030]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr23,_fqr24,_fqr30,_fqr36,_fqr37,_fqr40,_fqr35],[20,1638976880,491990480,3940077835,6032569420,400,4159153530,486467498,4402667210,3472409685,1066897530,91054220,2319865750,138638451,1600,10414183708,1386382500]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr10,_fqr27,_fqr12,_fqr23,_fqr24,_fqr36,_fqr41,_fqr33],[20,1638976880,491990480,233834075,10644632720,7160849718,400,486467498,1386378010,696423450,4159153530,3706243760,1066897530,91054220,138638451,7160848118,2772771030]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr5,_fqr6,_fqr26,_fqr7,_fqr8,_fqr42,_fqr10,_fqr12,_fqr23,_fqr24,_fqr36,_fqr41,_fqr35],[20,1638976880,491990480,233834075,675370528,400,4159153530,486467498,1386378010,1163162830,696423450,3706243760,1066897530,91054220,138638451,675368928,2549545330]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr5,_fqr6,_fqr7,_fqr10,_fqr27,_fqr39,_fqr22,_fqr23,_fqr24,_fqr30,_fqr31,_fqr43],[70,5736419080,1721966680,36482210059,50250821274,5600,1400,1050676766,15409335235,4852338750,17816962934,29188782330,6993938740,318689770,8119530125,14594384130,811214317]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr6,_fqr9,_fqr10,_fqr27,_fqr23,_fqr24,_fqr30,_fqr44,_fqr45,_fqr46,_fqr33,_fqr37,_fqr38],[2,163897688,49199048,3709887350,40,225624094,440266721,3054977600,349923502,9105422,231986575,38187220,2013956298,741248752,2916339350,160,305496774]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr10,_fqr27,_fqr39,_fqr23,_fqr24,_fqr30,_fqr44,_fqr46,_fqr33,_fqr37,_fqr47],[4,327795376,98398096,159745360,11898935484,80,880533442,6109955200,451248188,1706825153,18210844,463973150,76374440,871503956,5832678700,320,4027912596]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr6,_fqr7,_fqr10,_fqr11,_fqr39,_fqr24,_fqr30,_fqr46,_fqr37,_fqr40,_fqr48,_fqr49],[2,163897688,49199048,1008328636,40,76374440,440266721,138638250,416560194,9105422,231986575,324688558,160,1714926660,405071694,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr10,_fqr27,_fqr39,_fqr24,_fqr30,_fqr44,_fqr45,_fqr46,_fqr33,_fqr37,_fqr50],[2,163897688,49199048,79872680,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,3413650306,435751978,2916339350,160,1399694008]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr10,_fqr27,_fqr39,_fqr24,_fqr30,_fqr44,_fqr46,_fqr33,_fqr37,_fqr51,_fqr52],[2,163897688,49199048,79872680,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,435751978,2916339350,160,1399694008,3413650306]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr39,_fqr23,_fqr24,_fqr30,_fqr44,_fqr46,_fqr33,_fqr47],[4,327795376,98398096,159745680,11898935484,320,80,880533442,6109955200,451248188,1706825153,18210844,463973150,76374440,871503636,5832678700,4027912596]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr10,_fqr11,_fqr12,_fqr24,_fqr41,_fqr48,_fqr49],[2,163897688,49199048,91871636,591768442,1298366466,40,76374440,184573619,23706527,138638250,416560194,9105422,1298366306,405071694,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr39,_fqr24,_fqr30,_fqr44,_fqr45,_fqr46,_fqr33,_fqr50],[2,163897688,49199048,79872840,2535817436,160,40,440266721,3054977600,225624094,9105422,231986575,38187220,3413650306,435751818,2916339350,1399694008]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr34,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr12,_fqr24,_fqr30,_fqr44,_fqr33,_fqr51,_fqr52],[2,163897688,49199048,15496370,305496934,2310193342,160,40,214642627,3054977600,225624094,9105422,6362481,38187220,2916339350,1399694008,3413650306]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr5,_fqr6,_fqr7,_fqr8,_fqr42,_fqr10,_fqr12,_fqr23,_fqr24,_fqr35,_fqr48,_fqr49],[2,163897688,49199048,91871636,160,40,76374440,184573619,649183153,23706527,416560194,176649466,9105422,787821403,1111669558,834392656]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr7,_fqr10,_fqr24,_fqr28,_fqr30,_fqr44,_fqr46,_fqr35,_fqr48,_fqr50,_fqr62,_fqr63],[2522,206674984568,62039999528,201760,50440,95009802534,555176335181,11481937142,51934652240,292535071075,649183153,934714676272,174822833250,653615699794,280295311328,1297469736116,470101836629]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr3,_fqr5,_fqr6,_fqr7,_fqr10,_fqr22,_fqr24,_fqr30,_fqr35,_fqr52,_fqr70,_fqr47],[2,163897688,49199048,1855483860,591768442,160,40,76374440,440266721,1298366306,9105422,231986575,138638250,893294612,881806112,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr5,_fqr6,_fqr26,_fqr10,_fqr39,_fqr22,_fqr24,_fqr30,_fqr44,_fqr35,_fqr52,_fqr70,_fqr51],[2,163897688,49199048,3937087754,160,40,3054977600,440266721,3799761858,439287324,9105422,231986575,38187220,138638250,3852937630,4013425088,1399694008]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr2,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr27,_fqr71,_fqr24,_fqr30,_fqr44,_fqr46,_fqr72],[10,819488440,245995240,2080251005,4808228632,800,200,584756670,349923502,2201333605,693191250,427923570,45527110,1159932875,15974349,3706243760,4083180230]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr34,_fqr3,_fqr5,_fqr6,_fqr10,_fqr11,_fqr12,_fqr23,_fqr24,_fqr30,_fqr44,_fqr80,_fqr81],[4,327795376,98398096,30992740,610993868,11447687296,320,80,429285254,277276500,451248188,1706825153,18210844,12724962,76374440,6109955200,4027912596]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr82,_fqr20,_fqr11,_fqr24,_fqr28,_fqr44,_fqr80,_fqr83],[3268,267808822192,80391244432,1422751918059,261440,65360,107045147222,340329758564,579870827925,2194809738076,1211200460768,226534900500,14878259548,56411809726,8875343869,1864816160562,597491542440]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr7,_fqr10,_fqr27,_fqr39,_fqr24,_fqr28,_fqr30,_fqr44,_fqr87,_fqr37,_fqr40],[170,13931303480,4181919080,28956347095,91892438020,3400,6182602202,37422671285,11784251250,34049796825,773960870,584756670,19718858875,154612599,21308860770,13600,148746107602]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr10,_fqr27,_fqr12,_fqr24,_fqr28,_fqr44,_fqr87,_fqr41],[170,13931303480,4181919080,5093449730,57842641195,85739963682,3400,6182602202,14330937950,3372874460,11784251250,34049796825,773960870,584756670,154612599,21308860770,85739950082]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr5,_fqr6,_fqr9,_fqr10,_fqr11,_fqr12,_fqr23,_fqr24,_fqr30,_fqr88,_fqr45,_fqr89],[2,163897688,49199048,305496934,3709887350,160,40,7748185,222390812,138638250,217875909,349923502,9105422,14110666,38187220,1250211898,2673105400]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr7,_fqr42,_fqr9,_fqr10,_fqr71,_fqr24,_fqr30,_fqr46,_fqr35,_fqr93,_fqr47],[2,163897688,49199048,160,40,76374440,446647306,416560194,440266721,405071694,9105422,231986575,741248752,585285556,706597864,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr7,_fqr42,_fqr9,_fqr10,_fqr24,_fqr30,_fqr46,_fqr35,_fqr49,_fqr93,_fqr48],[2,163897688,49199048,160,40,76374440,649183153,416560194,440266721,9105422,231986575,741248752,787821403,127794792,706597864,405071694]⟩]
private theorem _fqk12:FQ.allOk 16 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr34,_fqr5,_fqr6,_fqr9,_fqr10,_fqr94,_fqr24,_fqr30,_fqr88,_fqr35,_fqr93,_fqr51,_fqr52],[2,163897688,49199048,2237353582,2978602334,160,40,225624094,440266721,2673105400,9105422,231986575,38187220,138638250,3036017458,1399694008,2649905906]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr27,_fqr23,_fqr24,_fqr30,_fqr88,_fqr46,_fqr49,_fqr72],[56,4589135264,1377573344,7602483859,4480,1120,21265708730,1419982042,12327468188,3881871000,4349520922,254951816,6495624100,359251139,20754965056,6606292304,17469913596]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr7,_fqr42,_fqr10,_fqr39,_fqr24,_fqr30,_fqr88,_fqr45,_fqr46,_fqr35,_fqr50,_fqr100],[174,14259098856,4280317176,13920,3480,5231380552,57994252946,38303204727,32707747558,792171714,20182832025,706597864,21286591742,31780893866,70055780696,17145767656,49461850480]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr6,_fqr26,_fqr7,_fqr10,_fqr27,_fqr22,_fqr24,_fqr28,_fqr30,_fqr88,_fqr46,_fqr50,_fqr37,_fqr38],[50,4097442200,1229976200,1000,20564897405,1033422958,11006668025,3465956250,1597181930,227635550,6626977815,5799664375,437969021,15336854940,67339713560,4000,213533928832]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr24,_fqr30,_fqr88,_fqr46,_fqr35,_fqr50,_fqr101,_fqr37,_fqr40],[80,6555907520,1967961920,1600,24217289660,2649905906,17610668840,15649728525,364216880,9279463000,202535847,14000221555,5545530000,2989642200,10039780370,6400,34860591931]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr24,_fqr30,_fqr88,_fqr46,_fqr35,_fqr50,_fqr101,_fqr41],[80,6555907520,1967961920,34860591931,1600,24217289660,2649905906,17610668840,15649728525,364216880,9279463000,202535847,14000221555,5545530000,2989642200,10039780370,34860585531]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr7,_fqr10,_fqr27,_fqr39,_fqr24,_fqr28,_fqr30,_fqr88,_fqr87,_fqr37,_fqr40],[50,4097442200,1229976200,8516572675,27269717220,1000,1806285934,11006668025,3465956250,10014646125,227635550,141671060,5799664375,51537533,6570473950,4000,44434001204]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr10,_fqr27,_fqr12,_fqr24,_fqr28,_fqr88,_fqr87,_fqr41],[50,4097442200,1229976200,1498073450,17255071095,25902782404,1000,1806285934,4214981750,992021900,3465956250,10014646125,227635550,141671060,51537533,6570473950,25902778404]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr5,_fqr6,_fqr7,_fqr20,_fqr11,_fqr12,_fqr22,_fqr106,_fqr23,_fqr24,_fqr107,_fqr25],[918,75229038792,22582363032,456867706645,930673969992,73440,18360,26803323981,37685580528,63634956750,118998335532,497612447784,3577139367,48251652368,4179388698,980466752,5311143723]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr34,_fqr5,_fqr6,_fqr26,_fqr9,_fqr10,_fqr27,_fqr39,_fqr23,_fqr24,_fqr107,_fqr30,_fqr29],[12,983386128,295194288,9673487004,13086097004,960,240,7705531512,700734252,2641600326,831829500,1034882512,4042945165,54632532,152748880,1391919450,10828594212]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr34,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr22,_fqr71,_fqr23,_fqr24,_fqr30,_fqr32,_fqr35],[40,3277953760,983980960,2957979789,1295461832,3200,800,3016284710,924231858,8805334420,9781041314,13862204986,2377310750,182108440,4639731500,301628471,2772765000]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr39,_fqr12,_fqr23,_fqr24,_fqr107,_fqr30,_fqr36,_fqr33],[180,14750791920,4427914320,32878231135,175222168740,14400,3600,27312185550,73917444120,9210517865,12311819340,29060777690,819487980,486467498,8566972410,2707148553,61440001620]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr5,_fqr6,_fqr26,_fqr7,_fqr8,_fqr42,_fqr10,_fqr12,_fqr23,_fqr24,_fqr107,_fqr36,_fqr35],[220,18028745680,5411895280,3134982265,17600,4400,47861216730,5097879130,15250158110,12372685550,7660657950,40768681360,12861487710,1001596420,28140372,1609444077,27622893050]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr39,_fqr12,_fqr23,_fqr24,_fqr30,_fqr44,_fqr47,_fqr33],[4,327795376,98398096,595497498,11463183666,320,80,444781624,6109955200,610993868,435751818,1706825153,18210844,28221332,76374440,4027912596,5832678700]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr5,_fqr6,_fqr7,_fqr42,_fqr10,_fqr22,_fqr23,_fqr24,_fqr30,_fqr47,_fqr35],[4,327795376,98398096,557098340,1297939952,320,80,152748880,603256942,880533442,1390218728,145018835,18210844,463973150,835664924,880533442]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr6,_fqr10,_fqr11,_fqr27,_fqr22,_fqr23,_fqr24,_fqr107,_fqr30,_fqr44,_fqr51,_fqr37,_fqr38],[180,14750791920,4427914320,8092135595,3600,39624004890,5255506890,7221935610,33356193840,862054000,819487980,1983155914,20878791750,462115929,82861126440,14400,120345580920]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr24,_fqr37,_fqr40,_fqr48,_fqr49],[2,163897688,49199048,591768442,40,76374440,138637801,45935818,69642345,138638250,370624376,9105422,160,1298366466,405071694,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr10,_fqr27,_fqr39,_fqr24,_fqr30,_fqr44,_fqr33,_fqr45,_fqr37,_fqr40,_fqr50],[2,163897688,49199048,515624658,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,2916339350,3413650306,160,435751978,1399694008]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr10,_fqr27,_fqr39,_fqr24,_fqr30,_fqr44,_fqr51,_fqr33,_fqr37,_fqr40,_fqr52],[2,163897688,49199048,515624658,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,1399694008,2916339350,160,435751978,3413650306]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr24,_fqr41,_fqr48,_fqr49],[2,163897688,49199048,591768442,1298366466,40,76374440,138637801,45935818,69642345,138638250,370624376,9105422,1298366306,405071694,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr39,_fqr12,_fqr24,_fqr30,_fqr44,_fqr33,_fqr45,_fqr50],[2,163897688,49199048,297748749,2317941527,160,40,222390812,3054977600,305496934,217875909,9105422,14110666,38187220,2916339350,3413650306,1399694008]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr3,_fqr5,_fqr6,_fqr10,_fqr27,_fqr39,_fqr12,_fqr24,_fqr30,_fqr44,_fqr51,_fqr33,_fqr52],[2,163897688,49199048,297748749,2317941527,160,40,222390812,3054977600,305496934,217875909,9105422,14110666,38187220,1399694008,2916339350,3413650306]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr34,_fqr3,_fqr19,_fqr5,_fqr6,_fqr10,_fqr11,_fqr39,_fqr23,_fqr24,_fqr107,_fqr30,_fqr87],[6,491693064,147597144,983977746,2339915620,2641601532,1145616600,480,120,1320800163,415914750,867808382,667898306,27316266,76374440,695959725,5414297106]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr7,_fqr42,_fqr9,_fqr10,_fqr108,_fqr23,_fqr24,_fqr107,_fqr30,_fqr35,_fqr46,_fqr48],[98,8030986712,2410753352,7840,1960,2490758576,12410345245,18325467866,21573069329,6257944920,2606477078,446165678,417196328,11367342175,25461564415,36321188848,38618347878]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr5,_fqr6,_fqr9,_fqr10,_fqr24,_fqr30,_fqr44,_fqr51,_fqr35,_fqr100,_fqr46,_fqr52],[2,163897688,49199048,305496934,2310193342,160,40,225624094,440266721,9105422,231986575,38187220,1399694008,138638250,3054977600,435751818,3413650306]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr6,_fqr10,_fqr27,_fqr22,_fqr23,_fqr24,_fqr107,_fqr30,_fqr44,_fqr51,_fqr35,_fqr37,_fqr38],[180,14750791920,4427914320,8092135595,3600,39624004890,7221935610,33356193840,862054000,819487980,1983155914,20878791750,462115929,82861126440,5255506890,14400,120345580920]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr24,_fqr30,_fqr44,_fqr51,_fqr35,_fqr101,_fqr37,_fqr40],[100,8194884400,2459952400,17247107135,2000,29258932840,3413650306,22013336050,19815330465,455271100,11599328750,202535847,1711694280,6931912500,13056065080,8000,64215322486]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr24,_fqr30,_fqr44,_fqr51,_fqr35,_fqr101,_fqr41],[100,8194884400,2459952400,17247107135,64215322486,2000,29258932840,3413650306,22013336050,19815330465,455271100,11599328750,202535847,1711694280,6931912500,13056065080,64215314486]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr6,_fqr26,_fqr10,_fqr27,_fqr12,_fqr22,_fqr23,_fqr24,_fqr107,_fqr30,_fqr88,_fqr37,_fqr38],[30,2458465320,737985720,1704989470,600,15456298770,4852165185,2079573750,1751835630,3807530010,4308823010,136581330,188005904,1727962995,290799444,2400,29486457510]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr7,_fqr10,_fqr27,_fqr39,_fqr23,_fqr24,_fqr30,_fqr88,_fqr37,_fqr40,_fqr33],[40,3277953760,983980960,7186963415,28701752960,800,1250211898,8805334420,9704691570,7638011625,747410550,182108440,4639731500,138638451,3200,34969489418,6931926570]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr18,_fqr3,_fqr6,_fqr7,_fqr10,_fqr39,_fqr22,_fqr24,_fqr30,_fqr37,_fqr40,_fqr35,_fqr47],[2,163897688,49199048,80383136,603256942,40,76374440,440266721,11488500,405071694,9105422,231986575,160,904783272,138638250,127794792]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr3,_fqr6,_fqr7,_fqr10,_fqr108,_fqr39,_fqr24,_fqr107,_fqr30,_fqr37,_fqr40,_fqr35,_fqr48],[10,819488440,245995240,1703314535,4402669220,200,333949153,2201333605,239615235,2002929225,45527110,15974349,1159932875,800,8712461633,932806485,2344845450]⟩]
private theorem _fqk13:FQ.allOk 16 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr24,_fqr30,_fqr88,_fqr37,_fqr40,_fqr35,_fqr51,_fqr52],[50,4097442200,1229976200,9377624745,1000,17645751130,1405196682,11006668025,9153594055,227635550,5799664375,252082159,4000,22757178642,3465956250,6888416560,10039780370]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr3,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr27,_fqr12,_fqr23,_fqr24,_fqr88,_fqr41,_fqr33],[40,3277953760,983980960,21063741335,20144514378,800,1250211898,2772756020,225524105,1392846900,9704691570,7412487520,747410550,182108440,138638451,20144511178,6931926570]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr17,_fqr18,_fqr5,_fqr6,_fqr7,_fqr42,_fqr10,_fqr22,_fqr23,_fqr24,_fqr30,_fqr35,_fqr47],[4,327795376,98398096,557098340,1297939952,320,80,152748880,603256942,880533442,1390218728,145018835,18210844,463973150,880533442,835664924]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr5,_fqr6,_fqr7,_fqr8,_fqr42,_fqr9,_fqr10,_fqr108,_fqr12,_fqr24,_fqr107,_fqr41,_fqr35,_fqr48],[20,1638976880,491990480,5212955756,400,667898306,1386378010,2399739995,299614690,696423450,479230470,3706243760,91054220,31948698,5212954156,4265352965,4689690900]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr34,_fqr5,_fqr6,_fqr26,_fqr7,_fqr10,_fqr39,_fqr24,_fqr30,_fqr88,_fqr41,_fqr35,_fqr51,_fqr52],[50,4097442200,1229976200,9377624745,22757178642,1000,17645751130,1405196682,11006668025,9153594055,227635550,5799664375,252082159,22757174642,3465956250,6888416560,10039780370]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr114,_fqr2,_fqr115,_fqr5,_fqr6,_fqr7,_fqr8,_fqr11,_fqr116,_fqr117,_fqr46,_fqr79,_fqr118],[1,81948844,24599524,68332659,348863669,138638451,80,20,38187220,104140073,69319125,161681033,4552711,370624376,440266721,139947438]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr114,_fqr2,_fqr5,_fqr6,_fqr7,_fqr119,_fqr120,_fqr27,_fqr116,_fqr121,_fqr117,_fqr46,_fqr122,_fqr123],[2,163897688,49199048,416560194,417832462,160,40,76374440,603256540,277276902,138638250,603256942,69973719,9105422,741248752,208280146,138638250]⟩,⟨[_fqr0,_fqr1,_fqr16,_fqr2,_fqr5,_fqr6,_fqr7,_fqr8,_fqr11,_fqr124,_fqr116,_fqr121,_fqr117,_fqr77,_fqr79,_fqr125],[2,163897688,49199048,417832462,160,40,76374440,208280146,138638250,277276902,603256942,69973719,9105422,186694948,880533442,416560194]⟩,⟨[_fqr253,_fqr254,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr1,_fqr249,_fqr255,_fqr256,_fqr257,_fqr258,_fqr259,_fqr121,_fqr260,_fqr261],[15,143318550,1086384930,1624816131,324315092,667356903,1147013433,264365895,543193215,59392415,1146396139,1146396139,463363650,1529395803,216786870,25742385,1205788554]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr18,_fqr14,_fqr55,_fqr128,_fqr1,_fqr249,_fqr255,_fqr259,_fqr141,_fqr7,_fqr265,_fqr266,_fqr267],[30,926727300,2172769860,3249632262,648630184,2292792278,540689940,1500003000,528731790,1086386430,118784830,2132064306,794023866,286637100,602894277,51484770,602894277]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr18,_fqr14,_fqr55,_fqr128,_fqr1,_fqr249,_fqr255,_fqr259,_fqr141,_fqr270,_fqr271,_fqr272,_fqr267],[30,926727300,2172769860,3249632262,648630184,2292792278,540689940,1500003000,528731790,1086386430,118784830,2132064306,794023866,602894277,286637100,51484770,602894277]⟩,⟨[_fqr253,_fqr19,_fqr114,_fqr2,_fqr18,_fqr14,_fqr55,_fqr128,_fqr1,_fqr249,_fqr255,_fqr259,_fqr141,_fqr274,_fqr271,_fqr275,_fqr267],[30,926727300,2172769860,3249632262,648630184,2292792278,540689940,1500003000,528731790,1086386430,118784830,2132064306,794023866,602894277,286637100,51484770,602894277]⟩,⟨[_fqr253,_fqr114,_fqr2,_fqr18,_fqr14,_fqr55,_fqr128,_fqr1,_fqr82,_fqr249,_fqr155,_fqr258,_fqr141,_fqr280,_fqr281,_fqr282,_fqr267],[3,178054768,309274339,21606761,217624380,54068994,150000300,52873179,3586769,108638643,39222218,92672730,71557943,28663710,258812499,5148477,54406095]⟩]
private theorem _fqk14:FQ.allOk 16 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr10,_fqr20,_fqr11,_fqr129,_fqr130,_fqr131,_fqr132,_fqr133],[2,49199048,416560094,491722068,210556564,175583014,175583174,40,76374440,142222355,66057791,249472620,138638250,163897688,752673942,9105422,279894876,249472620]⟩,⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr55,_fqr128,_fqr14,_fqr7,_fqr10,_fqr134,_fqr20,_fqr11,_fqr27,_fqr129,_fqr130,_fqr121,_fqr131,_fqr135],[2,49199048,416560094,325406988,92425474,92425634,40,76374440,208280146,325332749,46213467,92424783,46213467,163897688,1085304102,243894363,9105422,695682576]⟩,⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr82,_fqr20,_fqr11,_fqr129,_fqr130,_fqr121,_fqr131,_fqr133],[10,245995240,2082800470,3018400092,3012046952,1157809946,1157810746,200,381872200,1041400730,1858475974,2087047728,693191250,819488440,2643790206,349868595,45527110,2087047728]⟩,⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr55,_fqr128,_fqr14,_fqr7,_fqr10,_fqr134,_fqr20,_fqr11,_fqr27,_fqr129,_fqr136,_fqr137,_fqr138,_fqr139],[2,49199048,26938568,1021089564,92425474,92425634,40,76374440,208280146,325332749,46213467,92424783,46213467,163897688,306061050,389621526,3787283,9105422]⟩,⟨[_fqr126,_fqr1,_fqr17,_fqr2,_fqr5,_fqr14,_fqr7,_fqr10,_fqr134,_fqr20,_fqr27,_fqr151,_fqr140,_fqr141,_fqr153,_fqr147,_fqr150,_fqr154],[1,81948844,47136458,602969485,80,20,38187220,104140073,24029200,69319125,69319125,92424783,(-100000200),46212817,234979369,24599524,4552711,347841288]⟩,⟨[_fqr126,_fqr1,_fqr2,_fqr4,_fqr5,_fqr14,_fqr7,_fqr10,_fqr120,_fqr155,_fqr11,_fqr140,_fqr141,_fqr156,_fqr153,_fqr157,_fqr158],[5,409744220,1511323275,22968159,400,100,190936100,520700365,118532640,1041400235,346595625,(-289595724),145616887,635327166,1174896845,122997620,22763555]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr18,_fqr55,_fqr128,_fqr14,_fqr7,_fqr10,_fqr20,_fqr11,_fqr130,_fqr178,_fqr179,_fqr180,_fqr181,_fqr15,_fqr182],[6,491693064,315312714,2187869334,1921277698,52543042,120,229123320,624840438,463973150,415914750,1386805222,934367568,730560406,(-1398340718),343455005,147597144,27316266]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr18,_fqr55,_fqr14,_fqr7,_fqr8,_fqr82,_fqr20,_fqr11,_fqr130,_fqr178,_fqr180,_fqr183,_fqr184,_fqr185],[8,655590752,196796192,367873910,3716096180,2596732292,160,305497760,833120584,940742204,1487625324,554553000,3692148628,1298366466,(-2785991790),449182833,36421688,1860589346]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr2,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr27,_fqr180,_fqr153,_fqr183,_fqr184,_fqr186,_fqr79,_fqr46],[1,81948844,24599524,208280047,579863907,23106362,23106442,20,38187220,104140073,69319125,69319125,373617619,(-13446829),4552711,463373163,440266721,278198608]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr2,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr11,_fqr130,_fqr180,_fqr183,_fqr184,_fqr79,_fqr77,_fqr187],[10,819488440,245995240,2082800470,3018400092,1157809946,1157810746,200,381872200,1041400730,693191250,1824301766,(-2087047728),328904873,45527110,4402667210,(-924999224),(-2087047728)]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr14,_fqr7,_fqr119,_fqr27,_fqr130,_fqr180,_fqr183,_fqr184,_fqr122,_fqr123],[10,819488440,245995240,2082800470,3018400092,924999224,1157809946,1157810746,200,381872200,4402667210,693191250,1824301766,(-2087047728),328904873,45527110,1041400730,2780238978]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr2,_fqr18,_fqr55,_fqr14,_fqr7,_fqr8,_fqr10,_fqr20,_fqr11,_fqr130,_fqr178,_fqr180,_fqr188,_fqr15,_fqr148],[10,819488440,924989724,1860589346,1854236206,2315620692,200,381872200,233922598,807478132,929236982,693191250,1824301766,1157810746,(-2087047728),328904873,245995240,45527110]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr34,_fqr5,_fqr14,_fqr7,_fqr8,_fqr11,_fqr153,_fqr195,_fqr196,_fqr40,_fqr197,_fqr79,_fqr198],[1,81948844,24599524,208280047,370624376,80,20,38187220,104140073,69319125,234979369,(-25000050),4552711,1019807529,440266922,440266721,138638451]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr2,_fqr5,_fqr14,_fqr7,_fqr8,_fqr11,_fqr153,_fqr195,_fqr196,_fqr211,_fqr46,_fqr79,_fqr212,_fqr198],[1,81948844,24599524,649183153,80,20,38187220,104140073,69319125,234979369,(-25000050),4552711,231986875,370624376,440266721,208280047,138638451]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr2,_fqr18,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr27,_fqr180,_fqr153,_fqr195,_fqr196,_fqr79,_fqr212,_fqr213],[1,81948844,24599524,197224233,231987624,150652920,150653000,20,38187220,104140073,69319125,69319125,373617619,50326450,4552711,440266721,208280047,382639674]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr2,_fqr18,_fqr55,_fqr128,_fqr14,_fqr7,_fqr119,_fqr27,_fqr130,_fqr180,_fqr195,_fqr196,_fqr122,_fqr123],[10,819488440,245995240,2082800470,3018400092,924999224,1157809946,1157810746,200,381872200,4402667210,693191250,1824301766,(-2087047728),328904873,45527110,1041400730,2780238978]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr2,_fqr5,_fqr14,_fqr7,_fqr8,_fqr11,_fqr180,_fqr153,_fqr195,_fqr196,_fqr77,_fqr187,_fqr79,_fqr219],[1,81948844,24599524,208280047,649183153,80,20,38187220,104140073,69319125,138638451,512256271,(-25000050),4552711,370624376,138638451,440266721,578905373]⟩,⟨[_fqr126,_fqr1,_fqr17,_fqr2,_fqr5,_fqr14,_fqr7,_fqr20,_fqr11,_fqr27,_fqr220,_fqr180,_fqr153,_fqr221,_fqr15,_fqr222,_fqr46,_fqr25],[54,4425237576,732130564,3804434241,4320,1080,1749689661,6883400248,3441700124,301532626,10417152007,26231689494,23483656886,(-4474204890),1328374296,245846394,13130316056,312420219]⟩,⟨[_fqr126,_fqr1,_fqr18,_fqr5,_fqr14,_fqr10,_fqr11,_fqr151,_fqr180,_fqr226,_fqr153,_fqr221,_fqr15,_fqr222,_fqr30,_fqr227,_fqr228,_fqr80],[4,327795376,4036602659,320,80,880533442,277276500,1592615127,2627910145,981621259,6195737766,(-863744600),98398096,18210844,463973150,76374440,2425735315,1864165745]⟩,⟨[_fqr126,_fqr1,_fqr14,_fqr10,_fqr11,_fqr220,_fqr180,_fqr153,_fqr221,_fqr15,_fqr222,_fqr46,_fqr30,_fqr229,_fqr230,_fqr227,_fqr37,_fqr38],[18,1475079192,360,3962400489,1247744250,3305755758,14798504196,20603614002,(-3886850700),442791432,81948798,6042014698,2087879175,815163052,629224070,343684980,1440,13925186380]⟩,⟨[_fqr126,_fqr1,_fqr14,_fqr7,_fqr10,_fqr11,_fqr151,_fqr180,_fqr153,_fqr221,_fqr15,_fqr222,_fqr46,_fqr30,_fqr229,_fqr228,_fqr37,_fqr40],[2,163897688,40,76374440,440266721,138638250,186696848,138638451,747235640,(-50000100),49199048,9105422,554551904,231986575,138638451,741895393,160,1485063314]⟩,⟨[_fqr126,_fqr1,_fqr5,_fqr14,_fqr7,_fqr10,_fqr11,_fqr151,_fqr180,_fqr153,_fqr221,_fqr15,_fqr222,_fqr46,_fqr30,_fqr229,_fqr228,_fqr41],[2,163897688,1485063314,40,76374440,440266721,138638250,186696848,138638451,747235640,(-50000100),49199048,9105422,554551904,231986575,138638451,741895393,1485063154]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr14,_fqr10,_fqr11,_fqr220,_fqr180,_fqr153,_fqr221,_fqr15,_fqr222,_fqr46,_fqr30,_fqr231,_fqr37,_fqr38,_fqr232],[6,491693064,5654459954,120,1320800163,415914750,2950382302,7705530306,5019407618,(-1295616900),147597144,27316266,4514979456,695959725,114561660,480,5185170828,2772695574]⟩,⟨[_fqr126,_fqr1,_fqr2,_fqr14,_fqr7,_fqr10,_fqr27,_fqr180,_fqr233,_fqr153,_fqr221,_fqr15,_fqr222,_fqr46,_fqr30,_fqr234,_fqr37,_fqr212],[30,2458465320,22867482602,600,1145616600,6604000815,2079573750,2079573750,415915956,12872192394,(-750001500),737985720,136581330,13854513976,3479798625,2735782696,2400,13623917586]⟩,⟨[_fqr126,_fqr1,_fqr18,_fqr34,_fqr5,_fqr14,_fqr10,_fqr27,_fqr151,_fqr220,_fqr180,_fqr153,_fqr221,_fqr15,_fqr222,_fqr30,_fqr239,_fqr240],[2,163897688,4137059118,598831010,160,40,440266721,138638250,4279476860,1524270312,4976532344,4325942178,(-813744500),49199048,9105422,231986575,116789042,76374440]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr34,_fqr5,_fqr14,_fqr8,_fqr241,_fqr11,_fqr180,_fqr226,_fqr153,_fqr221,_fqr15,_fqr222,_fqr77,_fqr187,_fqr79],[3,245846532,510278481,2946511774,240,60,312420219,114561660,207957375,448005500,1342649773,1600949107,(-304123470),73798572,13658133,(-7205237738),333443840,1320800163]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr5,_fqr14,_fqr7,_fqr241,_fqr20,_fqr11,_fqr27,_fqr151,_fqr220,_fqr180,_fqr153,_fqr242,_fqr243,_fqr46,_fqr25],[1188,97355226672,29224234512,95040,23760,35771233659,2721938883,151434805456,72995463845,9355656655,27901940901,238250473764,609760435464,545674466244,103876385346,5408620668,260965012331,6873244818]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr18,_fqr34,_fqr5,_fqr14,_fqr10,_fqr11,_fqr180,_fqr226,_fqr153,_fqr242,_fqr243,_fqr30,_fqr229,_fqr230,_fqr227],[18,1475079192,442791432,21106196154,11721350648,1440,360,3962400489,1247744250,8186992680,3305755758,20603614002,3886850700,81948798,2087879175,1917081638,2833061242,343684980]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr5,_fqr14,_fqr241,_fqr10,_fqr27,_fqr180,_fqr233,_fqr153,_fqr242,_fqr243,_fqr46,_fqr30,_fqr234,_fqr231],[132,10817247408,3247137168,210447371874,10560,2640,423032738,29057603586,9150124500,(-13515244272),35084464344,144324645540,27234473586,600957852,148830141004,15311113950,53730920352,2308840151]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr18,_fqr34,_fqr5,_fqr14,_fqr10,_fqr27,_fqr151,_fqr220,_fqr180,_fqr153,_fqr242,_fqr243,_fqr30,_fqr239,_fqr240],[2,163897688,49199048,4137059118,598831010,160,40,440266721,138638250,4279476860,1524270312,4976532344,4325942178,813744500,9105422,231986575,116789042,76374440]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr34,_fqr5,_fqr14,_fqr8,_fqr241,_fqr11,_fqr180,_fqr226,_fqr153,_fqr242,_fqr243,_fqr77,_fqr187,_fqr79],[3,245846532,73798572,510278481,2946511774,240,60,312420219,114561660,207957375,448005500,1342649773,1600949107,304123470,13658133,(-7205237738),333443840,1320800163]⟩,⟨[_fqr126,_fqr1,_fqr127,_fqr114,_fqr18,_fqr5,_fqr14,_fqr241,_fqr10,_fqr20,_fqr11,_fqr151,_fqr220,_fqr180,_fqr226,_fqr153,_fqr139,_fqr244],[3,245846532,73798572,3456790255,3479211408,240,60,114561660,312420219,231986575,207957375,3511942189,565430415,1578866330,211788943,1600949107,13658133,304123470]⟩]
private theorem _fqk15:FQ.allOk 17 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr55,_fqr14,_fqr7,_fqr82,_fqr10,_fqr20,_fqr11,_fqr220,_fqr178,_fqr180,_fqr226,_fqr245,_fqr164,_fqr246],[21,516590004,2307141203,6113767698,2100002520,420,801931620,2651287497,2186941533,2507668524,1455701625,1016737684,1050002100,(-507457572),268858743,(-1868224855),(-1720925724),95606931]⟩,⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr55,_fqr14,_fqr7,_fqr82,_fqr10,_fqr20,_fqr11,_fqr220,_fqr178,_fqr180,_fqr226,_fqr165,_fqr166,_fqr246],[21,516590004,2307141203,6113767698,2100002520,420,801931620,2651287497,2186941533,2507668524,1455701625,1016737684,1050002100,(-507457572),268858743,(-1294582947),573641908,95606931]⟩,⟨[_fqr126,_fqr127,_fqr114,_fqr2,_fqr55,_fqr14,_fqr7,_fqr82,_fqr10,_fqr20,_fqr11,_fqr220,_fqr178,_fqr180,_fqr226,_fqr247,_fqr170,_fqr246],[21,516590004,2307141203,6113767698,2100002520,420,801931620,2651287497,2186941533,2507668524,1455701625,1016737684,1050002100,(-507457572),268858743,147299131,1720925724,95606931]⟩]
private theorem _fqk16:FQ.allOk 17 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr126,_fqr1,_fqr114,_fqr2,_fqr18,_fqr19,_fqr5,_fqr14,_fqr7,_fqr10,_fqr20,_fqr11,_fqr130,_fqr140,_fqr141,_fqr15,_fqr142,_fqr143,_fqr144],[15,1229232660,3124200705,4527598938,2547431711,1970638717,1200,300,572808300,1562101095,1159932875,1039786875,2736452649,(-1500003000),1736716119,368992860,782642898,68290665,782642898]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr2,_fqr5,_fqr14,_fqr7,_fqr10,_fqr134,_fqr20,_fqr11,_fqr27,_fqr130,_fqr140,_fqr141,_fqr15,_fqr142,_fqr143,_fqr145],[2,163897688,416560094,325406828,160,40,76374440,208280146,325332749,46213467,92424783,46213467,921406414,(-200000400),92425634,49199048,347841288,9105422,347841288]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr2,_fqr18,_fqr19,_fqr5,_fqr14,_fqr7,_fqr10,_fqr20,_fqr11,_fqr130,_fqr140,_fqr141,_fqr146,_fqr147,_fqr148,_fqr144],[15,1229232660,3124200705,4527598938,2547431711,1970638717,1200,300,572808300,1562101095,1159932875,1039786875,2736452649,(-1500003000),1736716119,782642898,368992860,68290665,782642898]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr2,_fqr5,_fqr14,_fqr7,_fqr10,_fqr134,_fqr20,_fqr11,_fqr27,_fqr130,_fqr140,_fqr141,_fqr146,_fqr147,_fqr148,_fqr145],[2,163897688,416560094,325406828,160,40,76374440,208280146,325332749,46213467,92424783,46213467,921406414,(-200000400),92425634,347841288,49199048,9105422,347841288]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr2,_fqr18,_fqr19,_fqr5,_fqr14,_fqr7,_fqr10,_fqr20,_fqr11,_fqr130,_fqr140,_fqr141,_fqr149,_fqr147,_fqr150,_fqr144],[15,1229232660,3124200705,4527598938,2547431711,1970638717,1200,300,572808300,1562101095,1159932875,1039786875,2736452649,(-1500003000),1736716119,782642898,368992860,68290665,782642898]⟩,⟨[_fqr126,_fqr1,_fqr114,_fqr128,_fqr14,_fqr7,_fqr10,_fqr134,_fqr20,_fqr27,_fqr130,_fqr151,_fqr140,_fqr141,_fqr149,_fqr147,_fqr150,_fqr145,_fqr152],[2,163897688,1111666214,160,40,76374440,208280146,48058400,138638250,138638250,1941919522,184849566,(-200000080),92425474,602969565,49199048,9105422,602969565,510256554]⟩,⟨[_fqr126,_fqr114,_fqr2,_fqr18,_fqr19,_fqr5,_fqr14,_fqr7,_fqr9,_fqr10,_fqr20,_fqr11,_fqr129,_fqr140,_fqr141,_fqr159,_fqr160,_fqr161,_fqr144],[3,528577857,963277158,432476515,336370373,240,60,114561660,96262284,312420219,231986575,207957375,245846532,(-300000600),328090767,73798572,677622321,13658133,142089237]⟩,⟨[_fqr126,_fqr114,_fqr2,_fqr5,_fqr14,_fqr7,_fqr10,_fqr20,_fqr155,_fqr11,_fqr27,_fqr140,_fqr141,_fqr156,_fqr159,_fqr160,_fqr161,_fqr145,_fqr164],[7,264602298,1717371777,560,140,267310540,728980511,143515998,1193358031,341717877,143515998,(-700001400),323489719,578447879,172196668,254952537,31868977,331541553,(-573641908)]⟩,⟨[_fqr126,_fqr114,_fqr2,_fqr5,_fqr14,_fqr7,_fqr119,_fqr10,_fqr20,_fqr27,_fqr140,_fqr141,_fqr159,_fqr161,_fqr145,_fqr165,_fqr166,_fqr46,_fqr167],[3,624840141,488110242,240,60,114561660,72087600,312420219,207957375,207957375,(-300000600),138638451,73798572,13658133,521761932,(-27316529),81948844,349361949,379672695]⟩,⟨[_fqr126,_fqr17,_fqr2,_fqr3,_fqr4,_fqr5,_fqr14,_fqr7,_fqr10,_fqr155,_fqr11,_fqr140,_fqr161,_fqr165,_fqr166,_fqr46,_fqr168,_fqr169],[6,142239168,1671348762,556489827,138638451,480,120,229123320,624840438,1391919450,415914750,(-45447396),27316266,(-54633058),163897688,2223746256,147597144,136581330]⟩,⟨[_fqr126,_fqr114,_fqr2,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr11,_fqr140,_fqr159,_fqr161,_fqr145,_fqr165,_fqr166,_fqr77,_fqr79,_fqr167],[3,624840141,488110482,138638211,138638451,60,114561660,312420219,207957375,(-22723698),73798572,13658133,521761932,(-27316529),81948844,557319324,1320800163,379672695]⟩,⟨[_fqr126,_fqr114,_fqr2,_fqr55,_fqr128,_fqr14,_fqr7,_fqr8,_fqr11,_fqr140,_fqr161,_fqr165,_fqr166,_fqr77,_fqr79,_fqr78,_fqr168,_fqr169],[3,624840141,1531634346,138638211,138638451,60,114561660,312420219,207957375,(-22723698),13658133,(-27316529),81948844,557319324,1320800163,1043523864,73798572,68290665]⟩,⟨[_fqr126,_fqr114,_fqr2,_fqr5,_fqr14,_fqr7,_fqr10,_fqr20,_fqr155,_fqr11,_fqr27,_fqr129,_fqr140,_fqr141,_fqr156,_fqr159,_fqr161,_fqr145,_fqr170],[7,264602298,1717371777,560,140,267310540,728980511,143515998,1193358031,341717877,143515998,318689371,(-700001400),323489719,578447879,172196668,31868977,331541553,254952537]⟩]
private theorem _fqk17:FQ.allOk 18 _fqc17=true:=by decide +kernel
end _FQCerts


set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payFreshF69:Rules53 .f 16 ⟨649183233,649183153,-370624376,100000200,340266722,-208280097,-38638251,69319125,81948844,50,38187220,-34498177,-234979369,20,24599524,0,4552711⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 re ut yn ezr t0 l0 y0)
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pos av ur yn erz t0 y0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 2 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit h.pay.pos h.pay.pole.1 re ut ay ezr t0 y0 d0x0 d1x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ay erz t0 y0 d1x0 d1x2 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut erz t0 y0 d1x0 d1x3 d2x0)
    ·rcases step53 b (0) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit h.pay.pole.1 ut yn ezr t0 y0 d0x0 d1x3 d2x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 6 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.pay.pos ut ay ez t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 7 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit h.pay.pos ut ez t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ay ezr t0 y0 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 9 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit h.pay.pos h.pay.pole.1 h.oddLimit ut ezr t0 y0 d1x3 d2x0 d3x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos ut ay ez erz t0 y0 d1x0 d1x2 d1x3)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 11 ζ h.q.hc h.q.hL h.q.hr h.cz re ut ay t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0 d6x0)
         ·rcases step53 k (3) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 12 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz ut ay ez t0 y0 d1x0 d1x3 d3x0 d4x0 d5x0 d7x0)
          ·rcases step53 w (0) with d8x0|d8x0
           ·rcases step53 k (4) with d9x0|d9x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 13 ζ h.q.hc h.q.hL h.q.hr h.cz h.pay.pos ut yn ez y0 d1x0 d3x0 d5x0 d6x0 d8x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz ut ay ez y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0 d9x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 15 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz ut ay ez y0 d1x0 d1x3 d3x0 d4x0 d5x0 d7x0 d8x0)
        ·rcases step53 k (3) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 16 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz ut ay ez t0 y0 d1x0 d1x3 d3x0 d4x0 d6x0)
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases step53 k (4) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 17 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut yn ezr y0 d5x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 18 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz ut ay ez y0 d1x0 d1x3 d2x0 d3x0 d4x0 d8x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 19 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ay ezr y0 d1x0 d1x3 d4x0 d6x0 d7x0)
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases step53 k (4) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 20 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit ut ezr t0 y0 d4x0 d5x0 d6x0)
         ·rcases step53 r (0) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (1) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 d2x0 d6x0 d7x0 d8x0)
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr ya d0x0 d4x0 d5x0 d8x0)
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 21 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d1x3 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0)
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 0 h.q.hv.1 ya ez d0x0 d4x0 d5x0 d6x0 d8x0)
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·rcases step53 k (3) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos ut erz y0 d1x0 d4x0 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 23 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit ut ez erz y0 d1x0 d1x3 d4x0 d5x0 d6x0 d7x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pos ut ay hz.hw y0 d1x0 d1x3 d3x0 d6x0)
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 1 h.q.he.1 h.q.hv.2 t0 d0x0 d1x2 d3x0 vr vw)
     ·rcases step53 a (0) with d3x0|d3x0
      ·rcases step53 k (5) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut yn ezr t0 y0 d1x0 d1x3 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 26 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 re un av yn y0 d0x0 d1x3 d3x0 d4x0)
      ·rcases step53 b (0) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 0 h.q.he.1 h.q.hr t0 d0x0 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 27 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.pay.pos ut ay ez y0 d0x0 d1x0 d1x3 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 28 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ay ezr y0 d0x0 d1x3 d2x0 d4x0)
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 a (1) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 29 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz re ut yn ezr t0 y0 d1x0 d1x3 d2x0 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 ay d3x0 d5x0)
        ·rcases step53 k (4) with d6x0|d6x0
         ·rcases step53 r (0) with d7x0|d7x0
          ·rcases step53 k (3) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 30 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos h.oddLimit re ut hz.hw y0 d1x0 d4x0 d5x0 d7x0 d8x0)
           ·rcases step53 w (0) with d9x0|d9x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 31 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos h.oddLimit re ut y0 d1x0 d4x0 d5x0 d6x0 d7x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz re ut ar y0 d1x0 d1x3 d5x0 d7x0 d8x0 d9x0)
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 1 h.q.hv.1 ez erz t0 d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 1 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit h.pay.pos ut ay t0 y0 d1x0 d1x3 d4x0 d6x0 d8x0)
         ·rcases step53 a (2) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 2 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos h.oddLimit ut ez y0 d1x0 d1x3 d2x0 d4x0 d5x0 d6x0 d7x0)
          ·rcases step53 b (0) with d8x0|d8x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 3 ζ h.q.hc h.q.hL h.cz h.limit h.pay.pos ut ay erz y0 d0x0 d1x0 d1x3 d4x0 d6x0 d8x0 d9x0)
            ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 4 ζ h.q.hc h.q.hL h.cz h.limit h.pay.pos ut ez y0 d1x0 d1x3 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 5 ζ h.q.hc h.q.hL h.bi h.cz h.limit h.pay.pos ut ez y0 d1x0 d1x3 d4x0 d5x0 d6x0 d7x0 d8x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d3x0 d4x1)
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 2 h.q.he.1 h.q.hr h.q.ha t0 d0x0 d2x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 6 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.pay.pos ut ay ez y0 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ut ay ezr y0 d0x0 d1x3 d2x0 d3x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.pos av ur yn erz t0 y0 d0x1)
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos av yn ezr erz az t0 y0 d0x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit re ut ay ez t0 y0 d0x0 d1x0 d1x1)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ay erz t0 y0 d1x0 d1x2 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut erz hz.hw t0 y0 d1x0 d1x3 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 11 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz ut ay ez ezr t0 y0 d0x0 d1x0 d1x3 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 12 ζ h.q.hc h.q.hL h.q.he.1 h.bi h.cz h.limit h.pay.pos h.pay.pole.1 h.oddLimit ut ezr t0 y0 d0x0 d1x3 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos ut ay ez erz t0 y0 d1x0 d1x2 d1x3)
    ·rcases step53 k (3) with d2x0|d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ay ez ezr t0 y0 d1x0 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos h.oddLimit ut erz t0 y0 d1x0 d2x0 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 15 ζ h.q.hc h.q.hL h.q.he.1 h.cz ut yn ay erz t0 y0 d0x0 d1x0 d1x3 d2x0 d5x0 d6x0)
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases step53 k (4) with d8x0|d8x0
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 16 ζ h.q.hc h.q.hL h.q.hr h.cz h.pay.pos h.pay.pole.1 re ut yn ezr y0 d5x0 d6x0 d7x0 d8x0)
           ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 17 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz ut ay ez y0 d1x0 d1x3 d3x0 d4x0 d5x0 d6x0 d8x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 18 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz ut ay ez y0 d1x0 d1x3 d2x0 d3x0 d5x0 d6x0 d7x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·rcases step53 k (4) with d7x0|d7x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 19 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 re ut yn ezr y0 d5x0 d6x0 d7x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ay ez ezr y0 d1x0 d1x3 d3x0 d4x0 d7x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz ut ay ez ezr y0 d1x0 d1x3 d2x0 d3x0 d6x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz ut yn ez t0 y0 d0x0 d1x0 d4x0)
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 23 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos h.oddLimit re ut ya t0 y0 d0x0 d1x0 d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 24 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz re ut y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0 d6x0)
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 ya d3x0 d5x1)
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 25 ζ h.q.hc h.q.hL h.q.he.1 h.cz ut ay erz t0 y0 d0x0 d1x0 d1x3 d2x0 d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 26 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.limit h.pay.pos ut ez y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 27 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut ez y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0)
    ·rcases step53 b (0) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 28 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.limit ut ay ezr erz t0 y0 d0x0 d1x0 d1x3 d2x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 29 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.pay.pos ut ay ez t0 y0 d1x0 d1x3 d2x0 d3x0 d4x0)
       ·rcases step53 k (3) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz h.pay.pos ut ez erz y0 d1x0 d2x0 d3x0 d4x0 d5x0)
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk13 31 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.pay.pos ut ya ez y0 d0x0 d1x0 d2x0 d3x0 d4x0 d6x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 0 ζ h.q.hc h.q.hL h.q.hv.2 h.cz h.limit h.pay.pos ut ez y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0 d6x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 1 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 re ut ay ezr t0 y0 d1x3 d2x0 d3x0)
      ·rcases step53 k (3) with d4x0|d4x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos h.oddLimit ut erz t0 y0 d1x0 d3x0 d4x0)
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 3 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos h.pay.pole.1 h.oddLimit re ut ya ezr y0 d0x0 d2x0 d3x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 4 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut ez y0 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0)
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with d2x0|d2x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 3 h.q.hv.1 ez kwz tf d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 yn kwz y0 d0x0 d1x0 d2x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk ay kwz tf y0 d0x0 d1x1 d1x2)
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn kz kwz tf y0 d0x0 d0x5 ve)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av yn cm hg z0x1 d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv av yn ay cm hg z0x0 z0x1 d1x0)
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av yn cm hg z0x0 z0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv av yn ay cm hg z0x0 z0x1 d1x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv av yn ay cm gr her z0x0 z0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos ut av yn hg hk hs hL wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv av yn ay hg hk hs hL wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos ut av yn hg hk hs wax0 wax1 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv av yn ay hg hk hs wax0 wax1 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos ut av yn hg hk hs wax0 wax1 wax3 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 5 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos ut uv av ay hg ie hk hs wax0 wax1 wax3 d0x0 d1x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv av ay ie hk hs g0x0 wax1 wax3 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 5 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk ue yn hk hs rv g0x0 wax0 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos re ut av yn cm hk hs lmu g0x0 y d0x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 g0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 7 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut av ue yn ay hk hs rv lmu g0x0 y d0x0 d1x1)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 8 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um ut av ay hk hs lmu y d0x0 d1x0 d1x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 9 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.cz h.pay.pos ut ue yn hk y d1x0 d1x1 d2x0 d3x0 d3x1)
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hk lmu y d0x0 d1x0 d1x1 d2x0 d2x5 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hk y d1x0 d1x1 d2x0 d2x5 vr d3x0 d3x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 12 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut av ue yn ay cm hk hs rv lmu y d0x0 d1x1)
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av yn hg la hw high.eq wax0 wax1 wax2)
   ·rcases step53 r (14) with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av yn hg la high.eq wax0 wax1 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay high.eq g0x0 wax0 wax1 d0x0 d1x0 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 yn hg high.eq wax0 wax1 d1x0 d2x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax1 d1x1 d1x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av yn hg la high.eq wax0 wax1 wax3)
   ·rcases step53 r (11) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 3 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d0x0 d1x0)
     ·rcases step53 r (10) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (21) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax2 d1x0 d2x0 d3x0 d4x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 4 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d0x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 5 h.q.hv.1 h.q.hv.2 hg ie lm d0x0 d3x2)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 h.q.he.2 d0x0 d3x0)
       ·rcases step53 w (21) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 13 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay high.eq g0x0 wax0 wax2 d2x0 d3x0 d4x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ay hg high.eq wax0 wax2 d2x1 d2x2)
     ·rcases step53 r (12) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk4 0 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 yn high.eq g0x0 wax0 wax2 d1x0 d1x1 d1x5 d2x0)
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos av yn ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x1)
     ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d2x0)
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 18 ζ h.q.hc h.q.hv.1 h.bi h.cz ut yn ie high.eq high.w2 g0x0 wax0 wax1 wax2 d1x0 d1x3 d2x0 d3x0)
       ·rcases step53 b (0) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 19 ζ h.q.hc h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x2 d1x3 d4x0 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 20 ζ h.q.hc h.cz h.pay.pos ut yn ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 21 ζ h.q.hc h.bi h.cz h.pay.pos ut yn ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d2x0 d4x0)
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 22 ζ h.q.hc h.q.he.2 h.cz ut yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x3 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 23 ζ h.q.hc h.q.hi h.cz h.pay.pos ut ay high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d2x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 h.q.he.2 d0x0 d1x1 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f4 _fqk3 0 h.q.he.2 h.bi d0x0 d1x1 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 24 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 24 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x3)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 25 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 26 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pos h.pay.floor av yn ay ie lm high.eq g0x0 wax0 y7 d0x0 d1x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 27 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut yn high.eq high.w2 g0x0 wax0 y7 d1x0 d1x1 d1x2 d1x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 28 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.floor ut ay high.eq high.w5 g0x0 wax0 y7 d0x0 d1x0 d1x1 d1x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 29 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 y7 d1x0 d1x1 d1x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 29 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 y7 d1x0 d1x1 d1x3)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor yn high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x5)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor ut av yn ie lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 0 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av yn lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av yn lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk16 2 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av yn lm la high.eq high.w2 g0x0 g0x1 y)

theorem payF367:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk9 0 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz un ut ue ezr kwz l0 y0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut ur erz hz.hw t0 y0)
  ·have tf:4*(k-r+w)≤ -16:=by omega
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f13 _fqk9 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz ut uk ez kz kwz tf y0)
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av yn ya cm hg z0x0 z0x1 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv cm hg z0x0 z0x1 d0x0)
  ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 1 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv cm ie gr her z0x0 z0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg hs hL wax0 wax1 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk hL wax0 wax1 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg hs wax0 wax1 wax3 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax3 d0x0)
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av hg hs wax0 wax1 wax3 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 2 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz ut uv hg ie hk wax0 wax1 wax3 d0x0 d1x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv ie hk g0x0 wax1 wax3 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 3 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz un ut ue hk rv g0x0 wax0 wax2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk14 12 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut ue cm hs lmu g0x0 y d0x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 g0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ue hk rv lmu g0x0 y d0x0 d1x1)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 4 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz um ut hk lmu y d0x0 d1x0 d1x1 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 5 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hk y d1x0 d1x1 d2x0 d3x0 d3x1)
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hk lmu y d0x0 d1x0 d1x1 d2x0 d2x5 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hk y d1x0 d1x1 d2x0 d2x5 vr d3x0 d3x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut ue cm hk rv lmu y d0x0 d1x1)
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
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz un ut av hg la hw high.eq wax0 wax1 wax2)
   ·rcases step53 r (14) with d0x0|d0x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 10 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz un ut av hg ie la high.eq wax0 wax1 d0x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hg la high.eq wax0 wax1 d0x0 d1x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hg high.eq wax0 wax1 d1x1 d1x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av hg la high.eq wax0 wax1 wax3)
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d1x0)
     ·rcases step53 r (10) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (9) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk5 7 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 g0x0 wax0 wax2 d1x0 d2x0 d3x0 d4x0)
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (10) with d3x0|d3x0
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ie g0x0 wax0 wax2 d0x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f14 _fqk10 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hg high.eq wax0 wax2 d2x1 d2x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x0 d1x0 d1x1 d1x5)
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0)
     ·rcases step53 k (13) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk6 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 17 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x2 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0)
     ·rcases step53 k (13) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk7 5 h.q.he.2 lm high.eq g0x0 wax0 d0x0 d1x1 d2x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 19 ζ h.q.hc h.q.he.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 19 ζ h.q.hc h.q.he.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax0 y7)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax1 ge8)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 23 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 24 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk11 25 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have add69:=prices ⟨649183233,649183153,-370624376,100000200,340266722,-208280097,-38638251,69319125,81948844,50,38187220,-34498177,-234979369,20,24599524,0,4552711⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payFreshF69⟩
 norm_num[Line53.total,Line53.offset] at add69
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.cor,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[gate.short41b,gate.cross15,band.cap,band.cc,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,fit.range,fit.volume,fee,mn,row,sig,h0,h4,h5,h6,h7,add69]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
 ·rw[max_eq_right sig] at fee
  constructor
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap]
  ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro h0 h1 h2 h3
   linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap]
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;linarith only[gate.short41b,gate.cross15,band.cap,band.cc,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,fit.range,fit.volume,fee,mn,row,sig,h0,h4,h5,h6,h7,add69]
   ·linarith only[sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
