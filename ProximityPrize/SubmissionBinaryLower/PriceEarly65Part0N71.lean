import ProximityPrize.SubmissionBinaryLower.PriceJointAt16x70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_3_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_5_01
import ProximityPrize.SubmissionBinaryLower.ScoreEarly60
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 5000003000 (.sub (.v 0) (.v 1))) (.mul 4415238867 (.v 1))) (.mul (-4173774655) (.v 2))) (.mul 1772579655 (.v 3))) (.mul 1676839366 (.sub (.v 4) (.v 5)))) (.mul (-3449403021) (.v 6))) (.mul (-502399959) (.sub (.v 7) (.v 5)))) (.mul 657929541 (.v 8))) (.mul 587221704 (.v 9))) (.mul 339949090 (.v 10))) (.mul 137976121 (.v 11))) (.mul 8603078 (.v 12))) (.mul 15331994 (.v 13))) (.mul 56658165 (.v 14))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr8:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def _fqr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def _fqr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def _fqr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def _fqr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def _fqr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def _fqr16:FQ.R:=.le (.k 16) (.v 10)
private noncomputable def _fqr17:FQ.R:=.le (.mul (-6) (.k 16)) (.v 14)
private noncomputable def _fqr18:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 2)) (.k 0)
private noncomputable def _fqr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 16)
private noncomputable def _fqr20:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 16))
private noncomputable def _fqr22:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 16))
private noncomputable def _fqr23:FQ.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def _fqr24:FQ.R:=.le (.mul (-2) (.k 16)) (.v 12)
private noncomputable def _fqr25:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def _fqr26:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def _fqr27:FQ.R:=.le (.mul (-4) (.k 16)) (.v 13)
private noncomputable def _fqr28:FQ.R:=.le (.mul (-4) (.k 16)) (.v 14)
private noncomputable def _fqr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 16))
private noncomputable def _fqr30:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def _fqr31:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr32:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def _fqr33:FQ.R:=.le (.mul (-8) (.k 16)) (.v 13)
private noncomputable def _fqr34:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr35:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr36:FQ.R:=.le (.mul (-12) (.k 16)) (.v 13)
private noncomputable def _fqr37:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 16))
private noncomputable def _fqr38:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def _fqr39:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def _fqr40:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 16))
private noncomputable def _fqr41:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul 2 (.k 1))
private noncomputable def _fqr42:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr43:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def _fqr44:FQ.R:=.le (.sub (.v 0) (.mul 2 (.v 1))) (.mul 4 (.k 0))
private noncomputable def _fqr45:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr46:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr47:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def _fqr48:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def _fqr49:FQ.R:=.le (.neg (.k 16)) (.v 12)
private noncomputable def _fqr50:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr52:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul 2 (.v 5)))
private noncomputable def _fqr53:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def _fqr54:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def _fqr55:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr56:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def _fqr57:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def _fqr58:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr59:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr60:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr61:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def _fqr62:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr63:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def _fqr64:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def _fqr65:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def _fqr66:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def _fqr67:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr68:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr69:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr70:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr71:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def _fqr72:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def _fqr73:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def _fqr74:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def _fqr75:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def _fqr76:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def _fqr77:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def _fqr78:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def _fqr79:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr80:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 5000003000 (.sub (.v 0) (.v 1))) (.mul 4415238867 (.v 1))) (.mul (-4173774655) (.v 2))) (.mul 1772579655 (.v 3))) (.mul 1676839366 (.sub (.v 4) (.v 5)))) (.mul (-3449403021) (.v 6))) (.mul (-502399959) (.sub (.v 7) (.v 5)))) (.mul 657929541 (.v 8))) (.mul 2483575175 (.v 6))) (.mul 587221704 (.v 9))) (.mul (-1565568141) (.v 10))) (.mul 339949090 (.v 11))) (.mul 137976121 (.v 12))) (.mul 8603078 (.v 13))) (.mul 15331994 (.v 14))) (.mul 56658165 (.v 15))) (.k 0)
private noncomputable def _fqr81:FQ.R:=.le (.mul (-2) (.k 16)) (.v 13)
private noncomputable def _fqr82:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr83:FQ.R:=.le (.sub (.v 10) (.k 16)) (.v 8)
private noncomputable def _fqr84:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr85:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr86:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def _fqr87:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr88:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr89:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr90:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr91:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def _fqr92:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def _fqr93:FQ.R:=.le (.mul (-12) (.k 16)) (.v 14)
private noncomputable def _fqr94:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr95:FQ.R:=.le (.v 7) (.k 14)
private noncomputable def _fqr96:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def _fqr97:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 7)
private noncomputable def _fqr98:FQ.R:=.eq (.v 10) (.k 16)
private noncomputable def _fqr99:FQ.R:=.eq (.v 10) (.mul 2 (.k 16))
private noncomputable def _fqr100:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def _fqr101:FQ.R:=.eq (.v 10) (.mul 3 (.k 16))
private noncomputable def _fqr102:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 8))
private noncomputable def _fqr103:FQ.R:=.le (.mul 4 (.k 16)) (.v 10)
private noncomputable def _fqr104:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)
private noncomputable def _fqr105:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def _fqr106:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def _fqr107:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def _fqr108:FQ.R:=.le (.mul 2 (.k 16)) (.v 10)
private noncomputable def _fqr109:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 16)
private noncomputable def _fqr110:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr111:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 14)
private noncomputable def _fqr112:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr113:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr114:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr115:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr116:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr117:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr118:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr119:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def _fqr120:FQ.R:=.le (.mul (-5) (.k 16)) (.v 14)
private noncomputable def _fqr121:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr122:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def _fqr123:FQ.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def _fqr124:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def _fqr125:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def _fqr126:FQ.R:=.le (.k 16) (.v 13)
private noncomputable def _fqr127:FQ.R:=.le (.mul 3 (.k 16)) (.v 15)
private noncomputable def _fqr128:FQ.R:=.le (.mul 4 (.k 16)) (.v 12)
private noncomputable def _fqr129:FQ.R:=.le (.mul 3 (.k 16)) (.v 13)
private noncomputable def _fqr130:FQ.R:=.le (.mul 15 (.k 16)) (.v 15)
private noncomputable def _fqr131:FQ.R:=.le (.v 16) (.k 16)
private noncomputable def _fqr132:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr133:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def _fqr134:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def _fqr135:FQ.R:=.le (.v 16) (.mul 2 (.k 16))
private noncomputable def _fqr136:FQ.R:=.le (.mul 9 (.k 16)) (.v 14)
private noncomputable def _fqr137:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def _fqr138:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 12)
private noncomputable def _fqr139:FQ.R:=.le (.v 18) (.mul 3 (.k 16))
private noncomputable def _fqr140:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def _fqr141:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr142:FQ.R:=.le (.v 16) (.mul 3 (.k 16))
private noncomputable def _fqr143:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def _fqr144:FQ.R:=.le (.v 7) (.k 5)
private noncomputable def _fqr145:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr146:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr147:FQ.R:=.le (.mul 3 (.v 3)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 2))) (.mul 4 (.v 1)))
private noncomputable def _fqr148:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 3))
private noncomputable def _fqr149:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 3)
private noncomputable def _fqr150:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr151:FQ.R:=.le (.v 7) (.k 4)
private noncomputable def _fqr152:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr153:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def _fqr154:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def _fqr155:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr156:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 7)
private noncomputable def _fqr157:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr158:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 16))) (.v 13)
private noncomputable def _fqr159:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr160:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr161:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr162:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr163:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 10))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr164:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr165:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr166:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 12)
private noncomputable def _fqr167:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 16))) (.v 13)
private noncomputable def _fqr168:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr169:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr170:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 16))
private noncomputable def _fqr171:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def _fqr172:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def _fqr173:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr174:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr175:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr176:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr177:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def _fqr178:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr179:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def _fqr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 16))
private noncomputable def _fqr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 0 (.k 16))
private noncomputable def _fqr183:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 1 (.k 16))
private noncomputable def _fqr184:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr185:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr186:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def _fqr187:FQ.R:=.le (.mul (-9) (.k 16)) (.v 14)
private noncomputable def _fqr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))
private noncomputable def _fqr189:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 16))
private noncomputable def _fqr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 16))
private noncomputable def _fqr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 16))
private noncomputable def _fqr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def _fqr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def _fqr194:FQ.R:=.le (.mul (-3) (.k 16)) (.v 14)
private noncomputable def _fqr195:FQ.R:=.le (.k 16) (.v 4)
private noncomputable def _fqr196:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 5)) (.v 6)) (.mul 3 (.v 7))) (.mul 4 (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def _fqr197:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 2)) (.v 8))
private noncomputable def _fqr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul 5 (.k 16))
private noncomputable def _fqr199:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul 2 (.k 5))
private noncomputable def _fqr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def _fqr201:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def _fqr202:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 2)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr203:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul 5 (.k 16))
private noncomputable def _fqr204:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 5)
private noncomputable def _fqr205:FQ.R:=.le (.v 3) (.k 9)
private noncomputable def _fqr206:FQ.R:=.le (.mul 0 (.k 16)) (.v 14)
private noncomputable def _fqr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def _fqr208:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def _fqr209:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def _fqr210:FQ.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def _fqr211:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr212:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def _fqr213:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def _fqr214:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def _fqr215:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def _fqr216:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def _fqr217:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 2))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr218:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def _fqr219:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def _fqr220:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 8))
private noncomputable def _fqr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 5 (.k 16))
private noncomputable def _fqr222:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def _fqr223:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def _fqr224:FQ.R:=.le (.v 8) (.k 12)
private noncomputable def _fqr225:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def _fqr226:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr227:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr228:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr229:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def _fqr230:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def _fqr231:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr232:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr233:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr234:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def _fqr235:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr236:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr237:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def _fqr238:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def _fqr239:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr240:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr241:FQ.R:=.eq (.v 2) (.k 16)
private noncomputable def _fqr242:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def _fqr243:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr244:FQ.R:=.le (.v 6) (.k 13)
private noncomputable def _fqr245:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr246:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr247:FQ.R:=.le (.mul (-8) (.k 16)) (.v 14)
private noncomputable def _fqr248:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr249:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr250:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr42,_fqr57],[1,1]⟩,⟨[_fqr105,_fqr106],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr42,_fqr43,_fqr44],[1,2,1]⟩,⟨[_fqr71,_fqr72,_fqr73],[1,1,1]⟩,⟨[_fqr215,_fqr42,_fqr216],[1,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr18,_fqr19],[4,(-1)]⟩,⟨[_fqr18,_fqr20],[4,1]⟩,⟨[_fqr18,_fqr21],[(-4),1]⟩,⟨[_fqr18,_fqr22],[(-4),1]⟩,⟨[_fqr19,_fqr18],[(-1),4]⟩,⟨[_fqr19,_fqr20],[1,1]⟩,⟨[_fqr19,_fqr21],[(-1),1]⟩,⟨[_fqr19,_fqr22],[(-1),1]⟩,⟨[_fqr29,_fqr18],[(-1),4]⟩,⟨[_fqr29,_fqr19],[(-1),1]⟩,⟨[_fqr29,_fqr21],[(-1),1]⟩,⟨[_fqr29,_fqr22],[(-1),1]⟩,⟨[_fqr34,_fqr18],[1,4]⟩,⟨[_fqr34,_fqr19],[1,1]⟩,⟨[_fqr34,_fqr21],[1,1]⟩,⟨[_fqr34,_fqr22],[1,1]⟩,⟨[_fqr37,_fqr18],[1,(-4)]⟩,⟨[_fqr37,_fqr19],[1,(-1)]⟩,⟨[_fqr37,_fqr20],[1,1]⟩,⟨[_fqr92,_fqr29],[1,(-1)]⟩,⟨[_fqr92,_fqr34],[1,1]⟩,⟨[_fqr19,_fqr92],[(-1),1]⟩,⟨[_fqr19,_fqr29],[1,(-1)]⟩,⟨[_fqr19,_fqr34],[1,1]⟩,⟨[_fqr20,_fqr92],[1,1]⟩,⟨[_fqr20,_fqr109],[1,1]⟩,⟨[_fqr114,_fqr92],[1,1]⟩,⟨[_fqr114,_fqr109],[1,1]⟩,⟨[_fqr114,_fqr29],[1,1]⟩,⟨[_fqr116,_fqr92],[1,1]⟩,⟨[_fqr116,_fqr109],[1,1]⟩,⟨[_fqr116,_fqr29],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr29,_fqr182],[(-1),1]⟩,⟨[_fqr29,_fqr183],[(-1),1]⟩,⟨[_fqr29,_fqr188],[1,(-1)]⟩,⟨[_fqr29,_fqr189],[1,(-1)]⟩,⟨[_fqr29,_fqr190],[1,(-1)]⟩,⟨[_fqr29,_fqr191],[1,(-1)]⟩,⟨[_fqr29,_fqr116],[1,1]⟩,⟨[_fqr188,_fqr182],[(-1),1]⟩,⟨[_fqr188,_fqr183],[(-1),1]⟩,⟨[_fqr188,_fqr29],[(-1),1]⟩,⟨[_fqr188,_fqr189],[1,(-1)]⟩,⟨[_fqr188,_fqr190],[1,(-1)]⟩,⟨[_fqr188,_fqr191],[1,(-1)]⟩,⟨[_fqr188,_fqr116],[1,1]⟩,⟨[_fqr189,_fqr182],[(-1),1]⟩,⟨[_fqr189,_fqr183],[(-1),1]⟩,⟨[_fqr189,_fqr29],[(-1),1]⟩,⟨[_fqr189,_fqr188],[(-1),1]⟩,⟨[_fqr189,_fqr190],[1,(-1)]⟩,⟨[_fqr189,_fqr191],[1,(-1)]⟩,⟨[_fqr189,_fqr116],[1,1]⟩,⟨[_fqr190,_fqr182],[(-1),1]⟩,⟨[_fqr190,_fqr183],[(-1),1]⟩,⟨[_fqr190,_fqr29],[(-1),1]⟩,⟨[_fqr190,_fqr188],[(-1),1]⟩,⟨[_fqr190,_fqr189],[(-1),1]⟩,⟨[_fqr190,_fqr191],[1,(-1)]⟩,⟨[_fqr190,_fqr116],[1,1]⟩,⟨[_fqr191,_fqr182],[(-1),1]⟩,⟨[_fqr191,_fqr183],[(-1),1]⟩,⟨[_fqr191,_fqr29],[(-1),1]⟩,⟨[_fqr191,_fqr188],[(-1),1]⟩]
private theorem _fqk3:FQ.allOk 3 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr191,_fqr189],[(-1),1]⟩,⟨[_fqr191,_fqr190],[(-1),1]⟩,⟨[_fqr191,_fqr116],[1,1]⟩,⟨[_fqr116,_fqr182],[1,1]⟩,⟨[_fqr116,_fqr183],[1,1]⟩,⟨[_fqr116,_fqr188],[1,1]⟩,⟨[_fqr116,_fqr189],[1,1]⟩,⟨[_fqr116,_fqr190],[1,1]⟩,⟨[_fqr116,_fqr191],[1,1]⟩,⟨[_fqr248,_fqr182],[1,1]⟩,⟨[_fqr248,_fqr183],[1,1]⟩,⟨[_fqr248,_fqr29],[1,1]⟩,⟨[_fqr248,_fqr188],[1,1]⟩,⟨[_fqr248,_fqr189],[1,1]⟩,⟨[_fqr248,_fqr190],[1,1]⟩,⟨[_fqr248,_fqr191],[1,1]⟩]
private theorem _fqk4:FQ.allOk 3 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr145,_fqr46,_fqr146,_fqr147,_fqr148,_fqr149],[2,7,3,1,2,3]⟩]
private theorem _fqk5:FQ.allOk 5 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr38,_fqr39,_fqr40,_fqr41],[4,4,4,1,4]⟩,⟨[_fqr2,_fqr174,_fqr3,_fqr202,_fqr203,_fqr204,_fqr205],[28,12,4,4,(-1),4,12]⟩]
private theorem _fqk6:FQ.allOk 6 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr174,_fqr3,_fqr230,_fqr231,_fqr232,_fqr233,_fqr234],[3,3,5,6,1,(-1),1,9]⟩]
private theorem _fqk7:FQ.allOk 7 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr2,_fqr174,_fqr3,_fqr175,_fqr176,_fqr177,_fqr178,_fqr179,_fqr180],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr174,_fqr3,_fqr175,_fqr176,_fqr177,_fqr178,_fqr179,_fqr181],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr174,_fqr3,_fqr175,_fqr176,_fqr177,_fqr179,_fqr200,_fqr201],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[_fqr145,_fqr239,_fqr240,_fqr241,_fqr242,_fqr60,_fqr243,_fqr244],[14,4,12,8,(-3),6,6,12]⟩]
private theorem _fqk8:FQ.allOk 8 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr145,_fqr46,_fqr3,_fqr175,_fqr195,_fqr196,_fqr197,_fqr198,_fqr199,_fqr60],[8,8,4,4,12,2,(-6),1,10,8]⟩,⟨[_fqr2,_fqr46,_fqr217,_fqr218,_fqr219,_fqr220,_fqr221,_fqr222,_fqr223,_fqr224],[14,2,2,12,6,(-6),1,6,6,16]⟩]
private theorem _fqk9:FQ.allOk 9 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[1,657929541,2140267253,2725063387,584756133,8000,339949090,2348898815,587221704,1174447407,2274955614,(-1772563655),137976121,8603078,15331994,56658165]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[1,657929541,2140267253,2725063387,584756133,8000,2348898815,587221704,1174447407,2274955614,(-1772563655),137976121,8603078,15331994,339949090,56658165]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr3,_fqr4,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr27,_fqr28],[4,2631718164,551904484,34412312,64000,8561037012,10900253548,2339056532,1359796360,9395531260,2348886816,4697757628,9099918456,(-1772579655),61327976,226632660]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr3,_fqr4,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr27,_fqr16,_fqr17],[4,2631718164,551904484,34412312,64000,8561037012,10900253548,2339056532,9395531260,2348886816,4697757628,9099918456,(-1772579655),61327976,1359796360,226632660]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr2,_fqr3,_fqr30,_fqr4,_fqr6,_fqr31,_fqr7,_fqr8,_fqr10,_fqr32,_fqr33,_fqr17],[4,2631718164,551904484,34412312,8561037012,1504738292,64000,2339056532,1359796360,4697693628,16004,2348886816,9099918456,(-1772579655),61327976,226632660]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr2,_fqr3,_fqr30,_fqr4,_fqr6,_fqr31,_fqr7,_fqr8,_fqr10,_fqr35,_fqr36,_fqr17],[4,2631718164,551904484,34412312,8561037012,1504738292,64000,2339056532,1359796360,4697693628,16004,2348886816,9099918456,1772579655,61327976,226632660]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr45,_fqr2,_fqr46,_fqr5,_fqr6,_fqr7,_fqr47,_fqr48,_fqr49,_fqr28,_fqr50,_fqr51,_fqr52],[4,2631718164,551904484,6066548304,10900093544,694249620,3033306152,1359796360,16004,61327976,(-439910507),34412312,226632660,7731063780,4561874012,2348886816]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr45,_fqr2,_fqr4,_fqr6,_fqr53,_fqr54,_fqr47,_fqr49,_fqr28,_fqr50,_fqr55,_fqr51,_fqr56],[4,2631718164,551904484,9099854456,8561037012,2339056532,1359796360,9099918456,318416031,61327976,34412312,226632660,4697757628,2348886816,16695098620,4402160828]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr2,_fqr58,_fqr4,_fqr6,_fqr59,_fqr8,_fqr47,_fqr48,_fqr49,_fqr28,_fqr50,_fqr51,_fqr60],[4,2631718164,551904484,17660891468,64000,2339056532,1359796360,8002,2348878814,61327976,(-1956547583),34412312,226632660,13797612084,16695098620,9099854456]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr2,_fqr4,_fqr6,_fqr59,_fqr66,_fqr54,_fqr47,_fqr49,_fqr28,_fqr50,_fqr67,_fqr68,_fqr69],[4,2631718164,551904484,8561037012,2339056532,1359796360,2348886816,9099918456,318416031,61327976,34412312,226632660,4697757628,(-1504738292),4697757628,9099854456]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr2,_fqr4,_fqr6,_fqr59,_fqr8,_fqr70,_fqr47,_fqr48,_fqr49,_fqr28,_fqr50,_fqr60,_fqr51],[4,2631718164,551904484,17660891468,2339056532,1359796360,8002,2348878814,64000,61327976,(-1956547583),34412312,226632660,13797612084,9099918456,16695098620]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr3,_fqr46,_fqr5,_fqr6,_fqr59,_fqr8,_fqr62,_fqr54,_fqr47,_fqr49,_fqr28,_fqr65,_fqr74],[6,3947577246,827856726,63249018364,13390227244,16898812042,2039694540,12003,3523318221,20696418126,2239283157,91991964,51618468,339948990,23945448484,13101109958]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr46,_fqr4,_fqr5,_fqr6,_fqr59,_fqr8,_fqr62,_fqr54,_fqr47,_fqr49,_fqr28,_fqr65,_fqr75],[2,1315859082,275952242,15004912142,15812254591,362185817,679898180,4001,1174439407,6898806042,746427719,30663988,17206156,113316330,2711064631,6174466408]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr45,_fqr2,_fqr3,_fqr4,_fqr7,_fqr8,_fqr66,_fqr70,_fqr54,_fqr47,_fqr16,_fqr17],[2,1315859082,275952242,17206156,6898806042,1931639692,752369146,1169528266,8002,1174443408,4549959228,2348878814,746427719,30663988,679898180,113316330]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr45,_fqr2,_fqr3,_fqr4,_fqr6,_fqr7,_fqr8,_fqr66,_fqr70,_fqr47,_fqr78,_fqr79],[2,1315859082,275952242,17206156,6898806042,1931639692,752369146,1169528266,679898180,8002,1174443408,4549959228,2348878814,30663988,746427719,113316330]⟩]
private theorem _fqk10:FQ.allOk 15 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr23,_fqr45,_fqr2,_fqr46,_fqr5,_fqr6,_fqr59,_fqr8,_fqr62,_fqr54,_fqr47,_fqr49,_fqr28,_fqr76,_fqr77],[4,2631718164,551904484,9235738072,15461967556,694249620,3033306152,1359796360,8002,2348878814,4561874012,3425621383,61327976,34412312,226632660,15462127560,7731063780]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr58,_fqr4,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr16,_fqr84,_fqr85,_fqr86],[1,137976121,8603078,965827846,965819846,1319731521,266348102,318416031,339949090,2900114532,587221704,2900110531,657929541,2078072276,15331994,56658165,1492855438]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr16,_fqr84,_fqr90,_fqr91,_fqr86],[4,551904484,34412312,3863311384,3169029764,694249620,3033306152,1359796360,4561890016,2348886816,4561874012,2631718164,11831573160,61327976,439910507,226632660,7731063780]⟩,⟨[_fqr80,_fqr49,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr16,_fqr26,_fqr93,_fqr14,_fqr91,_fqr86],[4,551904484,3863311384,3169029764,694249620,3033306152,1359796360,4561890016,2348886816,4561874012,2631718164,11831573160,(-255926579),61327976,34412312,226632660,7731063780]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr45,_fqr3,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr96,_fqr26,_fqr93,_fqr14,_fqr91,_fqr97,_fqr98],[12,7895154492,1655713452,10196929900,29914752140,12982842404,20000012000,4079389080,48012,7046660448,1393004252,4682267035,183983928,103236936,679897980,32700280632,18786817692]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr107,_fqr26,_fqr93,_fqr108,_fqr100,_fqr91],[4,551904484,34412312,3863311384,10900093544,694249620,3033306152,1359796360,4561890016,2348886816,4561874012,7731063780,(-255926579),61327976,4100509380,(-2631718164),226632660]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr107,_fqr26,_fqr93,_fqr101,_fqr102,_fqr91],[4,551904484,34412312,3863311384,10900093544,694249620,3033306152,1359796360,4561890016,2348886816,4561874012,7731063780,(-255926579),61327976,(-3223269992),877239388,226632660]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr26,_fqr93,_fqr103,_fqr104,_fqr86,_fqr91],[4,551904484,34412312,3863311384,3169029764,694249620,3033306152,1359796360,4561890016,2348886816,4561874012,(-255926579),61327976,9199854996,2631718164,7731063780,226632660]⟩,⟨[_fqr80,_fqr81,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr16,_fqr110,_fqr111,_fqr13,_fqr91,_fqr86],[4,34412312,3863311384,3169029764,694249620,3033306152,1359796360,4561890016,2348886816,4561874012,2631718164,11831573160,439910507,61327976,551904484,226632660,7731063780]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr107,_fqr96,_fqr113,_fqr111,_fqr35,_fqr91],[4,551904484,34412312,2796108156,17660955468,2339056532,1359796360,16695114624,2348886816,16695098620,2631718164,3630554400,1067203228,9099918456,61327976,1956563583,226632660]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr107,_fqr96,_fqr113,_fqr115,_fqr28,_fqr91],[4,551904484,34412312,2796108156,17660955468,2339056532,1359796360,16695114624,2348886816,16695098620,2631718164,3630554400,1067203228,9099918456,1772579655,61327976,226632660]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr82,_fqr83,_fqr107,_fqr96,_fqr113,_fqr117,_fqr93,_fqr91],[4,551904484,34412312,2796108156,17660955468,2339056532,1359796360,16695114624,2348886816,16695098620,2631718164,3630554400,1067203228,9099918456,1772579655,61327976,226632660]⟩,⟨[_fqr80,_fqr1,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr82,_fqr141,_fqr118,_fqr98,_fqr124,_fqr126,_fqr136,_fqr127,_fqr150,_fqr151],[1,657929541,6898830042,584764133,339949090,1690187481,587221704,1690183480,2483591175,(-1772579655),1565568141,137976121,8603078,15331994,56658165,3449419021,2274979614]⟩,⟨[_fqr80,_fqr1,_fqr3,_fqr5,_fqr12,_fqr7,_fqr8,_fqr141,_fqr118,_fqr152,_fqr98,_fqr124,_fqr126,_fqr136,_fqr127,_fqr150,_fqr153],[2,1315859082,18112746617,1169528266,679898180,8002,1174443408,5625837683,(-12281987233),4039086295,3131136282,275952242,17206156,30663988,113316330,7557493375,11075884455]⟩,⟨[_fqr80,_fqr1,_fqr25,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr118,_fqr98,_fqr124,_fqr126,_fqr136,_fqr127,_fqr150,_fqr51,_fqr154],[1,657929541,208611561,4415238867,584764133,339949090,4001,587221704,502399959,1565568141,137976121,8603078,15331994,56658165,1174439407,4173774655,2274979614]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr155,_fqr46,_fqr5,_fqr12,_fqr59,_fqr118,_fqr98,_fqr124,_fqr126,_fqr136,_fqr127,_fqr156,_fqr67,_fqr68],[2,1315859082,1931655692,348251063,2279890755,3449419021,679898180,1174443408,3353678732,3131136282,275952242,17206156,30663988,113316330,5798297835,(-5798377837),2348878814]⟩,⟨[_fqr80,_fqr1,_fqr2,_fqr159,_fqr46,_fqr5,_fqr12,_fqr31,_fqr7,_fqr8,_fqr118,_fqr160,_fqr98,_fqr128,_fqr129,_fqr136,_fqr130],[2,1315859082,5450046772,158681539,29761732,1199289998,679898180,1931655692,8002,1174443408,(-511853158),1775194659,3131136282,275952242,17206156,30663988,113316330]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr45,_fqr155,_fqr4,_fqr12,_fqr7,_fqr8,_fqr98,_fqr14,_fqr206,_fqr207,_fqr123,_fqr208,_fqr209,_fqr210],[4,2631718164,551904484,3863311384,16695098620,2339056532,1359796360,16004,2348886816,6262272564,34412312,61327976,502399959,226632660,34356054088,4697757628,9099918456]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr25,_fqr2,_fqr46,_fqr5,_fqr12,_fqr98,_fqr207,_fqr14,_fqr206,_fqr123,_fqr211,_fqr51,_fqr55,_fqr68],[4,2631718164,551904484,3867752396,10900093544,694249620,3033306152,1359796360,6262272564,(-255926579),34412312,61327976,226632660,7731063780,4561874012,2348886816,4697757628]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr59,_fqr8,_fqr98,_fqr207,_fqr14,_fqr206,_fqr123,_fqr51,_fqr225],[4,2631718164,551904484,3863311384,10900093544,694249620,3033306152,1359796360,8002,2348878814,6262272564,(-255926579),34412312,61327976,226632660,4561874012,7731063780]⟩]
private theorem _fqk11:FQ.allOk 16 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr23,_fqr3,_fqr58,_fqr5,_fqr6,_fqr59,_fqr8,_fqr61,_fqr62,_fqr47,_fqr49,_fqr28,_fqr50,_fqr63,_fqr64,_fqr65],[2,1315859082,275952242,243658920,10404516368,1169528266,679898180,4001,1174439407,8830445734,3913095166,30663988,17206156,113316330,2985710876,8830445734,8830445734,18193587672]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr83,_fqr16,_fqr88,_fqr84,_fqr85,_fqr89],[4,551904484,34412312,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,2631718164,5646722136,333195871,61327976,226632660,4638638268]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr83,_fqr16,_fqr88,_fqr84,_fqr91,_fqr89],[4,551904484,34412312,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,2631718164,5646722136,333195871,61327976,226632660,4638638268]⟩,⟨[_fqr80,_fqr49,_fqr45,_fqr2,_fqr4,_fqr5,_fqr12,_fqr7,_fqr8,_fqr94,_fqr83,_fqr16,_fqr26,_fqr93,_fqr14,_fqr91,_fqr89,_fqr95],[4,551904484,3863311384,14763532932,890345264,1448711268,1359796360,32700776648,2348886816,10900253548,2631718164,18169952696,(-1048224021),61327976,34412312,226632660,10900253548,15654038200]⟩,⟨[_fqr80,_fqr49,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr26,_fqr93,_fqr14,_fqr91,_fqr89,_fqr99,_fqr100],[4,551904484,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,517179799,61327976,34412312,226632660,4638638268,(-5646722136),(-2631718164)]⟩,⟨[_fqr80,_fqr49,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr26,_fqr93,_fqr14,_fqr91,_fqr89,_fqr101,_fqr102],[4,551904484,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,517179799,61327976,34412312,226632660,4638638268,(-4769482748),877239388]⟩,⟨[_fqr80,_fqr49,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr26,_fqr93,_fqr14,_fqr91,_fqr89,_fqr103,_fqr104],[4,551904484,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,517179799,61327976,34412312,226632660,4638638268,3015003972,2631718164]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr26,_fqr93,_fqr103,_fqr104,_fqr89,_fqr91],[4,551904484,34412312,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,517179799,61327976,3015003972,2631718164,4638638268,226632660]⟩,⟨[_fqr80,_fqr81,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr94,_fqr83,_fqr16,_fqr112,_fqr96,_fqr110,_fqr111,_fqr13,_fqr91,_fqr89],[4,34412312,7726462764,1041310428,1247918604,1359796360,9520908344,2348886816,3173630780,2631718164,2716707160,2132448356,1730863028,266380103,61327976,551904484,226632660,3173630780]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr13,_fqr119,_fqr131,_fqr120,_fqr132,_fqr123],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,1932765945,30663988,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr131,_fqr120,_fqr132,_fqr124,_fqr14,_fqr125],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,30663988,1932765945,275952242,17206156,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr131,_fqr120,_fqr132,_fqr124,_fqr126,_fqr127],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,30663988,1932765945,275952242,17206156,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr131,_fqr120,_fqr132,_fqr128,_fqr129,_fqr130],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,30663988,1932765945,275952242,17206156,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr13,_fqr119,_fqr120,_fqr132,_fqr131,_fqr123],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr135,_fqr124,_fqr14,_fqr133,_fqr132,_fqr125],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,275952242,17206156,30663988,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr135,_fqr124,_fqr133,_fqr132,_fqr126,_fqr127],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,275952242,30663988,1932765945,17206156,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr135,_fqr133,_fqr132,_fqr128,_fqr129,_fqr130],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,30663988,1932765945,275952242,17206156,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr124,_fqr14,_fqr133,_fqr132,_fqr131,_fqr123],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr124,_fqr14,_fqr133,_fqr132,_fqr135,_fqr125],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr124,_fqr126,_fqr136,_fqr132,_fqr131,_fqr123],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr124,_fqr126,_fqr136,_fqr132,_fqr135,_fqr125],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr4,_fqr12,_fqr7,_fqr8,_fqr16,_fqr141,_fqr118,_fqr124,_fqr126,_fqr136,_fqr132,_fqr142,_fqr127,_fqr143,_fqr144],[1,657929541,10279197002,584764133,339949090,4001,587221704,15612458903,4173774655,(-1772579655),137976121,8603078,15331994,4294506761,4294506761,56658165,5139594501,2274979614]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr142,_fqr136,_fqr132,_fqr128,_fqr129,_fqr130],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),1932765945,30663988,1932765945,275952242,17206156,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr128,_fqr129,_fqr136,_fqr132,_fqr131,_fqr123],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr128,_fqr129,_fqr136,_fqr132,_fqr135,_fqr125],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr82,_fqr16,_fqr118,_fqr128,_fqr129,_fqr136,_fqr132,_fqr142,_fqr127],[2,1315859082,1931655692,1584514882,347124810,1516653076,679898180,2280945008,1174443408,2280937006,4599927498,(-511853158),275952242,17206156,30663988,1932765945,1932765945,113316330]⟩,⟨[_fqr80,_fqr1,_fqr81,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr184,_fqr185,_fqr186,_fqr32,_fqr13,_fqr187,_fqr91],[12,7895154492,103236936,14461506604,3525052598,20709465172,4546766464,4079389080,48012,7046660448,11443155808,11589934152,5995359730,(-15114986750),2750611343,1655713452,183983928,679897980]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr81,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr184,_fqr186,_fqr192,_fqr17,_fqr125],[4,2631718164,551904484,34412312,2398143892,1622977012,775326884,6103773760,716207524,1359796360,16004,2348886816,3015003972,3863311384,(-4638638268),517179799,61327976,226632660]⟩,⟨[_fqr80,_fqr1,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr184,_fqr186,_fqr193,_fqr13,_fqr119,_fqr194,_fqr127],[4,2631718164,2398143892,1622977012,775326884,6103773760,716207524,1359796360,16004,2348886816,3015003972,3863311384,(-4638638268),517179799,551904484,34412312,61327976,226632660]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr45,_fqr2,_fqr3,_fqr46,_fqr5,_fqr12,_fqr212,_fqr16,_fqr186,_fqr207,_fqr14,_fqr206,_fqr123,_fqr55,_fqr213],[4,2631718164,551904484,3863311384,6261455276,1622977012,2240462376,4579518908,1359796360,4697757628,3015003972,(-4638638268),517179799,34412312,61327976,226632660,2348886816,4638638268]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr25,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr186,_fqr98,_fqr207,_fqr14,_fqr206,_fqr123,_fqr211,_fqr51,_fqr214],[4,2631718164,551904484,19034283156,17660955468,2339056532,1359796360,16004,2348886816,9099918456,24462109476,(-1772579655),34412312,61327976,226632660,22897594540,16695098620,9099918456]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr2,_fqr46,_fqr5,_fqr12,_fqr59,_fqr8,_fqr186,_fqr98,_fqr207,_fqr14,_fqr206,_fqr123,_fqr211,_fqr51,_fqr226],[28,18422027148,3863331388,76300654808,12595252132,28968647856,9518574520,56014,16442151698,(-11603257188),20629393572,2076266343,240886184,429295832,1586428620,50249694064,12594356104,11603257188]⟩]
private theorem _fqk12:FQ.allOk 17 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr80,_fqr1,_fqr49,_fqr2,_fqr4,_fqr12,_fqr59,_fqr141,_fqr186,_fqr98,_fqr207,_fqr14,_fqr206,_fqr123,_fqr211,_fqr67,_fqr227,_fqr68],[4,2631718164,551904484,36695238624,2339056532,1359796360,2348886816,19034283156,9099918456,24462109476,(-1772579655),34412312,61327976,226632660,22897594540,(-2339184536),9099918456,4697757628]⟩,⟨[_fqr80,_fqr1,_fqr81,_fqr45,_fqr2,_fqr87,_fqr4,_fqr12,_fqr94,_fqr228,_fqr186,_fqr98,_fqr229,_fqr13,_fqr28,_fqr91,_fqr51,_fqr55],[12,7895154492,103236936,141136882,18636474594,2348878814,7017169596,4079389080,4697757628,11448797270,27299755368,27591139348,(-5317738965),1655713452,183983928,679897980,45387538232,7046660448]⟩,⟨[_fqr80,_fqr1,_fqr81,_fqr4,_fqr12,_fqr59,_fqr8,_fqr186,_fqr98,_fqr229,_fqr13,_fqr28,_fqr91,_fqr51,_fqr235,_fqr236,_fqr237,_fqr209],[2,1315859082,17206156,1169528266,679898180,4001,1174439407,11314060909,25759258100,(-5405830475),275952242,30663988,113316330,3932310443,6898822042,4415238867,18078162590,13662939723]⟩,⟨[_fqr80,_fqr1,_fqr81,_fqr45,_fqr2,_fqr87,_fqr4,_fqr12,_fqr59,_fqr8,_fqr186,_fqr98,_fqr229,_fqr13,_fqr28,_fqr91,_fqr51,_fqr238],[8,5263436328,68824624,7726622768,35321910936,4697757628,4678113064,2719592720,16004,4697757628,(-4697757628),3129029872,2179239325,1103808968,122655952,453265320,33390197240,22897594540]⟩,⟨[_fqr80,_fqr1,_fqr81,_fqr25,_fqr4,_fqr12,_fqr59,_fqr8,_fqr141,_fqr228,_fqr186,_fqr98,_fqr229,_fqr13,_fqr28,_fqr91,_fqr51,_fqr245],[12,7895154492,103236936,18495337712,7017169596,4079389080,24006,7046636442,2503434732,18495433712,41393028252,27591139348,(-5317738965),1655713452,183983928,679897980,47581861128,14093272884]⟩,⟨[_fqr80,_fqr1,_fqr81,_fqr45,_fqr2,_fqr4,_fqr12,_fqr59,_fqr186,_fqr246,_fqr98,_fqr229,_fqr13,_fqr28,_fqr91,_fqr67,_fqr227,_fqr68],[12,7895154492,103236936,11589934152,30085271864,7017169596,4079389080,7046660448,4402160828,22897594540,27591139348,(-5317738965),1655713452,183983928,679897980,(-41505082300),4402160828,14093272884]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr81,_fqr45,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr94,_fqr228,_fqr186,_fqr246,_fqr98,_fqr117,_fqr247,_fqr91],[84,55266081444,11589994164,722658552,44026617592,173493981576,49120187172,28555723560,18863723112,49326623136,6287795676,37102921472,105020968740,86077318836,193137975436,37224172755,1287887496,4759285860]⟩,⟨[_fqr80,_fqr1,_fqr49,_fqr81,_fqr45,_fqr2,_fqr4,_fqr12,_fqr7,_fqr8,_fqr94,_fqr228,_fqr186,_fqr246,_fqr98,_fqr93,_fqr249,_fqr91],[84,55266081444,11589994164,722658552,44026617592,173493981576,49120187172,28555723560,18863723112,49326623136,6287795676,37102921472,105020968740,86077318836,193137975436,1287887496,37224172755,4759285860]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr2,_fqr3,_fqr87,_fqr46,_fqr12,_fqr7,_fqr8,_fqr228,_fqr184,_fqr186,_fqr246,_fqr99,_fqr100,_fqr194,_fqr250],[6,827856726,51618468,5665935034,2754079022,48727352,7126893132,2039694540,24006,3523330224,477228111,5317738965,(-3934781984),1631442773,(-4332644812),(-3947577246),91991964,339948990]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr2,_fqr3,_fqr87,_fqr46,_fqr12,_fqr7,_fqr8,_fqr228,_fqr184,_fqr186,_fqr246,_fqr101,_fqr102,_fqr194,_fqr250],[6,827856726,51618468,5665935034,2754079022,48727352,7126893132,2039694540,24006,3523330224,477228111,5317738965,(-3934781984),1631442773,(-3016785730),1315859082,91991964,339948990]⟩,⟨[_fqr80,_fqr49,_fqr81,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr94,_fqr228,_fqr184,_fqr186,_fqr246,_fqr103,_fqr104,_fqr194,_fqr250],[18,2483570178,154855404,16997805102,19979276209,1401403187,6119083620,8847037308,10569990672,2948988430,2833087520,14551813708,(-9001539578),2091521945,1155202698,11842731738,275975892,1019846970]⟩]
private theorem _fqk13:FQ.allOk 17 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr13,_fqr119,_fqr120,_fqr121,_fqr122,_fqr123],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr122,_fqr120,_fqr121,_fqr124,_fqr14,_fqr125],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,61327976,1159659567,551904484,34412312,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr122,_fqr120,_fqr121,_fqr124,_fqr126,_fqr127],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,61327976,1159659567,551904484,34412312,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr122,_fqr120,_fqr121,_fqr128,_fqr129,_fqr130],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,61327976,1159659567,551904484,34412312,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr124,_fqr14,_fqr133,_fqr121,_fqr122,_fqr123],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr124,_fqr14,_fqr133,_fqr121,_fqr134,_fqr125],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr134,_fqr124,_fqr133,_fqr121,_fqr126,_fqr127],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,551904484,61327976,1159659567,34412312,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr134,_fqr133,_fqr121,_fqr128,_fqr129,_fqr130],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,61327976,1159659567,551904484,34412312,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr124,_fqr126,_fqr136,_fqr121,_fqr122,_fqr123],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr124,_fqr126,_fqr136,_fqr121,_fqr134,_fqr125],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr124,_fqr126,_fqr136,_fqr121,_fqr137,_fqr127],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr137,_fqr136,_fqr121,_fqr128,_fqr129,_fqr130],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,61327976,1159659567,551904484,34412312,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr137,_fqr124,_fqr126,_fqr136,_fqr121,_fqr127],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,1159659567,551904484,34412312,61327976,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr128,_fqr129,_fqr136,_fqr121,_fqr122,_fqr123],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr128,_fqr129,_fqr136,_fqr121,_fqr134,_fqr125],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr16,_fqr118,_fqr128,_fqr129,_fqr136,_fqr121,_fqr137,_fqr127],[4,2631718164,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,3015003972,2068719196,551904484,34412312,61327976,1159659567,1159659567,226632660]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr94,_fqr157,_fqr118,_fqr138,_fqr158,_fqr98,_fqr136,_fqr121,_fqr130],[1,657929541,10256561,1183135305,227604021,369001337,953765470,339949090,2031713611,587221704,358712775,955571285,134951285,137976121,8603078,392934549,15331994,146579199,56658165]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr31,_fqr7,_fqr8,_fqr118,_fqr160,_fqr166,_fqr167,_fqr108,_fqr168,_fqr165,_fqr132,_fqr169,_fqr100],[2,430158349,4226480728,347124810,1516653076,679898180,1501497343,8002,1174443408,(-511853158),1140468503,275952242,17206156,631854888,113316330,30663988,519791058,91991964,(-1315859082)]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr118,_fqr166,_fqr167,_fqr168,_fqr165,_fqr132,_fqr169,_fqr101,_fqr102,_fqr51,_fqr170],[2,1931655692,1584514882,347124810,1516653076,679898180,8002,1174443408,(-511853158),275952242,17206156,113316330,30663988,1840773981,91991964,(-193235194),438619694,2280937006,1320982923]⟩,⟨[_fqr80,_fqr2,_fqr30,_fqr159,_fqr4,_fqr12,_fqr31,_fqr7,_fqr8,_fqr118,_fqr167,_fqr168,_fqr165,_fqr169,_fqr101,_fqr102,_fqr51,_fqr171,_fqr172],[1,2048267289,495782866,379163269,584764133,339949090,965827846,4001,587221704,(-255926579),8603078,56658165,15331994,45995982,(-96617597),219309847,4173774655,137976121,121919408]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr59,_fqr118,_fqr166,_fqr167,_fqr168,_fqr165,_fqr132,_fqr169,_fqr101,_fqr102,_fqr67,_fqr68,_fqr170],[2,1931655692,1584514882,347124810,1516653076,679898180,1174443408,(-511853158),275952242,17206156,113316330,30663988,1840773981,91991964,(-193235194),438619694,2280937006,2348878814,1320982923]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr59,_fqr118,_fqr167,_fqr168,_fqr165,_fqr169,_fqr101,_fqr102,_fqr67,_fqr68,_fqr173,_fqr171,_fqr172],[1,965827846,2633031422,173562405,758326538,339949090,587221704,(-255926579),8603078,56658165,15331994,45995982,(-96617597),219309847,1140468503,1174439407,1840773981,137976121,121919408]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr31,_fqr7,_fqr8,_fqr83,_fqr118,_fqr160,_fqr166,_fqr167,_fqr168,_fqr165,_fqr132,_fqr169,_fqr104],[2,430158349,4226480728,347124810,1516653076,679898180,1501497343,8002,1174443408,684004194,(-511853158),1140468503,275952242,17206156,113316330,30663988,519791058,91991964,631854888]⟩]
private theorem _fqk14:FQ.allOk 18 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr94,_fqr16,_fqr118,_fqr138,_fqr139,_fqr136,_fqr121,_fqr140,_fqr128,_fqr129,_fqr130],[28,18422027148,27043179688,31306956372,9421621352,25795017076,9518574520,41056978136,16442207712,13685622036,46151488924,1957803812,3421405509,15654038200,429295832,3421405509,15654038200,441925879,240886184,1586428620]⟩,⟨[_fqr80,_fqr1,_fqr45,_fqr2,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr94,_fqr16,_fqr118,_fqr138,_fqr128,_fqr129,_fqr136,_fqr140,_fqr121,_fqr139,_fqr127],[28,18422027148,27043179688,31306956372,9421621352,25795017076,9518574520,41056978136,16442207712,13685622036,46151488924,1957803812,3421405509,441925879,240886184,429295832,15654038200,3421405509,15654038200,1586428620]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr7,_fqr8,_fqr83,_fqr118,_fqr13,_fqr119,_fqr138,_fqr108,_fqr161,_fqr162,_fqr121,_fqr163],[4,3863311384,6261455276,1622977012,4638638268,2240462376,4579518908,1359796360,16004,2348886816,2631718164,2068719196,29494165,34412312,522410319,5646722136,226632660,61327976,975675639,183983928]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr3,_fqr87,_fqr46,_fqr5,_fqr12,_fqr31,_fqr7,_fqr8,_fqr83,_fqr118,_fqr138,_fqr158,_fqr108,_fqr161,_fqr162,_fqr121,_fqr140],[1,857690725,1593449306,245640985,1039582116,520089777,1104853910,339949090,108137121,4001,587221704,657929541,437128165,137976121,8603078,1355509560,56658165,15331994,259895529,45995982]⟩,⟨[_fqr80,_fqr45,_fqr2,_fqr87,_fqr46,_fqr5,_fqr12,_fqr31,_fqr7,_fqr8,_fqr94,_fqr83,_fqr118,_fqr138,_fqr158,_fqr108,_fqr164,_fqr165,_fqr140,_fqr121],[1,543529101,1728090002,656899853,430329313,1015093446,339949090,422298745,340206614,587221704,113400871,657929541,257607237,137976121,8603078,1086228168,56658165,15331994,113316330,192575181]⟩]
private theorem _fqk15:FQ.allOk 19 _fqc15=true:=by decide +kernel
end _FQCerts

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71ScoreEarly60x1170q0:MixRules62 .aux 16 ⟨5000003000,4415238867,-4173774655,1772579655,1676839366,-3449403021,-502399959,0,657929541,2483575175,0,587221704,-1565568141,339949090,137976121,8603078,15331994⟩ 56658165:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,auxSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz un ut ezr erz z0x0 z0x1 z0x2 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so un ut ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz un ut ezr erz z0x0 z0x1 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi un ut ezr erz z0x0 z0x1 d0x1 d0x2)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re un ut erz z0x0 z0x1 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 14 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 14 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 15 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 16 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 16 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 17 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 17 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 18 z0x0 d0x0)
   ·rcases splitGap53 h.q.hp (by decide) (1) with d1x0|d1x0
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 0 h.q.hv.1 ez kwz z0x0 d1x0)
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 d2x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un z0x1 d0x0 d0x1 d0x2 d1x0 d3x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0)
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d2x0 d3x4)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 8 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pole.1 ut z0x1 d0x0 d0x1 d0x2 d1x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hK h.so h.cz h.pay.pole.1 ut ay ez z0x1 d0x1 d0x2 d1x0 d2x1 d3x0 d5x0)
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d4x0 d4x5 ve)
      ·rcases step53 w (0) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d4x0 d5x0)
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 ya d3x0 d5x1)
       ·rcases step53 k (0) with d5x0|d5x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 11 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 12 ζ h.q.hc h.q.hL h.b0 h.bi h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d4x0 d5x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d2x1 d2x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d2x1 d2x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d2x1 d2x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d2x1 d2x2)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut ez z0x0 z0x1 d0x1 d0x2 d2x1 d2x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi un ut kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz un ut kz kwz z0x1 d0x0 d0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d0x1 d1x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv cm hg z0x1 d0x0 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hg z0x0 z0x1 d0x2 d1x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 20 z0x0 d0x0)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0)
     ·rcases step53 w (14) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 3 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d1x2 d2x0 d3x0)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz un ut her z0x0 z0x1 d0x0 d1x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d2x0 d4x0 d4x1)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d1x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d1x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 d0x0 d1x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv gr z0x0 z0x1 d0x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv gr z0x0 z0x1 d1x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d2x0)
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv z0x0 z0x1 d1x0 d1x1 d2x0 d3x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut z0x0 z0x1 d1x0 d1x1 d2x0 d3x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d3x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 24 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 25 z0x0 d0x1)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv cm hg z0x0 z0x2 d0x1 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 8 ζ h.q.hX h.q.hi h.b0 h.so h.cz un ut av cm hg ef her z0x0 z0x2 d0x1 d0x2 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x2 d0x0 d0x1)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 26 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 27 z0x0 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 28 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x2 d0x1)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 29 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 30 z0x0 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 31 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1 d0x1)
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,auxSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk hL hX wax0 wax1 d1x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av hg hk lmu2 wax0 wax3 d0x0 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 20 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d1x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 20 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
       ·rcases step53 w (5) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 21 ζ h.q.hc h.q.he.2 h.bi h.cz un ut hg ie hk wax1 wax2 wax3 d0x0 d2x0 d2x3 d3x0 d4x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 hs d3x0 d4x0)
       ·rcases step53 w (4) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 12 ζ h.q.hc h.q.hi h.bi h.cz un ut uv ie hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases step53 k (2) with d6x0|d6x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 13 ζ h.q.hc h.q.hv.1 h.so h.cz un ut ie hk hs g0x0 wax1 wax2 wax3 d2x3 d3x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz un ut hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d5x0 d6x0)
         ·have vr:=hv d5x0
          exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 hk g0x0 wax1 wax2 wax3 d2x3 d4x0 d5x0 d5x5)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av ue hk lmu2 xmu2 g0x0 wax2 d0x0 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av ue hk lmu2 xmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut av hg hk lmu wax0 wax1 wax2 d0x0 d1x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz un ut av ue hk lmu xmu g0x0 wax2 d1x0 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 25 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 16 ζ h.q.hc h.q.hi h.q.hs h.b0 h.so h.cz re un ut hk rv g0x0 wax0 wax1 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk15 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut cm hk hL hX lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk15 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz re un ut cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk15 4 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz re un ut av cm hk lmu xmu g0x0 y2 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 1 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 17 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re un ut hk rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 18 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut hk lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 19 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz re un ut hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d4x0 d4x1)
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 20 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hk lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0 d3x5 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 21 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d3x5 vr d4x0 d4x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk14 22 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz re un ut cm hk rv lmu2 xmu2 y2 y d0x0 d1x0 d2x1)
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY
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
  ·have extra:=mainY g0x0
   simp only[Main,TSpec62,auxSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 0 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 1 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 26 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg la hw high.eq wax0 wax1 wax2 d0x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 2 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 3 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 4 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 5 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 6 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 7 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 8 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 9 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg la high.eq wax0 wax1 d0x1)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 10 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 11 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 12 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 13 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 14 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 15 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 16 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 17 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 28 ζ h.q.hc h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d0x3)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 18 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 19 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 20 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 21 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 22 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 23 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 24 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 25 wax0 d0x0)
    ·rcases splitGap53 h.q.hp (by decide) (5) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk9 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d2x0)
      ·rcases step53 r (10) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0)
       ·rcases step53 k (9) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz un ut g0x0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d4x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um hg high.eq wax0 wax1 wax2 d0x2 d3x0 d4x2)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 2 ay d3x1 d4x0)
        ·rcases step53 r (12) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk9 1 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d3x1 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut g0x0 wax0 wax1 wax2 d0x2 d2x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk12 31 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x5)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 26 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 27 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 28 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 29 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 30 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 31 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 0 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 1 wax0 d0x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 1 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0)
      ·rcases step53 k (13) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 2 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d2x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0)
      ·rcases step53 k (13) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 3 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 2 wax0 d0x0)
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 3 wax0 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 4 wax0 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 31 wax0 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 5 wax0 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 6 wax0 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 7 wax0 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 8 wax0 d0x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax0 y7 d0x1)
    ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 9 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 10 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 11 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 12 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 13 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 14 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 15 ge8 d0x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax1 ge8 d0x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 8 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 10 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
