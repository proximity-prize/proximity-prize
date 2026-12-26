import ProximityPrize.SubmissionBinaryLower.EarlyJoint70
import ProximityPrize.SubmissionBinaryLower.EarlySkip70
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_big_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_high_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s4_range_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_big_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_high_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_joint_01
import ProximityPrize.SubmissionBinaryLower.Ledger65_s6_range_01
import ProximityPrize.SubmissionBinaryLower.EarlyAux64
import ProximityPrize.SubmissionBinaryLower.Strong53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
section _FQCerts
set_option linter.all false
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
open ProximityPrize.SubmissionBinaryLower
private noncomputable def _fqr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10598995443 (.sub (.v 0) (.v 1))) (.mul 4799499222 (.v 1))) (.mul (-5082333272) (.v 2))) (.mul 1903621035 (.v 3))) (.mul 1827251388 (.sub (.v 4) (.v 5)))) (.mul (-1750952677) (.v 6))) (.mul (-516506612) (.sub (.v 7) (.v 5)))) (.mul 788762890 (.v 8))) (.mul 60000006000 (.v 9))) (.mul 397020723 (.v 10))) (.mul 149984257 (.v 11))) (.mul 7565531 (.v 12))) (.mul 11526881 (.v 13))) (.mul 66170104 (.v 14))) (.k 0)
private noncomputable def _fqr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def _fqr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def _fqr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def _fqr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def _fqr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def _fqr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def _fqr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def _fqr9:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def _fqr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def _fqr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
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
private noncomputable def _fqr26:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def _fqr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def _fqr28:FQ.R:=.le (.mul (-4) (.k 16)) (.v 13)
private noncomputable def _fqr29:FQ.R:=.le (.mul (-4) (.k 16)) (.v 14)
private noncomputable def _fqr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 16))
private noncomputable def _fqr31:FQ.R:=.le (.k 0) (.v 4)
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
private noncomputable def _fqr42:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def _fqr43:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def _fqr44:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def _fqr45:FQ.R:=.le (.neg (.k 16)) (.v 12)
private noncomputable def _fqr46:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr47:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def _fqr48:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def _fqr49:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def _fqr50:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def _fqr51:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def _fqr52:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def _fqr53:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def _fqr54:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def _fqr55:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def _fqr56:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def _fqr57:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def _fqr58:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr59:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 10598995443 (.sub (.v 0) (.v 1))) (.mul 4799499222 (.v 1))) (.mul (-5082333272) (.v 2))) (.mul 1903621035 (.v 3))) (.mul 1827251388 (.sub (.v 4) (.v 5)))) (.mul (-1750952677) (.v 6))) (.mul (-516506612) (.sub (.v 7) (.v 5)))) (.mul 788762890 (.v 8))) (.mul 682317879 (.v 6))) (.mul 60000006000 (.v 9))) (.mul (-1718921110) (.v 10))) (.mul 397020723 (.v 11))) (.mul 149984257 (.v 12))) (.mul 7565531 (.v 13))) (.mul 11526881 (.v 14))) (.mul 66170104 (.v 15))) (.k 0)
private noncomputable def _fqr60:FQ.R:=.le (.mul (-2) (.k 16)) (.v 13)
private noncomputable def _fqr61:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def _fqr62:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def _fqr63:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def _fqr64:FQ.R:=.le (.sub (.v 10) (.k 16)) (.v 8)
private noncomputable def _fqr65:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def _fqr66:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def _fqr67:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def _fqr68:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def _fqr69:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def _fqr70:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def _fqr71:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def _fqr72:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr73:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def _fqr74:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def _fqr75:FQ.R:=.le (.mul (-12) (.k 16)) (.v 14)
private noncomputable def _fqr76:FQ.R:=.le (.v 7) (.k 14)
private noncomputable def _fqr77:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 7)
private noncomputable def _fqr78:FQ.R:=.le (.mul 2 (.k 16)) (.v 0)
private noncomputable def _fqr79:FQ.R:=.eq (.v 0) (.k 16)
private noncomputable def _fqr80:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def _fqr81:FQ.R:=.le (.mul 2 (.k 16)) (.v 10)
private noncomputable def _fqr82:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def _fqr83:FQ.R:=.eq (.v 10) (.mul 3 (.k 16))
private noncomputable def _fqr84:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 8))
private noncomputable def _fqr85:FQ.R:=.le (.mul 4 (.k 16)) (.v 10)
private noncomputable def _fqr86:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)
private noncomputable def _fqr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 16)
private noncomputable def _fqr88:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr89:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 14)
private noncomputable def _fqr90:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def _fqr91:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def _fqr92:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr93:FQ.R:=.le (.mul 5 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr94:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr95:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr96:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def _fqr97:FQ.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def _fqr98:FQ.R:=.le (.mul (-5) (.k 16)) (.v 14)
private noncomputable def _fqr99:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def _fqr100:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def _fqr101:FQ.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def _fqr102:FQ.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def _fqr103:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def _fqr104:FQ.R:=.le (.k 16) (.v 13)
private noncomputable def _fqr105:FQ.R:=.le (.mul 3 (.k 16)) (.v 15)
private noncomputable def _fqr106:FQ.R:=.le (.mul 4 (.k 16)) (.v 12)
private noncomputable def _fqr107:FQ.R:=.le (.mul 3 (.k 16)) (.v 13)
private noncomputable def _fqr108:FQ.R:=.le (.mul 15 (.k 16)) (.v 15)
private noncomputable def _fqr109:FQ.R:=.le (.v 16) (.k 16)
private noncomputable def _fqr110:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def _fqr111:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def _fqr112:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def _fqr113:FQ.R:=.le (.v 16) (.mul 2 (.k 16))
private noncomputable def _fqr114:FQ.R:=.le (.mul 9 (.k 16)) (.v 14)
private noncomputable def _fqr115:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def _fqr116:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 12)
private noncomputable def _fqr117:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 16))) (.v 13)
private noncomputable def _fqr118:FQ.R:=.le (.v 18) (.mul 3 (.k 16))
private noncomputable def _fqr119:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def _fqr120:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def _fqr121:FQ.R:=.le (.v 16) (.mul 3 (.k 16))
private noncomputable def _fqr122:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def _fqr123:FQ.R:=.le (.v 7) (.k 5)
private noncomputable def _fqr124:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def _fqr125:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def _fqr126:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def _fqr127:FQ.R:=.le (.mul 3 (.v 3)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 2))) (.mul 4 (.v 1)))
private noncomputable def _fqr128:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul 2 (.k 3))
private noncomputable def _fqr129:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 3)
private noncomputable def _fqr130:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def _fqr131:FQ.R:=.eq (.v 10) (.k 16)
private noncomputable def _fqr132:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr133:FQ.R:=.le (.v 7) (.k 4)
private noncomputable def _fqr134:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def _fqr135:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def _fqr136:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 0)
private noncomputable def _fqr137:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 1)) (.v 0))
private noncomputable def _fqr138:FQ.R:=.le (.v 1) (.k 4)
private noncomputable def _fqr139:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 7)
private noncomputable def _fqr140:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def _fqr141:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def _fqr142:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def _fqr143:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def _fqr144:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def _fqr145:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def _fqr146:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def _fqr147:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 10))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def _fqr148:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def _fqr149:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def _fqr150:FQ.R:=.le (.sub (.v 16) (.k 16)) (.v 12)
private noncomputable def _fqr151:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 16))) (.v 13)
private noncomputable def _fqr152:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def _fqr153:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def _fqr154:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 16))
private noncomputable def _fqr155:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def _fqr156:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def _fqr157:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def _fqr158:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def _fqr159:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def _fqr160:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 1))) (.v 3)) (.sub (.mul 2 (.v 4)) (.v 5))
private noncomputable def _fqr161:FQ.R:=.le (.k 16) (.v 6)
private noncomputable def _fqr162:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def _fqr163:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 2)) (.v 7))
private noncomputable def _fqr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def _fqr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul 1 (.k 16))
private noncomputable def _fqr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 0 (.k 16))
private noncomputable def _fqr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 1 (.k 16))
private noncomputable def _fqr168:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def _fqr169:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def _fqr170:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def _fqr171:FQ.R:=.le (.mul (-9) (.k 16)) (.v 14)
private noncomputable def _fqr172:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 16))
private noncomputable def _fqr173:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 4 (.k 16))
private noncomputable def _fqr174:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 16))
private noncomputable def _fqr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 16))
private noncomputable def _fqr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def _fqr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def _fqr178:FQ.R:=.le (.mul (-3) (.k 16)) (.v 14)
private noncomputable def _fqr179:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def _fqr180:FQ.R:=.le (.mul 0 (.k 16)) (.v 14)
private noncomputable def _fqr181:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def _fqr182:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def _fqr183:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def _fqr184:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def _fqr185:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def _fqr186:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def _fqr187:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def _fqr188:FQ.R:=.le (.add (.sub (.mul 4 (.v 0)) (.mul 3 (.v 2))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def _fqr189:FQ.R:=.le (.k 16) (.v 5)
private noncomputable def _fqr190:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def _fqr191:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 8))
private noncomputable def _fqr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul 5 (.k 16))
private noncomputable def _fqr193:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def _fqr194:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def _fqr195:FQ.R:=.le (.v 8) (.k 12)
private noncomputable def _fqr196:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def _fqr197:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def _fqr198:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def _fqr199:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def _fqr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def _fqr201:FQ.R:=.le (.k 16) (.v 3)
private noncomputable def _fqr202:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 3)))) (.add (.mul 3 (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def _fqr203:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 3)) (.v 2)) (.v 4))
private noncomputable def _fqr204:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def _fqr205:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def _fqr206:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def _fqr207:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def _fqr208:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def _fqr209:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def _fqr210:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def _fqr211:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 2)))) (.add (.mul 3 (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def _fqr212:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 3)) (.v 1))
private noncomputable def _fqr213:FQ.R:=.eq (.v 2) (.k 16)
private noncomputable def _fqr214:FQ.R:=.eq (.mul 4 (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul 6 (.k 16))
private noncomputable def _fqr215:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def _fqr216:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 0)) (.v 7)) (.mul 2 (.v 4)))
private noncomputable def _fqr217:FQ.R:=.le (.v 6) (.k 13)
private noncomputable def _fqr218:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def _fqr219:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def _fqr220:FQ.R:=.le (.mul (-8) (.k 16)) (.v 14)
private noncomputable def _fqr221:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def _fqr222:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def _fqr223:FQ.R:=.eq (.v 10) (.mul 2 (.k 16))
private noncomputable def _fqr224:FQ.R:=.le (.mul (-4) (.k 16)) (.v 15)
private noncomputable def _fqr225:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 28428476341 (.sub (.v 0) (.v 1))) (.mul 13714239670 (.v 1))) (.mul (-14909548853) (.v 2))) (.mul 5837151819 (.v 3))) (.mul 5658361580 (.sub (.v 4) (.v 5)))) (.mul (-5622249210) (.v 6))) (.mul (-1589824253) (.sub (.v 7) (.v 5)))) (.mul 2543382926 (.v 8))) (.mul 60000006000 (.v 9))) (.mul 1283102802 (.v 10))) (.mul 428569896 (.v 11))) (.mul 1737991 (.v 12))) (.mul 42959569 (.v 13))) (.mul 213850450 (.v 14))) (.k 0)
private noncomputable def _fqr226:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 28428476341 (.sub (.v 0) (.v 1))) (.mul 13714239670 (.v 1))) (.mul (-14909548853) (.v 2))) (.mul 5837151819 (.v 3))) (.mul 5658361580 (.sub (.v 4) (.v 5)))) (.mul (-5622249210) (.v 6))) (.mul (-1589824253) (.sub (.v 7) (.v 5)))) (.mul 2543382926 (.v 8))) (.mul 3403514939 (.v 6))) (.mul 60000006000 (.v 9))) (.mul (-5313880431) (.v 10))) (.mul 1283102802 (.v 11))) (.mul 428569896 (.v 12))) (.mul 1737991 (.v 13))) (.mul 42959569 (.v 14))) (.mul 213850450 (.v 15))) (.k 0)
private noncomputable def _fqr227:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def _fqr228:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def _fqr229:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def _fqr230:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 5)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def _fqr231:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 1)) (.v 5))
private noncomputable def _fqr232:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def _fqr233:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def _fqr234:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def _fqr235:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 18)
private noncomputable def _fqr236:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def _fqr237:FQ.R:=.le (.v 18) (.k 71)
private noncomputable def _fqr238:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def _fqr239:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 3)) (.v 1)) (.v 5))
private noncomputable def _fqr240:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 5)) (.v 4)) (.k 1)) (.v 0)) (.v 1)) (.k 0)
private noncomputable def _fqr241:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def _fqr242:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def _fqr243:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
@[reducible] private noncomputable def _fqc0:List FQ.C:=[⟨[_fqr78,_fqr79],[1,1]⟩]
private theorem _fqk0:FQ.allOk 1 _fqc0=true:=by decide +kernel
@[reducible] private noncomputable def _fqc1:List FQ.C:=[⟨[_fqr136,_fqr137,_fqr138],[1,1,2]⟩,⟨[_fqr185,_fqr186,_fqr187],[1,1,1]⟩]
private theorem _fqk1:FQ.allOk 2 _fqc1=true:=by decide +kernel
@[reducible] private noncomputable def _fqc2:List FQ.C:=[⟨[_fqr18,_fqr19],[4,(-1)]⟩,⟨[_fqr18,_fqr20],[4,1]⟩,⟨[_fqr18,_fqr21],[(-4),1]⟩,⟨[_fqr18,_fqr22],[(-4),1]⟩,⟨[_fqr19,_fqr18],[(-1),4]⟩,⟨[_fqr19,_fqr20],[1,1]⟩,⟨[_fqr19,_fqr21],[(-1),1]⟩,⟨[_fqr19,_fqr22],[(-1),1]⟩,⟨[_fqr30,_fqr18],[(-1),4]⟩,⟨[_fqr30,_fqr19],[(-1),1]⟩,⟨[_fqr30,_fqr21],[(-1),1]⟩,⟨[_fqr30,_fqr22],[(-1),1]⟩,⟨[_fqr34,_fqr18],[1,4]⟩,⟨[_fqr34,_fqr19],[1,1]⟩,⟨[_fqr34,_fqr21],[1,1]⟩,⟨[_fqr34,_fqr22],[1,1]⟩,⟨[_fqr37,_fqr18],[1,(-4)]⟩,⟨[_fqr37,_fqr19],[1,(-1)]⟩,⟨[_fqr37,_fqr20],[1,1]⟩,⟨[_fqr74,_fqr30],[1,(-1)]⟩,⟨[_fqr74,_fqr34],[1,1]⟩,⟨[_fqr19,_fqr74],[(-1),1]⟩,⟨[_fqr19,_fqr30],[1,(-1)]⟩,⟨[_fqr19,_fqr34],[1,1]⟩,⟨[_fqr20,_fqr74],[1,1]⟩,⟨[_fqr20,_fqr87],[1,1]⟩,⟨[_fqr92,_fqr74],[1,1]⟩,⟨[_fqr92,_fqr87],[1,1]⟩,⟨[_fqr92,_fqr30],[1,1]⟩,⟨[_fqr94,_fqr74],[1,1]⟩,⟨[_fqr94,_fqr87],[1,1]⟩,⟨[_fqr94,_fqr30],[1,1]⟩]
private theorem _fqk2:FQ.allOk 3 _fqc2=true:=by decide +kernel
@[reducible] private noncomputable def _fqc3:List FQ.C:=[⟨[_fqr30,_fqr166],[(-1),1]⟩,⟨[_fqr30,_fqr167],[(-1),1]⟩,⟨[_fqr30,_fqr172],[1,(-1)]⟩,⟨[_fqr30,_fqr173],[1,(-1)]⟩,⟨[_fqr30,_fqr174],[1,(-1)]⟩,⟨[_fqr30,_fqr175],[1,(-1)]⟩,⟨[_fqr30,_fqr94],[1,1]⟩,⟨[_fqr172,_fqr166],[(-1),1]⟩,⟨[_fqr172,_fqr167],[(-1),1]⟩,⟨[_fqr172,_fqr30],[(-1),1]⟩,⟨[_fqr172,_fqr173],[1,(-1)]⟩,⟨[_fqr172,_fqr174],[1,(-1)]⟩,⟨[_fqr172,_fqr175],[1,(-1)]⟩,⟨[_fqr172,_fqr94],[1,1]⟩,⟨[_fqr173,_fqr166],[(-1),1]⟩,⟨[_fqr173,_fqr167],[(-1),1]⟩,⟨[_fqr173,_fqr30],[(-1),1]⟩,⟨[_fqr173,_fqr172],[(-1),1]⟩,⟨[_fqr173,_fqr174],[1,(-1)]⟩,⟨[_fqr173,_fqr175],[1,(-1)]⟩,⟨[_fqr173,_fqr94],[1,1]⟩,⟨[_fqr174,_fqr166],[(-1),1]⟩,⟨[_fqr174,_fqr167],[(-1),1]⟩,⟨[_fqr174,_fqr30],[(-1),1]⟩,⟨[_fqr174,_fqr172],[(-1),1]⟩,⟨[_fqr174,_fqr173],[(-1),1]⟩,⟨[_fqr174,_fqr175],[1,(-1)]⟩,⟨[_fqr174,_fqr94],[1,1]⟩,⟨[_fqr175,_fqr166],[(-1),1]⟩,⟨[_fqr175,_fqr167],[(-1),1]⟩,⟨[_fqr175,_fqr30],[(-1),1]⟩,⟨[_fqr175,_fqr172],[(-1),1]⟩]
private theorem _fqk3:FQ.allOk 3 _fqc3=true:=by decide +kernel
@[reducible] private noncomputable def _fqc4:List FQ.C:=[⟨[_fqr175,_fqr173],[(-1),1]⟩,⟨[_fqr175,_fqr174],[(-1),1]⟩,⟨[_fqr175,_fqr94],[1,1]⟩,⟨[_fqr94,_fqr166],[1,1]⟩,⟨[_fqr94,_fqr167],[1,1]⟩,⟨[_fqr94,_fqr172],[1,1]⟩,⟨[_fqr94,_fqr173],[1,1]⟩,⟨[_fqr94,_fqr174],[1,1]⟩,⟨[_fqr94,_fqr175],[1,1]⟩,⟨[_fqr221,_fqr166],[1,1]⟩,⟨[_fqr221,_fqr167],[1,1]⟩,⟨[_fqr221,_fqr30],[1,1]⟩,⟨[_fqr221,_fqr172],[1,1]⟩,⟨[_fqr221,_fqr173],[1,1]⟩,⟨[_fqr221,_fqr174],[1,1]⟩,⟨[_fqr221,_fqr175],[1,1]⟩]
private theorem _fqk4:FQ.allOk 3 _fqc4=true:=by decide +kernel
@[reducible] private noncomputable def _fqc5:List FQ.C:=[⟨[_fqr124,_fqr125,_fqr126,_fqr127,_fqr128,_fqr129],[2,7,3,1,2,3]⟩]
private theorem _fqk5:FQ.allOk 5 _fqc5=true:=by decide +kernel
@[reducible] private noncomputable def _fqc6:List FQ.C:=[⟨[_fqr2,_fqr38,_fqr39,_fqr40,_fqr41],[4,4,4,1,4]⟩,⟨[_fqr2,_fqr238,_fqr201,_fqr239,_fqr240,_fqr241,_fqr242],[1,1,4,(-2),1,1,3]⟩]
private theorem _fqk6:FQ.allOk 6 _fqc6=true:=by decide +kernel
@[reducible] private noncomputable def _fqc7:List FQ.C:=[⟨[_fqr2,_fqr158,_fqr3,_fqr201,_fqr202,_fqr203,_fqr204,_fqr205],[3,3,5,6,1,(-1),1,9]⟩]
private theorem _fqk7:FQ.allOk 7 _fqc7=true:=by decide +kernel
@[reducible] private noncomputable def _fqc8:List FQ.C:=[⟨[_fqr2,_fqr158,_fqr3,_fqr159,_fqr160,_fqr161,_fqr162,_fqr163,_fqr164],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr2,_fqr158,_fqr3,_fqr159,_fqr160,_fqr161,_fqr162,_fqr163,_fqr165],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[_fqr124,_fqr211,_fqr212,_fqr213,_fqr214,_fqr215,_fqr216,_fqr217],[14,4,12,8,(-3),6,6,12]⟩,⟨[_fqr2,_fqr228,_fqr229,_fqr230,_fqr231,_fqr232,_fqr233],[3,1,3,1,2,2,1]⟩]
private theorem _fqk8:FQ.allOk 8 _fqc8=true:=by decide +kernel
@[reducible] private noncomputable def _fqc9:List FQ.C:=[⟨[_fqr2,_fqr125,_fqr188,_fqr189,_fqr190,_fqr191,_fqr192,_fqr193,_fqr194,_fqr195],[14,2,2,12,6,(-6),1,6,6,16]⟩]
private theorem _fqk9:FQ.allOk 9 _fqc9=true:=by decide +kernel
@[reducible] private noncomputable def _fqc10:List FQ.C:=[⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[1,788762890,2743280765,1616424464,76298711,5435587031,363909190,397020723,122191172578,60000006000,1750952677,870607811,149984257,7565531,11526881,66170104]⟩,⟨[_fqr0,_fqr1,_fqr2,_fqr3,_fqr4,_fqr5,_fqr6,_fqr8,_fqr9,_fqr10,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[1,788762890,2743280765,1616424464,76298711,5435587031,363909190,122191172578,60000006000,1750952677,870607811,149984257,7565531,11526881,397020723,66170104]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr3,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr27,_fqr28,_fqr29],[4,3155051560,599937028,30262124,7919678984,9517486300,9517646296,23197984884,1588082892,485243027104,240000024000,5242979104,9680510588,(-1903621035),46107524,264680416]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr3,_fqr5,_fqr8,_fqr9,_fqr10,_fqr26,_fqr27,_fqr28,_fqr16,_fqr17],[4,3155051560,599937028,30262124,7919678984,9517486300,9517646296,23197984884,485243027104,240000024000,5242979104,9680510588,(-1903621035),46107524,1588082892,264680416]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr31,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr32,_fqr33,_fqr17],[4,3155051560,599937028,30262124,3160855836,9517486300,4758823148,23197984884,1588082892,475725380808,240000024000,484155956,9680510588,(-1903621035),46107524,264680416]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr31,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr35,_fqr36,_fqr17],[4,3155051560,599937028,30262124,3160855836,9517486300,4758823148,23197984884,1588082892,475725380808,240000024000,484155956,9680510588,1903621035,46107524,264680416]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr2,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr42,_fqr43,_fqr44,_fqr45,_fqr29,_fqr46,_fqr47],[12,9465154680,1799811084,33834953712,59913444064,9680510588,4764248676,1424271206688,720000072000,4398015776,138322572,(-186071583),90786372,794041248,21011432124,22265956912]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr2,_fqr5,_fqr7,_fqr48,_fqr43,_fqr44,_fqr45,_fqr29,_fqr49,_fqr50,_fqr51,_fqr52,_fqr53],[2,1577525780,299968514,9598998444,11598992442,794041446,120000012000,23053762,844464408,15131062,132340208,10164666544,3730872423,2621489552,3501905354,6352361975]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr2,_fqr5,_fqr7,_fqr48,_fqr11,_fqr54,_fqr43,_fqr45,_fqr29,_fqr49,_fqr51,_fqr52,_fqr55],[1,788762890,149984257,2379371575,5799496221,397020723,60000006000,2420127647,422232204,11526881,7565531,66170104,(-1068666798),1310744776,1750952677,1310744776]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr2,_fqr5,_fqr6,_fqr8,_fqr9,_fqr56,_fqr11,_fqr42,_fqr54,_fqr43,_fqr16,_fqr17],[2,1577525780,299968514,15131062,5639158952,10090117743,1508874699,237378534448,120000012000,3501905354,313631197,4130364251,844464408,23053762,794041446,132340208]⟩,⟨[_fqr0,_fqr1,_fqr23,_fqr24,_fqr2,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr56,_fqr11,_fqr42,_fqr43,_fqr57,_fqr58],[2,1577525780,299968514,15131062,5639158952,10090117743,1508874699,794041446,237378534448,120000012000,3501905354,313631197,4130364251,23053762,844464408,132340208]⟩,⟨[_fqr225,_fqr1,_fqr2,_fqr3,_fqr31,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr11,_fqr12,_fqr13,_fqr14,_fqr15],[1,2543382926,6287263598,8009253205,36112370,14714236671,1283102802,123996324587,60000006000,4032424957,1589824253,5837151819,428569896,1737991,42959569,213850450]⟩,⟨[_fqr225,_fqr1,_fqr2,_fqr3,_fqr31,_fqr5,_fqr8,_fqr9,_fqr10,_fqr26,_fqr11,_fqr12,_fqr13,_fqr14,_fqr16,_fqr17],[1,2543382926,6287263598,8009253205,36112370,14714236671,123996324587,60000006000,4032424957,1589824253,5837151819,428569896,1737991,42959569,1283102802,213850450]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr31,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr27,_fqr28,_fqr29],[4,10173531704,1714279584,6951964,7330100866,25149054392,16162955890,58856946684,5132411208,463948285528,240000024000,111193418,29707904288,(-5837151819),171838276,855401800]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr31,_fqr5,_fqr8,_fqr9,_fqr10,_fqr26,_fqr27,_fqr28,_fqr16,_fqr17],[4,10173531704,1714279584,6951964,7330100866,25149054392,16162955890,58856946684,463948285528,240000024000,111193418,29707904288,(-5837151819),171838276,5132411208,855401800]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr31,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr32,_fqr33,_fqr17],[4,10173531704,1714279584,6951964,7330100866,25149054392,16162955890,58856946684,5132411208,463948285528,240000024000,111193418,29707904288,(-5837151819),171838276,855401800]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr24,_fqr25,_fqr2,_fqr31,_fqr5,_fqr7,_fqr8,_fqr9,_fqr10,_fqr26,_fqr35,_fqr36,_fqr17],[4,10173531704,1714279584,6951964,7330100866,25149054392,16162955890,58856946684,5132411208,463948285528,240000024000,111193418,29707904288,5837151819,171838276,855401800]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr2,_fqr62,_fqr5,_fqr6,_fqr7,_fqr8,_fqr9,_fqr43,_fqr44,_fqr45,_fqr29,_fqr46,_fqr47],[2,5086765852,857139792,15681950962,5531680846,26321049576,3107423766,2566205604,231862949346,120000012000,85919138,(-239701229),3475982,427700900,11244498420,17389402642]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr2,_fqr5,_fqr7,_fqr48,_fqr43,_fqr44,_fqr45,_fqr29,_fqr49,_fqr50,_fqr51,_fqr52,_fqr53],[2,5086765852,857139792,27428479340,29428473342,2566205604,120000012000,85919138,2571423376,3475982,427700900,29819097706,11495513399,8137074654,11244498420,19632588053]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr2,_fqr5,_fqr7,_fqr48,_fqr11,_fqr54,_fqr43,_fqr45,_fqr29,_fqr49,_fqr51,_fqr52,_fqr55],[1,2543382926,428569896,6287263598,14714236671,1283102802,60000006000,7426976072,1285711688,42959569,1737991,213850450,(-4012940618),4068537327,5622249210,4068537327]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr24,_fqr61,_fqr2,_fqr5,_fqr8,_fqr9,_fqr56,_fqr11,_fqr42,_fqr54,_fqr43,_fqr16,_fqr17],[1,2543382926,428569896,1737991,5566652501,2274322980,14714236671,115931474673,60000006000,55596709,7426976072,4068537327,1285711688,42959569,1283102802,213850450]⟩,⟨[_fqr225,_fqr1,_fqr23,_fqr24,_fqr61,_fqr2,_fqr5,_fqr7,_fqr8,_fqr9,_fqr56,_fqr11,_fqr42,_fqr43,_fqr57,_fqr58],[1,2543382926,428569896,1737991,5566652501,2274322980,14714236671,1283102802,115931474673,60000006000,55596709,7426976072,4068537327,42959569,1285711688,213850450]⟩]
private theorem _fqk10:FQ.allOk 15 _fqc10=true:=by decide +kernel
@[reducible] private noncomputable def _fqc11:List FQ.C:=[⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr62,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr65,_fqr66,_fqr67],[1,149984257,7565531,1068634798,1068626799,1285575527,5421312181,378184040,397020723,122258864336,60000006000,3569597112,788762890,2447699412,11526881,66170104,1688928816]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr65,_fqr72,_fqr73,_fqr67],[12,1799811084,90786372,12823617576,12823521588,59913444064,9680510588,4764248676,1446537163600,720000072000,22265956912,9465154680,39656997160,138322572,1285575527,794041248,25409447900]⟩,⟨[_fqr59,_fqr45,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr27,_fqr75,_fqr14,_fqr73,_fqr67],[12,1799811084,12823617576,12823521588,59913444064,9680510588,4764248676,1446537163600,720000072000,22265956912,9465154680,39656997160,(-870607811),138322572,90786372,794041248,25409447900]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr80,_fqr27,_fqr75,_fqr81,_fqr82,_fqr73],[12,1799811084,90786372,12823617576,38232969488,59913444064,9680510588,4764248676,1446537163600,720000072000,22265956912,25409447900,(-870607811),138322572,14247549260,(-9465154680),794041248]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr80,_fqr27,_fqr75,_fqr83,_fqr84,_fqr73],[12,1799811084,90786372,12823617576,38232969488,59913444064,9680510588,4764248676,1446537163600,720000072000,22265956912,25409447900,(-870607811),138322572,(-11092497700),3155051560,794041248]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr27,_fqr75,_fqr85,_fqr86,_fqr67,_fqr73],[12,1799811084,90786372,12823617576,12823521588,59913444064,9680510588,4764248676,1446537163600,720000072000,22265956912,(-870607811),138322572,30191842480,9465154680,25409447900,794041248]⟩,⟨[_fqr59,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr88,_fqr89,_fqr13,_fqr73,_fqr67],[12,90786372,12823617576,12823521588,59913444064,9680510588,4764248676,1446537163600,720000072000,22265956912,9465154680,39656997160,1285575527,138322572,1799811084,794041248,25409447900]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr80,_fqr90,_fqr91,_fqr89,_fqr35,_fqr73],[4,599937028,30262124,2752192968,19197996888,23197984884,1588082892,495086401984,240000024000,20329333088,3155051560,3720632880,1522346224,9680510588,46107524,2041943607,264680416]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr80,_fqr90,_fqr91,_fqr93,_fqr29,_fqr73],[4,599937028,30262124,2752192968,19197996888,23197984884,1588082892,495086401984,240000024000,20329333088,3155051560,3720632880,1522346224,9680510588,1903621035,46107524,264680416]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr80,_fqr90,_fqr91,_fqr95,_fqr75,_fqr73],[4,599937028,30262124,2752192968,19197996888,23197984884,1588082892,495086401984,240000024000,20329333088,3155051560,3720632880,1522346224,9680510588,1903621035,46107524,264680416]⟩,⟨[_fqr59,_fqr1,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr130,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr132,_fqr133],[1,788762890,7461736847,5799496221,397020723,121109362871,60000006000,2420095647,2662237625,(-1903621035),1718921110,149984257,7565531,11526881,66170104,3730872423,2420127647]⟩,⟨[_fqr59,_fqr1,_fqr3,_fqr120,_fqr6,_fqr12,_fqr8,_fqr9,_fqr130,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr132,_fqr134],[1,788762890,24915144832,757887021,5799496221,397020723,118689267224,60000006000,6041606199,(-5282989609),1718921110,149984257,7565531,11526881,66170104,7110240997,14978361016]⟩,⟨[_fqr59,_fqr1,_fqr25,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr132,_fqr47,_fqr135],[1,788762890,242109978,4799499222,5799496221,397020723,118689267224,60000006000,516506612,1718921110,149984257,7565531,11526881,66170104,1310744776,5082333272,2420127647]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr12,_fqr48,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr139,_fqr49,_fqr51,_fqr140],[1,788762890,1068634798,4799499222,5799496221,397020723,60000006000,1827251388,1718921110,149984257,7565531,11526881,66170104,1310744776,5082333272,1310744776,3730872423]⟩,⟨[_fqr59,_fqr1,_fqr2,_fqr4,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr96,_fqr142,_fqr131,_fqr106,_fqr107,_fqr114,_fqr108],[15,11831443350,47064785926,363212967,75618231014,11374212301,5955310845,16029521970,1780339008360,900000090000,(-4353039055),15369074938,25783816650,2249763855,113482965,172903215,992551560]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr9,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr47,_fqr196],[12,9465154680,1799811084,12823617576,38232969488,59913444064,9680510588,4764248676,712135603344,7864468656,20627053320,(-870607811),90786372,138322572,794041248,22265956912,25409447900]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr62,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr65,_fqr66,_fqr67],[1,428569896,1737991,2218734271,2218726271,4204047797,13639927246,1074309425,1283102802,126543785826,60000006000,10612311153,2543382926,7515195999,42959569,213850450,5142846752]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr65,_fqr72,_fqr73,_fqr67],[12,5142838752,20855892,26624811252,26624715252,146862935764,29707904288,15397233624,1451260665160,720000072000,60082969084,30520595112,123814734364,515514828,4204047797,2566205400,78530352212]⟩,⟨[_fqr226,_fqr45,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr27,_fqr75,_fqr14,_fqr73,_fqr67],[12,5142838752,26624811252,26624715252,146862935764,29707904288,15397233624,1451260665160,720000072000,60082969084,30520595112,123814734364,(-2657503313),515514828,20855892,2566205400,78530352212]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr61,_fqr2,_fqr3,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr27,_fqr75,_fqr14,_fqr73,_fqr77,_fqr131],[2,5086765852,857139792,4437468542,4437452542,16162955890,17932959943,11495513399,2566205604,231862949346,120000012000,2829180790,85919138,3475982,427700900,19632588053,10627760862]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr80,_fqr27,_fqr75,_fqr81,_fqr82,_fqr73],[12,5142838752,20855892,26624811252,105155067464,146862935764,29707904288,15397233624,1451260665160,720000072000,60082969084,78530352212,(-2657503313),515514828,45284382152,(-30520595112),2566205400]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr80,_fqr27,_fqr75,_fqr83,_fqr84,_fqr73],[12,5142838752,20855892,26624811252,105155067464,146862935764,29707904288,15397233624,1451260665160,720000072000,60082969084,78530352212,(-2657503313),515514828,(-35110850448),10173531704,2566205400]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr27,_fqr75,_fqr85,_fqr86,_fqr67,_fqr73],[12,5142838752,20855892,26624811252,26624715252,146862935764,29707904288,15397233624,1451260665160,720000072000,60082969084,(-2657503313),515514828,93294139252,30520595112,78530352212,2566205400]⟩,⟨[_fqr226,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr16,_fqr88,_fqr89,_fqr13,_fqr73,_fqr67],[12,20855892,26624811252,26624715252,146862935764,29707904288,15397233624,1451260665160,720000072000,60082969084,30520595112,123814734364,4204047797,515514828,5142838752,2566205400,78530352212]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr80,_fqr90,_fqr91,_fqr89,_fqr35,_fqr73],[4,1714279584,6951964,3682777796,54856958680,58856946684,5132411208,523364094104,240000024000,59638195412,10173531704,11081990020,5192159288,29707904288,171838276,6352666647,855401800]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr80,_fqr90,_fqr91,_fqr93,_fqr29,_fqr73],[4,1714279584,6951964,3682777796,54856958680,58856946684,5132411208,523364094104,240000024000,59638195412,10173531704,11081990020,5192159288,29707904288,5837151819,171838276,855401800]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr64,_fqr80,_fqr90,_fqr91,_fqr95,_fqr75,_fqr73],[4,1714279584,6951964,3682777796,54856958680,58856946684,5132411208,523364094104,240000024000,59638195412,10173531704,11081990020,5192159288,29707904288,5837151819,171838276,855401800]⟩,⟨[_fqr226,_fqr1,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr63,_fqr130,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr132,_fqr133],[1,2543382926,22991018798,14714236671,1283102802,121564244398,60000006000,5632769725,9276779128,(-5837151819),5313880431,428569896,1737991,42959569,213850450,11495513399,7426976072]⟩,⟨[_fqr226,_fqr1,_fqr3,_fqr6,_fqr12,_fqr8,_fqr9,_fqr130,_fqr96,_fqr144,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr132,_fqr134],[2,5086765852,125271905391,29428473342,2566205604,231862949346,120000012000,33977885509,(-28798243001),849806055,10627760862,857139792,3475982,85919138,427700900,38415354051,75980886047]⟩,⟨[_fqr226,_fqr1,_fqr25,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr132,_fqr47,_fqr135],[1,2543382926,1849803056,13714239670,14714236671,1283102802,115931474673,60000006000,1589824253,5313880431,428569896,1737991,42959569,213850450,4068537327,14909548853,7426976072]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr96,_fqr131,_fqr102,_fqr104,_fqr114,_fqr105,_fqr139,_fqr49,_fqr51],[2,5086765852,4437468542,4437452542,17932959943,11495513399,2566205604,120000012000,11316723160,10627760862,857139792,3475982,85919138,427700900,19632588053,(-16162955890),8137074654]⟩,⟨[_fqr226,_fqr1,_fqr2,_fqr31,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr96,_fqr142,_fqr131,_fqr106,_fqr107,_fqr114,_fqr108],[6,15260297556,52577533732,10932028209,73431467882,14853952144,7698616812,13312405626,695588848038,360000036000,(-5315006626),15020742271,31883282586,2571419376,10427946,257757414,1283102700]⟩]
private theorem _fqk11:FQ.allOk 16 _fqc11=true:=by decide +kernel
@[reducible] private noncomputable def _fqc12:List FQ.C:=[⟨[_fqr226,_fqr1,_fqr45,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr9,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr47,_fqr196],[12,30520595112,5142838752,26624811252,105155067464,146862935764,29707904288,15397233624,695588848038,24411223962,63766565172,(-2657503313),20855892,515514828,2566205400,60082969084,78530352212]⟩]
private theorem _fqk12:FQ.allOk 16 _fqc12=true:=by decide +kernel
@[reducible] private noncomputable def _fqc13:List FQ.C:=[⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr16,_fqr70,_fqr65,_fqr66,_fqr71],[4,599937028,30262124,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3155051560,6443146280,418456421,46107524,264680416,5081889580]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr16,_fqr70,_fqr65,_fqr73,_fqr71],[4,599937028,30262124,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3155051560,6443146280,418456421,46107524,264680416,5081889580]⟩,⟨[_fqr59,_fqr45,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr16,_fqr27,_fqr75,_fqr14,_fqr73,_fqr71,_fqr76],[2,299968514,2137269596,6896076746,10247531593,1351460849,794041446,251655003892,120000012000,4758823148,1577525780,7657329856,(-276080093),23053762,15131062,132340208,4758823148,5544695895]⟩,⟨[_fqr59,_fqr45,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr64,_fqr27,_fqr75,_fqr14,_fqr73,_fqr71,_fqr77],[2,299968514,2137269596,3067411818,2898506708,930158220,8333199129,3265793313,794041446,237378534448,120000012000,1577525780,681086139,23053762,15131062,132340208,930158220,4026966425]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr27,_fqr75,_fqr85,_fqr86,_fqr71,_fqr73],[4,599937028,30262124,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,556778993,46107524,3288094720,3155051560,5081889580,264680416]⟩,⟨[_fqr59,_fqr60,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr16,_fqr90,_fqr89,_fqr32,_fqr13,_fqr73,_fqr71],[28,211834868,7742990764,74366290864,132376050512,30009843676,11116580244,3390097353008,1680000168000,22265956912,22085360920,18487483664,22178783580,322752668,711316589,4199559196,1852762912,22265956912]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr13,_fqr97,_fqr109,_fqr98,_fqr110,_fqr101],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,6352361975,69161286,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr109,_fqr98,_fqr110,_fqr102,_fqr14,_fqr103],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,69161286,6352361975,899905542,45393186,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr109,_fqr98,_fqr110,_fqr102,_fqr104,_fqr105],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,69161286,6352361975,899905542,45393186,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr109,_fqr98,_fqr110,_fqr106,_fqr107,_fqr108],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,69161286,6352361975,899905542,45393186,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr13,_fqr97,_fqr98,_fqr110,_fqr109,_fqr101],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr113,_fqr102,_fqr14,_fqr111,_fqr110,_fqr103],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,899905542,45393186,69161286,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr113,_fqr102,_fqr111,_fqr110,_fqr104,_fqr105],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,899905542,69161286,6352361975,45393186,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr113,_fqr111,_fqr110,_fqr106,_fqr107,_fqr108],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,69161286,6352361975,899905542,45393186,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr110,_fqr109,_fqr101],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr110,_fqr113,_fqr103],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr110,_fqr109,_fqr101],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr110,_fqr113,_fqr103],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr120,_fqr5,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr110,_fqr121,_fqr105,_fqr122,_fqr123],[1,788762890,7219594869,5082333272,5799496221,397020723,118689267224,60000006000,18044743878,(-1903621035),149984257,7565531,11526881,4940916247,4940916247,66170104,6150960071,2420127647]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr121,_fqr114,_fqr110,_fqr106,_fqr107,_fqr108],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),6352361975,69161286,6352361975,899905542,45393186,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr110,_fqr109,_fqr101],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr110,_fqr113,_fqr103],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr110,_fqr121,_fqr105],[6,4732577340,6411808788,6411760794,29956722032,4840255294,2382124338,723268581800,360000036000,11132978456,15095921240,(-1741215622),899905542,45393186,69161286,6352361975,6352361975,397020624]⟩,⟨[_fqr59,_fqr1,_fqr60,_fqr3,_fqr120,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr130,_fqr168,_fqr169,_fqr170,_fqr32,_fqr13,_fqr171,_fqr73],[12,9465154680,90786372,128335954056,9094644252,12712026676,4764248676,1424271206688,720000072000,36254874656,15617346412,28440963988,65976476240,(-28440963988),14865632227,1799811084,138322572,794041248]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr60,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr168,_fqr170,_fqr176,_fqr17,_fqr103],[4,3155051560,599937028,30262124,9356396776,161217524,14002645636,646260864,1588082892,476695467488,240000024000,646132864,3288094720,4274539192,(-5081889580),556778993,46107524,264680416]⟩,⟨[_fqr59,_fqr1,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr168,_fqr170,_fqr177,_fqr13,_fqr97,_fqr178,_fqr105],[4,3155051560,9356396776,161217524,14002645636,646260864,1588082892,476695467488,240000024000,646132864,3288094720,4274539192,(-5081889580),556778993,599937028,30262124,46107524,264680416]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr61,_fqr3,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr168,_fqr170,_fqr179,_fqr14,_fqr180,_fqr101,_fqr181],[4,3155051560,599937028,18066532688,27584146988,3999987996,1588082892,503309527796,240000024000,9517486300,31357285048,9598998444,(-19116484744),2895878187,30262124,46107524,264680416,23390991940]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr25,_fqr2,_fqr5,_fqr6,_fqr12,_fqr69,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr47,_fqr183],[36,28395464040,5399433252,11542595452,104212950256,174497353088,34284510868,14292746028,15728937312,(-15728937312),30423285336,9666119,272359116,414967716,2382123744,50013448180,30097017008,2160000216000]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr25,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr47,_fqr184],[4,3155051560,599937028,20329461088,19197996888,23197984884,1588082892,474757068896,240000024000,9680510588,26236705616,(-1903621035),30262124,46107524,264680416,24604000280,20329333088,9680510588]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr47,_fqr197],[28,22085360920,4199559196,97600815688,131407482600,30978411588,11116580244,1661649741136,18350426864,(-12585830324),22958130432,2163858549,211834868,322752668,1852762912,55093434992,30977515588,12585830324]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr2,_fqr5,_fqr12,_fqr48,_fqr130,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr49,_fqr198,_fqr51],[4,3155051560,599937028,39527457976,23197984884,1588082892,240000024000,20329461088,9680510588,26236705616,(-1903621035),30262124,46107524,264680416,24604000280,(-128000),9680510588,5242979104]⟩,⟨[_fqr59,_fqr1,_fqr60,_fqr61,_fqr2,_fqr68,_fqr5,_fqr12,_fqr69,_fqr199,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr183],[12,9465154680,90786372,521617436,20687990244,2621489552,69593954652,4764248676,5242979104,12302000140,29041531764,29502116288,(-5710863105),1799811084,138322572,794041248,55745020160,720000072000]⟩]
private theorem _fqk13:FQ.allOk 17 _fqc13=true:=by decide +kernel
@[reducible] private noncomputable def _fqc14:List FQ.C:=[⟨[_fqr59,_fqr1,_fqr60,_fqr5,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr206,_fqr207,_fqr208,_fqr209],[2,1577525780,15131062,11598992442,794041446,118689267224,1310744776,12261228070,27960298360,(-5872360729),299968514,23053762,132340208,5365167322,7461728848,4799499222,19682200846,14882717622]⟩,⟨[_fqr59,_fqr1,_fqr60,_fqr2,_fqr68,_fqr5,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr207,_fqr210],[8,6310103120,60524248,29846915392,7380248700,46395969768,3176165784,474757068896,5242979104,(-3105709508),7539949864,740805803,1199874056,92215048,529360832,36384126984,4274539192,18192191492]⟩,⟨[_fqr59,_fqr1,_fqr60,_fqr61,_fqr2,_fqr68,_fqr5,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr210],[1,788762890,7565531,1068634798,4799499222,655372388,5799496221,397020723,59344633612,655372388,(-655372388),408176334,292969750,149984257,11526881,66170104,5082333272,3075500035]⟩,⟨[_fqr59,_fqr1,_fqr60,_fqr25,_fqr5,_fqr12,_fqr48,_fqr9,_fqr130,_fqr199,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr218],[12,9465154680,90786372,20166372808,69593954652,4764248676,712135603344,7864468656,2905415724,20166468796,44770469076,29502116288,(-5710863105),1799811084,138322572,794041248,58082583540,15728937312]⟩,⟨[_fqr59,_fqr1,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr48,_fqr170,_fqr219,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr49,_fqr198,_fqr51],[12,9465154680,90786372,12823617576,32989990384,69593954652,4764248676,720000072000,4437531484,24604000280,29502116288,(-5710863105),1799811084,138322572,794041248,(-37428001856),4437531484,15728937312]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr170,_fqr219,_fqr131,_fqr95,_fqr220,_fqr73],[84,66256082760,12598677588,635504604,56774852660,197939462316,487157682564,33349740732,9975681696768,5040000504000,1927749984,32990470372,97043661132,106247061216,206514814016,39976041735,968258004,5558288736]⟩,⟨[_fqr59,_fqr1,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr170,_fqr219,_fqr131,_fqr75,_fqr222,_fqr73],[84,66256082760,12598677588,635504604,56774852660,197939462316,487157682564,33349740732,9975681696768,5040000504000,1927749984,32990470372,97043661132,106247061216,206514814016,968258004,39976041735,5558288736]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr168,_fqr170,_fqr219,_fqr223,_fqr82,_fqr178,_fqr224],[42,6299338794,317752302,1736731840,98969731158,163626757812,16674870366,4987840848384,2520000252000,963874992,3169887941,39976041735,(-31430252904),13147488873,(-36473412332),(-33128041380),484129002,2779144368]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr168,_fqr170,_fqr219,_fqr83,_fqr84,_fqr178,_fqr224],[42,6299338794,317752302,1736731840,98969731158,163626757812,16674870366,4987840848384,2520000252000,963874992,3169887941,39976041735,(-31430252904),13147488873,(-25430731872),11042680460,484129002,2779144368]⟩,⟨[_fqr59,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr168,_fqr170,_fqr219,_fqr85,_fqr86,_fqr178,_fqr224],[42,6299338794,317752302,1736731840,98969731158,163626757812,16674870366,4987840848384,2520000252000,963874992,3169887941,39976041735,(-31430252904),13147488873,3345370952,33128041380,484129002,2779144368]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr64,_fqr16,_fqr70,_fqr65,_fqr66,_fqr71],[20,8571397920,34759820,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50867658520,101650754324,6081645707,859191380,4277009000,78530352212]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr64,_fqr16,_fqr70,_fqr65,_fqr73,_fqr71],[20,8571397920,34759820,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50867658520,101650754324,6081645707,859191380,4277009000,78530352212]⟩,⟨[_fqr226,_fqr45,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr16,_fqr27,_fqr75,_fqr14,_fqr73,_fqr71,_fqr76],[4,1714279584,8874937084,41200816864,52028875776,6828070908,5132411208,560703634032,240000024000,32325911780,10173531704,53569833540,(-2423116365),171838276,6951964,855401800,32325911780,41549603344]⟩,⟨[_fqr226,_fqr45,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr27,_fqr75,_fqr14,_fqr73,_fqr71,_fqr223,_fqr82],[20,8571397920,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,8659219847,859191380,34759820,4277009000,78530352212,(-101650754324),(-50867658520)]⟩,⟨[_fqr226,_fqr45,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr27,_fqr75,_fqr14,_fqr73,_fqr71,_fqr83,_fqr84],[60,25714193760,133124056260,368714632896,13706563428,235591056636,655784326608,227069873652,76986168120,6955888480380,3600000360000,25977659541,2577574140,104279460,12831027000,235591056636,(-254084604452),50867658520]⟩,⟨[_fqr226,_fqr45,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr27,_fqr75,_fqr14,_fqr73,_fqr71,_fqr85,_fqr86],[20,8571397920,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,8659219847,859191380,34759820,4277009000,78530352212,50783095804,50867658520]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr27,_fqr75,_fqr85,_fqr86,_fqr71,_fqr73],[20,8571397920,34759820,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,8659219847,859191380,50783095804,50867658520,78530352212,4277009000]⟩,⟨[_fqr226,_fqr60,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr130,_fqr227,_fqr90,_fqr88,_fqr89,_fqr13,_fqr73,_fqr71],[2,3475982,19954320717,23795703617,4906629251,2566205604,240174441861,120000012000,2770497505,5086765852,4517521301,726140474,8228849369,359948461,85919138,857139792,427700900,2770497505]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr13,_fqr97,_fqr109,_fqr98,_fqr110,_fqr101],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,19632588053,257757414,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr109,_fqr98,_fqr110,_fqr102,_fqr14,_fqr103],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,257757414,19632588053,2571419376,10427946,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr109,_fqr98,_fqr110,_fqr102,_fqr104,_fqr105],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,257757414,19632588053,2571419376,10427946,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr109,_fqr98,_fqr110,_fqr106,_fqr107,_fqr108],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,257757414,19632588053,2571419376,10427946,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr13,_fqr97,_fqr98,_fqr110,_fqr109,_fqr101],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr113,_fqr102,_fqr14,_fqr111,_fqr110,_fqr103],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,2571419376,10427946,257757414,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr113,_fqr102,_fqr111,_fqr110,_fqr104,_fqr105],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,2571419376,257757414,19632588053,10427946,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr113,_fqr111,_fqr110,_fqr106,_fqr107,_fqr108],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,257757414,19632588053,2571419376,10427946,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr110,_fqr109,_fqr101],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr110,_fqr113,_fqr103],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr110,_fqr109,_fqr101],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr110,_fqr113,_fqr103],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr120,_fqr5,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr110,_fqr121,_fqr105,_fqr122,_fqr123],[2,5086765852,38694018790,29819097706,29428473342,2566205604,231862949346,120000012000,103867393230,(-11674303638),857139792,3475982,85919138,28623788523,28623788523,427700900,34256550248,14853952144]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr121,_fqr114,_fqr110,_fqr106,_fqr107,_fqr108],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),19632588053,257757414,19632588053,2571419376,10427946,1283102700]⟩]
private theorem _fqk14:FQ.allOk 17 _fqc14=true:=by decide +kernel
@[reducible] private noncomputable def _fqc15:List FQ.C:=[⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr110,_fqr109,_fqr101],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr110,_fqr113,_fqr103],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr110,_fqr121,_fqr105],[6,15260297556,13312405626,13312357626,73431467882,14853952144,7698616812,725630332580,360000036000,30041484542,46647069626,(-5315006626),2571419376,10427946,257757414,19632588053,19632588053,1283102700]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr3,_fqr68,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr130,_fqr168,_fqr169,_fqr170,_fqr32,_fqr13,_fqr171,_fqr73],[4,10173531704,6951964,95182782468,1699612110,11035698836,5132411208,463725898692,240000024000,29964950344,15035686840,23910623924,49520827958,(-25610236034),11636009561,1714279584,171838276,855401800]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr60,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr168,_fqr170,_fqr176,_fqr17,_fqr103],[20,50867658520,8571397920,34759820,122904877632,4568854476,34155666792,174220090116,31315272464,25662056040,2318629493460,1200000120000,50783095804,44374685420,(-78530352212),8659219847,859191380,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr168,_fqr170,_fqr177,_fqr13,_fqr97,_fqr178,_fqr105],[20,50867658520,122904877632,4568854476,34155666792,174220090116,31315272464,25662056040,2318629493460,1200000120000,50783095804,44374685420,(-78530352212),8659219847,8571397920,34759820,859191380,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr61,_fqr3,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr168,_fqr170,_fqr179,_fqr14,_fqr180,_fqr101,_fqr181],[4,10173531704,1714279584,42898896560,75224776340,3999988004,5132411208,539173061868,240000024000,25149054392,83899545740,27428479340,(-52577533732),7877087851,6951964,171838276,855401800,61452438816]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr25,_fqr2,_fqr5,_fqr6,_fqr12,_fqr69,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr47,_fqr183],[12,30520595112,5142838752,24781958780,94305634592,141438219328,35132620724,15397233624,16274149308,(-16274149308),31218266556,54854905,20855892,515514828,2566205400,51406770032,22109954032,720000072000]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr25,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr47,_fqr184],[4,10173531704,1714279584,66815020800,54856958680,58856946684,5132411208,463725898692,240000024000,29707904288,80671330300,(-5837151819),6951964,171838276,855401800,75689957884,59638195412,29707904288]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr47,_fqr197],[4,10173531704,1714279584,39995074008,44010927068,14846019616,5132411208,231862949346,8137074654,(-7415077280),6425367164,1585857989,6951964,171838276,855401800,23705091644,7669194228,7415077280]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr2,_fqr5,_fqr12,_fqr48,_fqr130,_fqr170,_fqr131,_fqr179,_fqr14,_fqr180,_fqr101,_fqr182,_fqr49,_fqr198,_fqr51],[4,10173531704,1714279584,121671979480,58856946684,5132411208,240000024000,66815020800,29707904288,80671330300,(-5837151819),6951964,171838276,855401800,75689957884,(-7176825388),29707904288,16274149308]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr25,_fqr2,_fqr5,_fqr12,_fqr69,_fqr199,_fqr170,_fqr219,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr183],[12,30520595112,20855892,3083093036,59173013868,176570840052,15397233624,16274149308,29707904288,72849563556,16274149308,90634075132,(-17511455457),5142838752,515514828,2566205400,97543839696,720000072000]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr5,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr207,_fqr181,_fqr208,_fqr209],[4,10173531704,6951964,58856946684,5132411208,231862949346,8137074654,27428479340,76112480404,(-12124415417),1714279584,171838276,855401800,32209716072,27428479340,45982021596,25149054392,89684650244]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr61,_fqr2,_fqr68,_fqr5,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr210],[8,20347063408,13903928,17749874168,109713917360,16274149308,117713893368,10264822416,463725898692,16274149308,(-16274149308),9962744832,7248185833,3428559168,343676552,1710803600,119276390824,75689957884]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr25,_fqr2,_fqr5,_fqr12,_fqr48,_fqr9,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr206,_fqr182],[4,10173531704,6951964,7399212224,54856958680,58856946684,5132411208,231862949346,8137074654,14853952144,50963426012,(-5837151819),1714279584,171838276,855401800,59638195412,14853952144,31128101452]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr25,_fqr2,_fqr5,_fqr12,_fqr48,_fqr9,_fqr199,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr47,_fqr243],[12,30520595112,20855892,19357242344,26624715252,176570840052,15397233624,695588848038,24411223962,45982053596,137946160788,155730672364,(-17511455457),5142838752,515514828,2566205400,178914586236,48822447924]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr48,_fqr170,_fqr219,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr49,_fqr198,_fqr51],[12,30520595112,20855892,26624811252,88880918156,176570840052,15397233624,720000072000,13433754980,75689957884,90634075132,(-17511455457),5142838752,515514828,2566205400,(-123845245300),13433754980,48822447924]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr170,_fqr219,_fqr131,_fqr95,_fqr220,_fqr73],[84,213644165784,35999871264,145991244,75962188444,511754936772,1235995880364,107780635368,9787369488912,5040000504000,16375205460,110411490320,314859265500,309006724548,634438525924,122580188199,3608603796,17963437800]⟩,⟨[_fqr226,_fqr1,_fqr45,_fqr60,_fqr61,_fqr2,_fqr5,_fqr12,_fqr8,_fqr9,_fqr69,_fqr199,_fqr170,_fqr219,_fqr131,_fqr75,_fqr222,_fqr73],[84,213644165784,35999871264,145991244,75962188444,511754936772,1235995880364,107780635368,9787369488912,5040000504000,16375205460,110411490320,314859265500,309006724548,634438525924,3608603796,122580188199,17963437800]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr199,_fqr168,_fqr170,_fqr219,_fqr223,_fqr82,_fqr178,_fqr224],[24,10285677504,41711784,146800524987,28502704738,237458939821,24408903373,30794467248,2782355392152,1440000144000,7612704049,45636918455,(-51301511046),19411471290,(-66561898168),(-61041190224),1031029656,5132410800]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr199,_fqr168,_fqr170,_fqr219,_fqr83,_fqr84,_fqr178,_fqr224],[24,10285677504,41711784,146800524987,28502704738,237458939821,24408903373,30794467248,2782355392152,1440000144000,7612704049,45636918455,(-51301511046),19411471290,(-46214834760),20347063408,1031029656,5132410800]⟩,⟨[_fqr226,_fqr45,_fqr60,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr199,_fqr168,_fqr170,_fqr219,_fqr85,_fqr86,_fqr178,_fqr224],[24,10285677504,41711784,146800524987,28502704738,237458939821,24408903373,30794467248,2782355392152,1440000144000,7612704049,45636918455,(-51301511046),19411471290,5520707944,61041190224,1031029656,5132410800]⟩]
private theorem _fqk15:FQ.allOk 17 _fqc15=true:=by decide +kernel
@[reducible] private noncomputable def _fqc16:List FQ.C:=[⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr13,_fqr97,_fqr98,_fqr99,_fqr100,_fqr101],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr102,_fqr14,_fqr103],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,46107524,1270472395,599937028,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr102,_fqr104,_fqr105],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,46107524,1270472395,599937028,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr106,_fqr107,_fqr108],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,46107524,1270472395,599937028,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr3,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr102,_fqr14,_fqr103],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,490002737636,240000024000,5081889580,3288094720,2227115972,1270472395,46107524,1270472395,599937028,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr99,_fqr100,_fqr101],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr99,_fqr112,_fqr103],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr112,_fqr102,_fqr111,_fqr99,_fqr104,_fqr105],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,599937028,46107524,1270472395,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr112,_fqr111,_fqr99,_fqr106,_fqr107,_fqr108],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,46107524,1270472395,599937028,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr3,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr99,_fqr100,_fqr101],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,490002737636,240000024000,5081889580,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr99,_fqr100,_fqr101],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr99,_fqr112,_fqr103],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr99,_fqr115,_fqr105],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr115,_fqr114,_fqr99,_fqr106,_fqr107,_fqr108],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,46107524,1270472395,599937028,30262124,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr115,_fqr102,_fqr104,_fqr114,_fqr99,_fqr105],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,1270472395,599937028,30262124,46107524,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr99,_fqr100,_fqr101],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr99,_fqr112,_fqr103],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr99,_fqr115,_fqr105],[4,3155051560,4274539192,9356396776,4435756716,18277184828,4920800056,1588082892,476695467488,240000024000,646132864,3288094720,2227115972,599937028,30262124,46107524,1270472395,1270472395,264680416]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr141,_fqr96,_fqr142,_fqr116,_fqr117,_fqr131,_fqr114,_fqr99,_fqr108],[3,2366288670,582085761,5674025435,14348161864,3050326799,1191062169,364363412673,180000018000,1890597456,2623818633,389790493,577547582,449952771,22696593,1375568418,34580643,472649364,198510312]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr96,_fqr142,_fqr150,_fqr151,_fqr81,_fqr152,_fqr149,_fqr110,_fqr153,_fqr82],[3,1583610867,7611418538,14978361016,2420127647,1191062169,1622293527,356067801672,180000018000,(-870607811),2783244614,449952771,22696593,1103173008,198510312,34580643,869669988,103741929,(-2366288670)]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr96,_fqr150,_fqr151,_fqr152,_fqr149,_fqr110,_fqr153,_fqr83,_fqr84,_fqr47,_fqr154],[6,6411808788,6411760794,29956722032,4840255294,2382124338,712135603344,360000036000,(-1741215622),899905542,45393186,397020624,69161286,6144878117,207483858,(-628820236),1577525780,11132978456,4405538141]⟩,⟨[_fqr59,_fqr2,_fqr31,_fqr4,_fqr5,_fqr12,_fqr8,_fqr9,_fqr141,_fqr96,_fqr151,_fqr152,_fqr149,_fqr153,_fqr83,_fqr84,_fqr47,_fqr155,_fqr156],[6,7449452946,3457819799,2420127647,34796977326,2382124338,718547412132,360000036000,6411808788,(-1741215622),45393186,397020624,69161286,207483858,(-628820236),1577525780,30493999632,899905542,839434434]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr96,_fqr150,_fqr151,_fqr152,_fqr149,_fqr110,_fqr153,_fqr83,_fqr84,_fqr49,_fqr51,_fqr154],[6,6411808788,6411760794,29956722032,4840255294,2382124338,360000036000,(-1741215622),899905542,45393186,397020624,69161286,6144878117,207483858,(-628820236),1577525780,11132978456,7864468656,4405538141]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr96,_fqr151,_fqr152,_fqr149,_fqr153,_fqr83,_fqr84,_fqr49,_fqr51,_fqr157,_fqr155,_fqr156],[3,3205904394,9350758514,14978361016,2420127647,1191062169,180000018000,(-870607811),22696593,198510312,34580643,103741929,(-314410118),788762890,5566489228,3932234328,6144878117,449952771,419717217]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr64,_fqr96,_fqr142,_fqr150,_fqr151,_fqr152,_fqr149,_fqr110,_fqr153,_fqr86],[3,1583610867,7611418538,14978361016,2420127647,1191062169,1622293527,356067801672,180000018000,1263115662,(-870607811),2783244614,449952771,22696593,198510312,34580643,869669988,103741929,1103173008]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr13,_fqr97,_fqr98,_fqr99,_fqr100,_fqr101],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr102,_fqr14,_fqr103],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,859191380,19632588053,8571397920,34759820,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr102,_fqr104,_fqr105],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,859191380,19632588053,8571397920,34759820,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr100,_fqr98,_fqr99,_fqr106,_fqr107,_fqr108],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,859191380,19632588053,8571397920,34759820,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr99,_fqr100,_fqr101],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr14,_fqr111,_fqr99,_fqr112,_fqr103],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr112,_fqr102,_fqr111,_fqr99,_fqr104,_fqr105],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,8571397920,859191380,19632588053,34759820,4277009000]⟩]
private theorem _fqk16:FQ.allOk 18 _fqc16=true:=by decide +kernel
@[reducible] private noncomputable def _fqc17:List FQ.C:=[⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr112,_fqr111,_fqr99,_fqr106,_fqr107,_fqr108],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,859191380,19632588053,8571397920,34759820,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr99,_fqr100,_fqr101],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr99,_fqr112,_fqr103],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr102,_fqr104,_fqr114,_fqr99,_fqr115,_fqr105],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr115,_fqr114,_fqr99,_fqr106,_fqr107,_fqr108],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,859191380,19632588053,8571397920,34759820,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr115,_fqr102,_fqr104,_fqr114,_fqr99,_fqr105],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,19632588053,8571397920,34759820,859191380,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr99,_fqr100,_fqr101],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr99,_fqr112,_fqr103],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr16,_fqr96,_fqr106,_fqr107,_fqr114,_fqr99,_fqr115,_fqr105],[20,50867658520,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50783095804,34636879388,8571397920,34759820,859191380,19632588053,19632588053,4277009000]⟩,⟨[_fqr226,_fqr1,_fqr2,_fqr31,_fqr68,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr96,_fqr142,_fqr116,_fqr117,_fqr131,_fqr114,_fqr99,_fqr108],[2,5086765852,15230869180,201546307,3442463096,23329668262,6098805080,2566205604,4437468542,231862949346,120000012000,523306522,2711938693,857139792,3475982,3742834670,85919138,860615774,427700900]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr141,_fqr96,_fqr142,_fqr150,_fqr151,_fqr81,_fqr152,_fqr149,_fqr110,_fqr153,_fqr82],[6,910621719,28333099897,73431467882,14853952144,7698616812,707990631945,360000036000,12401783907,(-5315006626),15020742271,2571419376,10427946,7062314826,1283102700,257757414,5148052722,773272242,(-15260297556)]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr96,_fqr150,_fqr151,_fqr152,_fqr149,_fqr110,_fqr153,_fqr83,_fqr84,_fqr47,_fqr154],[6,13312405626,13312357626,73431467882,14853952144,7698616812,695588848038,360000036000,(-5315006626),2571419376,10427946,1283102700,257757414,18859315811,773272242,(-1975548974),5086765852,30041484542,13711263089]⟩,⟨[_fqr226,_fqr2,_fqr31,_fqr4,_fqr5,_fqr12,_fqr8,_fqr9,_fqr141,_fqr96,_fqr151,_fqr152,_fqr149,_fqr153,_fqr83,_fqr84,_fqr47,_fqr155,_fqr156],[3,11432315739,8489624962,3713488036,44142710013,3849308406,354450626832,180000018000,6656202813,(-2657503313),5213973,641551350,128878707,386636121,(-987774487),2543382926,44728646559,1285709688,1288316673]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr96,_fqr150,_fqr151,_fqr152,_fqr149,_fqr110,_fqr153,_fqr83,_fqr84,_fqr49,_fqr51,_fqr154],[6,13312405626,13312357626,73431467882,14853952144,7698616812,360000036000,(-5315006626),2571419376,10427946,1283102700,257757414,18859315811,773272242,(-1975548974),5086765852,30041484542,24411223962,13711263089]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr48,_fqr96,_fqr151,_fqr152,_fqr149,_fqr153,_fqr83,_fqr84,_fqr49,_fqr51,_fqr157,_fqr155,_fqr156],[3,6656202813,25515494624,36715733941,7426976072,3849308406,180000018000,(-2657503313),5213973,641551350,128878707,386636121,(-987774487),2543382926,15020742271,12205611981,18859315811,1285709688,1288316673]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr64,_fqr96,_fqr142,_fqr150,_fqr151,_fqr152,_fqr149,_fqr110,_fqr153,_fqr86],[6,910621719,40734883804,73431467882,14853952144,7698616812,12401783907,695588848038,360000036000,8197982730,(-5315006626),15020742271,2571419376,10427946,1283102700,257757414,5148052722,773272242,7062314826]⟩]
private theorem _fqk17:FQ.allOk 18 _fqc17=true:=by decide +kernel
@[reducible] private noncomputable def _fqc18:List FQ.C:=[⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr69,_fqr16,_fqr96,_fqr116,_fqr117,_fqr118,_fqr114,_fqr99,_fqr119,_fqr108],[6,4732577340,6411808788,10192955706,28696323728,6100653598,2382124338,725789378408,360000036000,2310190328,3781194912,10054328024,779580986,899905542,45393186,3201366215,69161286,945298728,3201366215,397020624]⟩,⟨[_fqr59,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr69,_fqr16,_fqr96,_fqr116,_fqr117,_fqr114,_fqr119,_fqr99,_fqr118,_fqr105],[6,4732577340,6411808788,10192955706,28696323728,6100653598,2382124338,725789378408,360000036000,2310190328,3781194912,10054328024,779580986,899905542,45393186,69161286,3201366215,945298728,3201366215,397020624]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr69,_fqr64,_fqr144,_fqr97,_fqr116,_fqr117,_fqr81,_fqr145,_fqr146,_fqr99,_fqr147],[4,4274539192,8242838790,4435756716,19390742814,3807242070,1588082892,476695467488,240000024000,646132864,3155051560,1113557986,27410161,599937028,2851963,6443146280,264680416,46107524,1132149823,138322572]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr69,_fqr64,_fqr96,_fqr116,_fqr117,_fqr81,_fqr145,_fqr146,_fqr99,_fqr119],[3,2858826197,7031638546,2550430660,13818801032,3579687631,1191062169,347078197,358852549548,180000018000,928249292,2366288670,1448512157,449952771,22696593,4581852960,198510312,34580643,869669988,103741929]⟩,⟨[_fqr59,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr69,_fqr64,_fqr96,_fqr142,_fqr116,_fqr117,_fqr81,_fqr148,_fqr149,_fqr119,_fqr99],[3,1583610867,7227157676,14209839292,3188649371,1191062169,1622293527,362984497188,180000018000,2305565172,2366288670,666435637,93418580,449952771,22696593,3408738180,198510312,34580643,397020624,576391293]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr69,_fqr16,_fqr96,_fqr116,_fqr117,_fqr118,_fqr114,_fqr99,_fqr119,_fqr108],[2,5086765852,4437468542,7879915638,23329668262,6098805080,2566205604,244171752924,120000012000,1981414290,3442463096,10959072414,523306522,857139792,3475982,3675476771,85919138,860615774,3675476771,427700900]⟩,⟨[_fqr226,_fqr1,_fqr61,_fqr2,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr63,_fqr69,_fqr16,_fqr96,_fqr116,_fqr117,_fqr114,_fqr119,_fqr99,_fqr118,_fqr105],[2,5086765852,4437468542,7879915638,23329668262,6098805080,2566205604,244171752924,120000012000,1981414290,3442463096,10959072414,523306522,857139792,3475982,85919138,3675476771,860615774,3675476771,427700900]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr3,_fqr68,_fqr5,_fqr6,_fqr12,_fqr8,_fqr9,_fqr64,_fqr96,_fqr13,_fqr97,_fqr116,_fqr81,_fqr145,_fqr146,_fqr99,_fqr147],[20,44374685420,122904877632,4568854476,78530352212,218594775536,75689957884,25662056040,2318629493460,1200000120000,50867658520,34636879388,70402007,34759820,8500995913,101650754324,4277009000,859191380,17055013913,2577574140]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr69,_fqr64,_fqr96,_fqr116,_fqr117,_fqr81,_fqr145,_fqr146,_fqr99,_fqr119],[3,4957062742,18651424328,9003503765,33283698793,10859011220,3849308406,1699140071,351672229056,180000018000,1292601679,7630148778,4206566983,1285709688,5213973,13827262857,641551350,128878707,2574026361,386636121]⟩,⟨[_fqr226,_fqr61,_fqr2,_fqr68,_fqr5,_fqr6,_fqr12,_fqr143,_fqr8,_fqr9,_fqr69,_fqr64,_fqr96,_fqr116,_fqr117,_fqr81,_fqr148,_fqr149,_fqr119,_fqr99],[1,257850680,6416356238,212160787,11492995855,3221240816,1283102802,1960883591,122005231440,60000006000,2024585589,2543382926,605329813,428569896,1737991,3413798847,213850450,42959569,427700900,559186594]⟩,⟨[_fqr226,_fqr1,_fqr60,_fqr3,_fqr5,_fqr12,_fqr48,_fqr9,_fqr234,_fqr130,_fqr199,_fqr170,_fqr131,_fqr200,_fqr13,_fqr29,_fqr73,_fqr235,_fqr236,_fqr237],[172,437461863272,298934452,1124226058734,2530848707412,220693681944,9970106821878,349894210122,38613675602,3688668461450,1580046479902,5012806298624,4619414111772,(-873558597257),73714022112,7389045868,36782277400,62256106904,38613675602,62256106904]⟩]
private theorem _fqk18:FQ.allOk 19 _fqc18=true:=by decide +kernel
end _FQCerts

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
theorem pay71ScoreEarly60x117z10:MixRules62 .aux 16 ⟨10598995443,4799499222,-5082333272,1903621035,1827251388,-1750952677,-516506612,0,788762890,682317879,0,60000006000,-1718921110,397020723,149984257,7565531,11526881⟩ 66170104:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.so h.cz un ut ezr kz z0x1 z0x2 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.so un ut ezr kz z0x1 z0x2 z0x3 d0x3 d0x4)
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1 d0x1)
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
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 6 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz un ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so un ut ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz un ut ez kz kwz z0x1 d0x0 d0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x1 d1x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x1 d0x0 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x2 d1x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 20 z0x0 d0x0)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 2 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0)
     ·rcases step53 w (14) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 2 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d1x2 d2x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut cm z0x0 z0x1 d0x0 d1x2 d2x0 d3x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d1x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d1x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv gr z0x0 z0x1 d0x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv gr z0x0 z0x1 d1x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d2x0)
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 d1x0 d1x1 d2x0 d3x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av z0x0 z0x1 d1x0 d1x1 d2x0 d3x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d3x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 24 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 25 z0x0 d0x1)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 6 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x1 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 5 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg her z0x2 d0x0 d0x1 d0x2 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x2 d0x0 d0x1)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 26 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 27 z0x0 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 28 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x2 d0x1)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 29 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 30 z0x0 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 31 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1 d0x1)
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
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL hX wax0 wax1 d1x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut av hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk lmu2 xmu2 wax0 wax3 d0x0 d1x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 wax3 d1x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
       ·rcases step53 w (5) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 18 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3 d3x0 d4x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 hs d3x0 d4x0)
       ·rcases step53 w (4) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 10 ζ h.q.hc h.q.hi h.bi h.cz un ut uv ie hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases step53 k (2) with d6x0|d6x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.cz un ut ie hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz un ut hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d5x0 d6x0)
         ·have vr:=hv d5x0
          rcases step53 k (4) with d6x0|d6x0
          ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 0 d4x0 d5x3 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 hk g0x0 wax1 wax2 wax3 d2x3 d4x0 d5x0 d5x5 d6x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut av ue hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 17 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut av ue hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk lmu xmu wax2 d0x0 d1x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut av ue hk rv lmu xmu g0x0 wax2 d1x0 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 14 ζ h.q.hc h.q.hi h.q.hs h.bi h.so h.cz re un ut hk rv g0x0 wax0 wax1 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 2 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz un ut av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 3 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz re un ut av cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 4 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut av cm hk rv lmu xmu g0x0 y2 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 19 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut hk rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 20 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut hk lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 21 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d4x0 d4x1)
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 22 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 hk lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0 d3x5 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 23 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d3x5 vr d4x0 d4x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 24 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut cm hk rv lmu2 xmu2 y2 y d0x0 d1x0 d2x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 23 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2 d0x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 2 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 3 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 4 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 5 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 6 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 7 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 8 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 9 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.so h.cz un ut av hg la high.eq wax0 wax1 d0x1)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 10 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 11 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 12 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 13 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 14 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 15 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 16 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 17 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 25 ζ h.q.hc h.q.hi h.q.ha h.bi h.so h.cz un ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3)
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
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 d0x2 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz av high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 ay d3x1 d4x0)
        ·rcases step53 r (12) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk9 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d3x1 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut g0x0 wax0 wax1 wax2 d0x2 d2x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 29 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 30 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x5)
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
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk13 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz av lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0)
      ·rcases step53 k (13) with d3x0|d3x0
       ·rcases step53 r (10) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 0 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d2x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 1 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0)
      ·rcases step53 k (13) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 2 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 3 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 3 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5)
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
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax0 y7 d0x1)
    ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 9 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 10 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 11 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 12 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 13 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 14 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 15 ge8 d0x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax1 ge8 d0x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm la high.eq high.w2 g0x0 g0x1 y y2)
theorem pay71ScoreEarly60x117z3:MixRules62 .aux 16 ⟨28428476341,13714239670,-14909548853,5837151819,5658361580,-5622249210,-1589824253,0,2543382926,3403514939,0,60000006000,-5313880431,1283102802,428569896,1737991,42959569⟩ 213850450:=by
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
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 11 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hr h.bi h.cz un ut ezr erz kz z0x1 z0x2 z0x3 d0x3)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 12 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hr h.bi un ut ezr erz kz z0x1 z0x2 z0x3 d0x3 d0x4)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 0 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 1 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 2 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 3 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 4 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1 d0x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi un ut ezr erz z0x0 z0x1 d0x1 d0x2)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 5 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 6 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 7 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 8 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 9 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 10 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 11 z0x0 d0x0)
  ·rcases mix with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 12 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 13 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz un ut ezr erz z0x0 z0x1 d0x1)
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
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 17 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.so h.cz un ut z0x1 d0x0 d0x1 d0x2 d1x0 d2x0)
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi un ut ez kz kwz z0x0 z0x1 d0x1 d0x2)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f15 _fqk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut ez kz kwz z0x1 d0x0 d0x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.so h.cz un ut uv cm hg z0x1 d0x1 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x1 d1x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x1 d0x0 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut cm hg z0x0 z0x1 d0x2 d1x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 19 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 20 z0x0 d0x0)
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix hp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 18 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0)
     ·rcases step53 w (14) with d3x0|d3x0
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 12 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz un ut av cm hg z0x0 z0x1 d0x0 d1x2 d2x0 d3x0)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 13 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d2x0 d4x0 d4x1)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 15 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d0x0 d1x2 d2x0 d4x0 d4x1)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d1x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d1x0)
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 d0x0 d1x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv gr z0x0 z0x1 d0x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d2x0)
    ·rcases costs53 mix hp with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1,d2x2⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv gr z0x0 z0x1 d1x0 d1x1 d2x2)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d2x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d2x0)
    ·rcases hf with d2x0|d2x0
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv z0x0 z0x1 d1x0 d1x1 d2x0 d3x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d3x0)
     ·rcases costs53 mix hp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 21 z0x0 d3x0)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut z0x0 z0x1 d1x0 d1x1 d2x0 d3x2)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 22 z0x0 d3x0)
      ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 23 z0x0 d3x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 24 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 25 z0x0 d0x1)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 23 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv cm hg z0x0 z0x2 d0x1 d0x2 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 17 ζ h.q.hX h.q.hi h.bi h.so h.cz un ut av cm ie ef her z0x0 z0x2 d0x1 d0x2 d1x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x2 d0x0 d0x1)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 26 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 27 z0x0 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 28 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 25 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x2 d0x1)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 29 z0x0 d0x0)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 30 z0x0 d0x1)
   ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk2 31 z0x0 d0x0)
   ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 26 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut uv cm gr her hw z0x0 z0x1 d0x1)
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
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 25 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 27 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL hX wax0 wax1 d1x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 27 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 28 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 22 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk hL hX wax1 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x1 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk16 31 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 26 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax3 d1x0 d2x2 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 25 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk lmu2 xmu2 wax0 wax3 d0x0 d1x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 wax3 d1x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3)
      ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
       ·rcases step53 w (5) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 30 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz un ut hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3 d3x0 d4x0)
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f5 _fqk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 hs d3x0 d4x0)
       ·rcases step53 w (4) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 27 ζ h.q.hc h.q.hi h.bi h.cz un ut uv ie hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d4x0)
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases step53 k (2) with d6x0|d6x0
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 28 ζ h.q.hc h.q.hv.1 h.so h.cz un ut ie hk hs g0x0 wax1 wax2 wax3 d2x3 d3x0 d6x0)
          ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 29 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz un ut hk g0x0 wax1 wax2 wax3 d2x3 d3x0 d5x0 d6x0)
         ·have vr:=hv d5x0
          exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 hk g0x0 wax1 wax2 wax3 d2x3 d4x0 d5x0 d5x5)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk14 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax3 d1x0 d2x0 d2x1 d2x2)
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 9 ζ h.q.hc h.q.hi h.q.hr h.q.ha h.bi h.so h.cz re un ut hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 9 ζ h.q.hc h.q.hi h.q.hr h.q.ha h.bi h.so h.cz re un ut hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2)
    ·rcases nu with d1x0|d1x0
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv av hg hk lmu xmu wax2 d0x0 d1x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 9 ζ h.q.hc h.q.hi h.q.hr h.q.ha h.bi h.so h.cz re un ut hk rv lmu xmu g0x0 wax2 d1x0 d2x2)
     ·rcases eqn2 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2⟩
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x1)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz un ut uv hg hk wax0 wax1 wax2 d0x0 d2x0 d2x3)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk11 31 ζ h.q.hc h.q.hi h.q.hr h.bi h.so h.cz re un ut hk rv g0x0 wax0 wax1 wax2 d2x2)
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut cm hk hL hX lmu2 g0x0 y2 y d0x0 d1x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 8 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz re un ut av cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0)
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 9 ζ h.q.he.2 h.q.hi h.q.ha h.bi h.so h.cz re un ut av cm hk lmu xmu g0x0 y2 y d0x0 d1x0)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f1 _fqk0 0 g0x0 d2x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 10 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut ue hk rv lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 11 ζ h.q.he.2 h.q.hi h.bi h.so h.cz un ut hk lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 12 ζ h.q.hi h.q.hr h.q.hs h.bi h.cz un ut ue hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d4x0 d4x1)
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 13 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 hk lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0 d3x5 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 14 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d3x5 vr d4x0 d4x1)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f18 _fqk17 15 ζ h.q.he.2 h.q.hi h.bi h.so h.cz re un ut cm hk rv lmu2 xmu2 y2 y d0x0 d1x0 d2x1)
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
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.so h.cz un ut hg ie la hw high.eq wax0 wax1 wax2 d0x2)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 2 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 3 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 4 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 5 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 6 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 7 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 8 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 9 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg la high.eq wax0 wax1 d0x1)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 10 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 11 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 12 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 13 wax0 d0x0)
   ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 14 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 15 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 16 wax0 d0x0)
    ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk3 17 wax0 d0x0)
    ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 5 ζ h.q.hc h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz un ut hg la high.eq wax0 wax1 wax2 wax3 d0x3)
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
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.bi h.cz un ut av hg la high.eq wax0 wax1 wax2 d0x2 d1x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.so h.cz av high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz un ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f2 _fqk1 1 ay d3x1 d4x0)
        ·rcases step53 r (12) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f9 _fqk9 0 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d3x1 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f16 _fqk12 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 ut g0x0 wax0 wax1 wax2 d0x2 d2x0 d5x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.so h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x2)
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x5)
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
      ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0)
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·rcases step53 k (13) with d4x0|d4x0
        ·rcases step53 r (10) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f7 _fqk7 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 12 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x2 d3x0 d4x0 d5x0)
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d4x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d3x0)
      ·rcases step53 k (13) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 2 h.q.he.2 lm high.eq g0x0 wax0 d1x0 d2x1 d3x0)
       ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 3 h.q.hv.1 ay ie lm high.eq d2x1 d3x0)
       ·rcases step53 p (71) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 10 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ya ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x3 d3x0 d4x0)
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f8 _fqk8 3 h.q.hv.1 ay ie lm high.eq d2x1 d3x0)
       ·rcases step53 p (71) with d4x0|d4x0
        ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f19 _fqk18 10 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ya ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x3 d3x0 d4x0)
        ·rcases step53 w (22) with d5x0|d5x0
         ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f6 _fqk6 1 h.q.he.1 ya hg high.eq d2x1 d3x0 d5x0)
         ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d5x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5)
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
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax0 y7 d0x1)
    ·rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 9 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 10 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 11 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 12 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 13 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 14 ge8 d0x0)
     ·exact False.elim (ProximityPrize.SubmissionBinaryLower.FQ.f3 _fqk4 15 ge8 d0x0)
     ·exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz un ut av lm high.eq high.w2 g0x0 wax1 ge8 d0x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 19 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 20 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y y2)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp (fun ζ=>ProximityPrize.SubmissionBinaryLower.FQ.f17 _fqk15 21 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.so h.cz un ut lm la high.eq high.w2 g0x0 g0x1 y y2)
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
