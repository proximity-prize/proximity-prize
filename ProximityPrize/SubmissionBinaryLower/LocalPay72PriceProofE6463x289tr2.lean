import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofE6463x289tr2
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp16c72850ecr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp16c72850ecr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp16c72850ecr2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp16c72850ecr3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp16c72850ecr4:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp16c72850ecr5:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp16c72850ecr6:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp16c72850ecr7:FQ.R:=.le (.v 1) (.k 87)
private noncomputable def lp16c72850ecr8:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp16c72850ecr9:FQ.R:=.le (.v 1) (.k 47)
private noncomputable def lp16c72850ecr10:FQ.R:=.le (.mul (2) (.add (.k 23) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lp16c72850ecr11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp16c72850ecr12:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp16c72850ecr13:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp16c72850ecr14:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp16c72850ecr15:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp16c72850ecr16:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp16c72850ecr17:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp16c72850ecr18:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp16c72850ecr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp16c72850ecr20:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp16c72850ecr21:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp16c72850ecr22:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lp16c72850ecr23:FQ.R:=.le (.v 4) (.k 54)
private noncomputable def lp16c72850ecr24:FQ.R:=.le (.v 2) (.k 7)
private noncomputable def lp16c72850ecr25:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp16c72850ecr27:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp16c72850ecr28:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp16c72850ecr29:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp16c72850ecr30:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp16c72850ecr31:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp16c72850ecr32:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp16c72850ecr33:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp16c72850ecr34:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp16c72850ecr35:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lp16c72850ecr36:FQ.R:=.le (.v 5) (.k 2)
private noncomputable def lp16c72850ecr37:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 6)
private noncomputable def lp16c72850ecr38:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp16c72850ecr39:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp16c72850ecr40:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lp16c72850ecr41:FQ.R:=.le (.v 6) (.k 53)
private noncomputable def lp16c72850ecr42:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp16c72850ecr43:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lp16c72850ecr44:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp16c72850ecr45:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp16c72850ecr46:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp16c72850ecr47:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lp16c72850ecr48:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp16c72850ecr49:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp16c72850ecr50:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lp16c72850ecr51:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp16c72850ecr52:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp16c72850ecr53:FQ.R:=.le (.v 3) (.k 18)
private noncomputable def lp16c72850ecr54:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 1)
private noncomputable def lp16c72850ecr55:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp16c72850ecr56:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 0)))
private noncomputable def lp16c72850ecr57:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 2)
private noncomputable def lp16c72850ecr58:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr59:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp16c72850ecr60:FQ.R:=.le (.v 6) (.k 55)
private noncomputable def lp16c72850ecr61:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp16c72850ecr62:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp16c72850ecr63:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def lp16c72850ecr64:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def lp16c72850ecr65:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def lp16c72850ecr66:FQ.R:=.eq (.v 7) (.mul (3) (.k 64))
private noncomputable def lp16c72850ecr67:FQ.R:=.le (.mul (4) (.k 64)) (.v 7)
private noncomputable def lp16c72850ecr68:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp16c72850ecr69:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp16c72850ecr70:FQ.R:=.le (.v 6) (.k 54)
private noncomputable def lp16c72850ecr71:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 2)
private noncomputable def lp16c72850ecr72:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp16c72850ecr73:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp16c72850ecr74:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp16c72850ecr75:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp16c72850ecr76:FQ.R:=.le (.mul (2) (.add (.k 6) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp16c72850ecr77:FQ.R:=.le (.v 5) (.k 50)
private noncomputable def lp16c72850ecr78:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def lp16c72850ecr79:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp16c72850ecr80:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr81:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp16c72850ecr82:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp16c72850ecr83:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp16c72850ecr84:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lp16c72850ecr85:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def lp16c72850ecr86:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr87:FQ.R:=.le (.v 5) (.k 52)
private noncomputable def lp16c72850ecr88:FQ.R:=.le (.v 5) (.k 54)
private noncomputable def lp16c72850ecr89:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp16c72850ecr90:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lp16c72850ecr91:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp16c72850ecr92:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp16c72850ecr93:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def lp16c72850ecr94:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp16c72850ecr95:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lp16c72850ecr96:FQ.R:=.le (.v 8) (.k 52)
private noncomputable def lp16c72850ecr97:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp16c72850ecr98:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 25))
private noncomputable def lp16c72850ecr99:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 7)
private noncomputable def lp16c72850ecr100:FQ.R:=.le (.v 8) (.k 74)
private noncomputable def lp16c72850ecr101:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29390421146) (.sub (.v 0) (.v 1))) (.mul (19190668623) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (9725053443) (.v 3))) (.mul (21826077528) (.sub (.v 4) (.v 5)))) (.mul (40000000000) (.v 6))) (.mul (-19665364903) (.sub (.v 7) (.v 5)))) (.mul (7779599235) (.v 8))) (.mul (1082742658) (.v 9))) (.mul (1727459808) (.v 10))) (.k 0)
private noncomputable def lp16c72850ecr102:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp16c72850ecr103:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp16c72850ecr104:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp16c72850ecr105:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp16c72850ecr106:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp16c72850ecr107:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp16c72850ecr108:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp16c72850ecr109:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp16c72850ecr110:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp16c72850ecr111:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp16c72850ecr112:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp16c72850ecr113:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp16c72850ecr114:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp16c72850ecr115:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp16c72850ecr116:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr117:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp16c72850ecr118:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp16c72850ecr119:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp16c72850ecr120:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lp16c72850ecr121:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def lp16c72850ecr122:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 3) (.v 1))) (.v 0))
private noncomputable def lp16c72850ecr123:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 5))
private noncomputable def lp16c72850ecr124:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 3)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 2))) (.mul (48) (.v 1))) (.k 28)) (.v 10)
private noncomputable def lp16c72850ecr125:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 1))
private noncomputable def lp16c72850ecr126:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 8)
private noncomputable def lp16c72850ecr127:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 2))) (.mul (4) (.k 22))
private noncomputable def lp16c72850ecr128:FQ.R:=.le (.v 10) (.k 58)
private noncomputable def lp16c72850ecr129:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def lp16c72850ecr130:FQ.R:=.le (.v 10) (.k 62)
private noncomputable def lp16c72850ecr131:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 5)) (.v 6)
private noncomputable def lp16c72850ecr132:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp16c72850ecr133:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 5)
private noncomputable def lp16c72850ecr134:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 8)) (.v 4)) (.v 9))
private noncomputable def lp16c72850ecr135:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 8)) (.mul (4) (.v 9))) (.mul (2) (.v 5))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp16c72850ecr136:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 1) (.v 9)) (.v 2)))
private noncomputable def lp16c72850ecr137:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def lp16c72850ecr138:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.v 4)) (.v 5))) (.mul (4) (.v 10))) (.mul (10) (.v 7))) (.mul (48) (.v 3))) (.k 28)) (.v 6)
private noncomputable def lp16c72850ecr139:FQ.R:=.le (.v 6) (.k 47)
private noncomputable def lp16c72850ecr140:FQ.R:=.le (.add (.k 6) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr141:FQ.R:=.le (.v 10) (.k 83)
private noncomputable def lp16c72850ecr142:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.k 34)) (.mul (31) (.v 3))) (.v 4)) (.v 0)) (.v 5)
private noncomputable def lp16c72850ecr143:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 7)))
private noncomputable def lp16c72850ecr144:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 8)) (.mul (4) (.v 9))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp16c72850ecr145:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 1)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 10))) (.mul (10) (.v 6))) (.mul (48) (.v 3))) (.k 28)) (.v 5)
private noncomputable def lp16c72850ecr146:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 1)
private noncomputable def lp16c72850ecr147:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 6))) (.mul (4) (.k 21))
private noncomputable def lp16c72850ecr148:FQ.R:=.le (.v 5) (.k 48)
private noncomputable def lp16c72850ecr149:FQ.R:=.le (.sub (.v 4) (.v 7)) (.mul (2) (.k 4))
private noncomputable def lp16c72850ecr150:FQ.R:=.le (.add (.v 3) (.v 1)) (.v 0)
private noncomputable def lp16c72850ecr151:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp16c72850ecr152:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 7))) (.mul (2) (.v 0))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lp16c72850ecr153:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 7)) (.v 4)))
private noncomputable def lp16c72850ecr154:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def lp16c72850ecr155:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 2))) (.mul (48) (.v 3))) (.k 28)) (.v 10)
private noncomputable def lp16c72850ecr156:FQ.R:=.le (.v 10) (.k 48)
private noncomputable def lp16c72850ecr157:FQ.R:=.le (.v 9) (.k 83)
private noncomputable def lp16c72850ecr158:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp16c72850ecr159:FQ.R:=.le (.add (.sub (.v 11) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr160:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 11))
private noncomputable def lp16c72850ecr161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 11))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 11)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp16c72850ecr162:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 11))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 11)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp16c72850ecr163:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 11)) (.v 6)) (.v 9)
private noncomputable def lp16c72850ecr164:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 11)
private noncomputable def lp16c72850ecr165:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp16c72850ecr166:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp16c72850ecr167:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29390421146) (.sub (.v 0) (.v 1))) (.mul (19190668623) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (9725053443) (.v 3))) (.mul (21826077528) (.sub (.v 4) (.v 5)))) (.mul (40000000000) (.v 6))) (.mul (-19665364903) (.sub (.v 7) (.v 5)))) (.mul (7779599235) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (1082742658) (.v 9))) (.mul (1727459808) (.v 10))) (.mul (200) (.v 11))) (.k 0)
private noncomputable def lp16c72850ecr168:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp16c72850ecr169:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def lp16c72850ecr170:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp16c72850ecr171:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp16c72850ecr172:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def lp16c72850ecr173:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp16c72850ecr174:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp16c72850ecr175:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def lp16c72850ecr176:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def lp16c72850ecr177:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr178:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr179:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp16c72850ecr180:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 12)) (.v 4))
private noncomputable def lp16c72850ecr181:FQ.R:=.le (.k 3) (.v 12)
private noncomputable def lp16c72850ecr182:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp16c72850ecr183:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 12)
private noncomputable def lp16c72850ecr184:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp16c72850ecr185:FQ.R:=.eq (.v 11) (.mul (2) (.k 64))
private noncomputable def lp16c72850ecr186:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp16c72850ecr187:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp16c72850ecr188:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 12)) (.v 6)) (.v 9)
private noncomputable def lp16c72850ecr189:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp16c72850ecr190:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 12) (.v 0))) (.v 6))
private noncomputable def lp16c72850ecr191:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def lp16c72850ecr192:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp16c72850ecr193:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr194:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 22))
private noncomputable def lp16c72850ecr195:FQ.R:=.le (.v 7) (.k 86)
private noncomputable def lp16c72850ecr196:FQ.R:=.le (.mul (4) (.add (.k 22) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp16c72850ecr197:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def lp16c72850ecr198:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def lp16c72850ecr199:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp16c72850ecr200:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def lp16c72850ecr201:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp16c72850ecr202:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 12)
private noncomputable def lp16c72850ecr203:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp16c72850ecr204:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp16c72850ecr205:FQ.R:=.le (.v 9) (.k 47)
private noncomputable def lp16c72850ecr206:FQ.R:=.le (.v 12) (.k 6)
private noncomputable def lp16c72850ecr207:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp16c72850ecr208:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 10)
private noncomputable def lp16c72850ecr209:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp16c72850ecr210:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp16c72850ecr211:FQ.R:=.le (.add (.k 47) (.k 1)) (.v 9)
private noncomputable def lp16c72850ecr212:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 21))
private noncomputable def lp16c72850ecr213:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 23))
private noncomputable def lp16c72850ecr214:FQ.R:=.le (.mul (4) (.add (.k 21) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp16c72850ecr215:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def lp16c72850ecr216:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def lp16c72850ecr217:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 12))
private noncomputable def lp16c72850ecr218:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12))
private noncomputable def lp16c72850ecr219:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lp16c72850ecr220:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr221:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp16c72850ecr222:FQ.R:=.le (.v 12) (.k 1)
private noncomputable def lp16c72850ecr223:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 12)))) (.mul (2) (.v 9))
private noncomputable def lp16c72850ecr224:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def lp16c72850ecr225:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp16c72850ecr226:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp16c72850ecr227:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 12))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp16c72850ecr228:FQ.R:=.le (.k 2) (.v 12)
private noncomputable def lp16c72850ecr229:FQ.R:=.le (.v 4) (.k 46)
private noncomputable def lp16c72850ecr230:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 24))
private noncomputable def lp16c72850ecr231:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def lp16c72850ecr233:FQ.R:=.le (.v 12) (.k 14)
private noncomputable def lp16c72850ecr234:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr235:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 12)
private noncomputable def lp16c72850ecr236:FQ.R:=.le (.add (.k 74) (.k 1)) (.v 9)
private noncomputable def lp16c72850ecr237:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 12)
private noncomputable def lp16c72850ecr238:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp16c72850ecr239:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def lp16c72850ecr240:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 12)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp16c72850ecr241:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 12)) (.v 0))
private noncomputable def lp16c72850ecr242:FQ.R:=.eq (.v 11) (.mul (3) (.k 64))
private noncomputable def lp16c72850ecr243:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp16c72850ecr244:FQ.R:=.le (.mul (4) (.k 64)) (.v 8)
private noncomputable def lp16c72850ecr245:FQ.R:=.le (.k 0) (.sub (.v 12) (.v 13))
private noncomputable def lp16c72850ecr246:FQ.R:=.le (.sub (.v 12) (.v 13)) (.v 12)
private noncomputable def lp16c72850ecr247:FQ.R:=.le (.v 12) (.add (.k 1) (.sub (.v 12) (.v 13)))
private noncomputable def lp16c72850ecr248:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 1))
private noncomputable def lp16c72850ecr249:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def lp16c72850ecr250:FQ.R:=.le (.add (.k 86) (.k 1)) (.v 7)
private noncomputable def lp16c72850ecr251:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr252:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 0))
private noncomputable def lp16c72850ecr253:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp16c72850ecr254:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp16c72850ecr255:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lp16c72850ecr256:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp16c72850ecr257:FQ.R:=.le (.add (.k 47) (.k 1)) (.v 4)
private noncomputable def lp16c72850ecr258:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 4))
private noncomputable def lp16c72850ecr259:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def lp16c72850ecr260:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def lp16c72850ecr261:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 6))
private noncomputable def lp16c72850ecr262:FQ.R:=.le (.mul (2) (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp16c72850ecr263:FQ.R:=.le (.sub (.v 12) (.v 13)) (.mul (2) (.k 8))
private noncomputable def lp16c72850ecr264:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 12) (.v 13))
private noncomputable def lp16c72850ecr265:FQ.R:=.le (.v 7) (.k 93)
@[reducible] private noncomputable def lp16c72850ecc0:List FQ.C:=[⟨[lp16c72850ecr0,lp16c72850ecr1],[1,1]⟩,⟨[lp16c72850ecr1,lp16c72850ecr0],[1,1]⟩]
private theorem lp16c72850eck0:FQ.allOk 1 lp16c72850ecc0=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc1:List FQ.C:=[⟨[lp16c72850ecr0,lp16c72850ecr2,lp16c72850ecr3],[1,2,1]⟩,⟨[lp16c72850ecr4,lp16c72850ecr0,lp16c72850ecr5],[1,1,1]⟩,⟨[lp16c72850ecr6,lp16c72850ecr7,lp16c72850ecr8],[2,1,1]⟩,⟨[lp16c72850ecr6,lp16c72850ecr9,lp16c72850ecr10],[1,1,1]⟩]
private theorem lp16c72850eck1:FQ.allOk 2 lp16c72850ecc1=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc2:List FQ.C:=[⟨[lp16c72850ecr11,lp16c72850ecr12,lp16c72850ecr2,lp16c72850ecr13],[3,1,1,2]⟩,⟨[lp16c72850ecr6,lp16c72850ecr14,lp16c72850ecr15,lp16c72850ecr2],[2,1,1,3]⟩]
private theorem lp16c72850eck2:FQ.allOk 3 lp16c72850ecc2=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc3:List FQ.C:=[⟨[lp16c72850ecr11,lp16c72850ecr16,lp16c72850ecr17,lp16c72850ecr18,lp16c72850ecr19],[3,2,1,1,2]⟩]
private theorem lp16c72850eck3:FQ.allOk 4 lp16c72850ecc3=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc4:List FQ.C:=[⟨[lp16c72850ecr20,lp16c72850ecr21,lp16c72850ecr22,lp16c72850ecr23,lp16c72850ecr24,lp16c72850ecr25],[2,1,4,2,2,4]⟩]
private theorem lp16c72850eck4:FQ.allOk 5 lp16c72850ecc4=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc5:List FQ.C:=[⟨[lp16c72850ecr11,lp16c72850ecr26,lp16c72850ecr27,lp16c72850ecr28,lp16c72850ecr29,lp16c72850ecr30],[2,1,1,1,-3,1]⟩]
private theorem lp16c72850eck5:FQ.allOk 6 lp16c72850ecc5=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc6:List FQ.C:=[⟨[lp16c72850ecr6,lp16c72850ecr31,lp16c72850ecr32,lp16c72850ecr33,lp16c72850ecr34,lp16c72850ecr35,lp16c72850ecr36,lp16c72850ecr37],[3,2,1,1,6,8,3,6]⟩,⟨[lp16c72850ecr6,lp16c72850ecr31,lp16c72850ecr32,lp16c72850ecr38,lp16c72850ecr39,lp16c72850ecr35,lp16c72850ecr40,lp16c72850ecr41],[10,4,6,2,5,8,2,10]⟩,⟨[lp16c72850ecr6,lp16c72850ecr31,lp16c72850ecr42,lp16c72850ecr43,lp16c72850ecr44,lp16c72850ecr45,lp16c72850ecr46,lp16c72850ecr47],[3,3,5,6,1,-1,1,9]⟩,⟨[lp16c72850ecr11,lp16c72850ecr48,lp16c72850ecr49,lp16c72850ecr50,lp16c72850ecr51,lp16c72850ecr52,lp16c72850ecr53,lp16c72850ecr54],[11,8,2,24,5,5,8,18]⟩,⟨[lp16c72850ecr20,lp16c72850ecr55,lp16c72850ecr56,lp16c72850ecr22,lp16c72850ecr57,lp16c72850ecr58,lp16c72850ecr59,lp16c72850ecr60],[-2,4,9,12,2,8,20,18]⟩]
private theorem lp16c72850eck6:FQ.allOk 7 lp16c72850ecc6=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc7:List FQ.C:=[⟨[lp16c72850ecr6,lp16c72850ecr31,lp16c72850ecr42,lp16c72850ecr61,lp16c72850ecr62,lp16c72850ecr63,lp16c72850ecr64,lp16c72850ecr65,lp16c72850ecr66],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[lp16c72850ecr6,lp16c72850ecr31,lp16c72850ecr42,lp16c72850ecr61,lp16c72850ecr62,lp16c72850ecr63,lp16c72850ecr64,lp16c72850ecr65,lp16c72850ecr67],[14,6,1,2,2,5,-1,2,2]⟩,⟨[lp16c72850ecr20,lp16c72850ecr55,lp16c72850ecr56,lp16c72850ecr22,lp16c72850ecr68,lp16c72850ecr69,lp16c72850ecr70,lp16c72850ecr59,lp16c72850ecr71],[-6,12,27,36,8,8,54,44,6]⟩,⟨[lp16c72850ecr11,lp16c72850ecr72,lp16c72850ecr43,lp16c72850ecr73,lp16c72850ecr74,lp16c72850ecr75,lp16c72850ecr69,lp16c72850ecr76,lp16c72850ecr77],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp16c72850ecr11,lp16c72850ecr48,lp16c72850ecr49,lp16c72850ecr78,lp16c72850ecr50,lp16c72850ecr79,lp16c72850ecr69,lp16c72850ecr80,lp16c72850ecr70],[22,-2,4,9,12,10,10,2,18]⟩,⟨[lp16c72850ecr81,lp16c72850ecr82,lp16c72850ecr83,lp16c72850ecr84,lp16c72850ecr85,lp16c72850ecr86,lp16c72850ecr87,lp16c72850ecr58,lp16c72850ecr15],[9,8,20,36,96,1,9,49,379]⟩,⟨[lp16c72850ecr81,lp16c72850ecr82,lp16c72850ecr83,lp16c72850ecr84,lp16c72850ecr85,lp16c72850ecr86,lp16c72850ecr58,lp16c72850ecr15,lp16c72850ecr88],[9,8,20,36,96,1,49,379,9]⟩]
private theorem lp16c72850eck7:FQ.allOk 8 lp16c72850ecc7=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc8:List FQ.C:=[⟨[lp16c72850ecr6,lp16c72850ecr26,lp16c72850ecr89,lp16c72850ecr90,lp16c72850ecr91,lp16c72850ecr92,lp16c72850ecr93,lp16c72850ecr94,lp16c72850ecr95,lp16c72850ecr96],[7,1,1,6,3,-3,1,3,3,8]⟩,⟨[lp16c72850ecr11,lp16c72850ecr48,lp16c72850ecr49,lp16c72850ecr50,lp16c72850ecr52,lp16c72850ecr97,lp16c72850ecr98,lp16c72850ecr99,lp16c72850ecr59,lp16c72850ecr100],[62,-10,6,4,20,1,34,40,32,2]⟩]
private theorem lp16c72850eck8:FQ.allOk 9 lp16c72850ecc8=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc9:List FQ.C:=[⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr104,lp16c72850ecr105,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr109,lp16c72850ecr110,lp16c72850ecr111],[6,46677595410,246482137875,10505302164,2417661646,65262974567,2417678446,58780836692,6496455948,6482137875,59211352726,10364758848]⟩,⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr104,lp16c72850ecr105,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr114,lp16c72850ecr115],[2,15559198470,98931224760,60809373310,21348897606,24720930296,20399505046,2165485316,1294206991,2160712625,18931224760,21348903206]⟩,⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr105,lp16c72850ecr106,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr109,lp16c72850ecr114,lp16c72850ecr110,lp16c72850ecr116],[2,15559198470,119999997000,2702765496,20399505046,2165485316,2912866745,542052871,1618659754,38381337246,949392560,20399499446]⟩,⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr104,lp16c72850ecr117,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr118,lp16c72850ecr119,lp16c72850ecr120],[1,7779599235,40000000000,12360462348,6500054732,3289868860,6909883663,1082742658,1727459808,2160712625,9070596288,10913038764]⟩,⟨[lp16c72850ecr6,lp16c72850ecr26,lp16c72850ecr42,lp16c72850ecr121,lp16c72850ecr122,lp16c72850ecr123,lp16c72850ecr85,lp16c72850ecr124,lp16c72850ecr125,lp16c72850ecr126,lp16c72850ecr127,lp16c72850ecr128],[25,114,6,15,10,60,80,3,15,120,12,3]⟩,⟨[lp16c72850ecr6,lp16c72850ecr26,lp16c72850ecr42,lp16c72850ecr121,lp16c72850ecr122,lp16c72850ecr123,lp16c72850ecr85,lp16c72850ecr124,lp16c72850ecr125,lp16c72850ecr126,lp16c72850ecr129,lp16c72850ecr130],[25,114,30,15,10,60,80,3,15,120,12,3]⟩,⟨[lp16c72850ecr6,lp16c72850ecr131,lp16c72850ecr132,lp16c72850ecr133,lp16c72850ecr134,lp16c72850ecr135,lp16c72850ecr136,lp16c72850ecr137,lp16c72850ecr138,lp16c72850ecr139,lp16c72850ecr140,lp16c72850ecr141],[9947,177,3300,9947,1624,4060,7308,19488,330,507,203,1320]⟩,⟨[lp16c72850ecr6,lp16c72850ecr142,lp16c72850ecr103,lp16c72850ecr143,lp16c72850ecr134,lp16c72850ecr144,lp16c72850ecr137,lp16c72850ecr145,lp16c72850ecr146,lp16c72850ecr147,lp16c72850ecr148,lp16c72850ecr149],[3451,332,598,1421,3248,812,9744,299,14616,1196,631,1421]⟩,⟨[lp16c72850ecr6,lp16c72850ecr26,lp16c72850ecr42,lp16c72850ecr150,lp16c72850ecr151,lp16c72850ecr152,lp16c72850ecr153,lp16c72850ecr154,lp16c72850ecr155,lp16c72850ecr126,lp16c72850ecr156,lp16c72850ecr157],[46,4,20,4,10,20,35,100,2,10,2,8]⟩]
private theorem lp16c72850eck9:FQ.allOk 11 lp16c72850ecc9=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc10:List FQ.C:=[⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr104,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr158,lp16c72850ecr110,lp16c72850ecr159,lp16c72850ecr160],[6,46677595410,240000000000,3237319508,3237336308,57961178830,6496455948,3882620973,6482137875,2458973586,201881919748,141850909160,70925454580]⟩,⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr104,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr110,lp16c72850ecr159,lp16c72850ecr160,lp16c72850ecr161],[246,1913781411810,9846147433965,167155730032,90928237666,2418210882992,263895720282,159187459893,265767652875,8343550996490,5948671849204,2925156452882,1229486793]⟩,⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr104,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr110,lp16c72850ecr159,lp16c72850ecr160,lp16c72850ecr162],[102,793519121970,4082049144655,66509641704,37002244272,1003372513074,109620093254,66004556541,110196343875,3458221687300,2459825269578,1215568622204,409828931]⟩,⟨[lp16c72850ecr101,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr104,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr112,lp16c72850ecr163,lp16c72850ecr113,lp16c72850ecr164,lp16c72850ecr165,lp16c72850ecr166],[2,15559198470,82165485316,33544010180,113505822652,20389959664,9545382,1294206991,2165485316,2160712625,2165485316,80407053706,18377449325]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr105,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr168,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr165],[2,15559198470,118900220012,28264621600,11885766068,10674451603,9725053443,2165485316,3454919616,2160712625,400,41099780228,29605676363]⟩,⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr26,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr171,lp16c72850ecr172,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr173,lp16c72850ecr174,lp16c72850ecr175],[1,72220404085,68267136175,9465612380,19665364903,1082742658,1294206991,7779599235,7779599435,29605673563,21826077528,1727459808,29605676363]⟩,⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr108,lp16c72850ecr171,lp16c72850ecr172,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr176,lp16c72850ecr173,lp16c72850ecr174,lp16c72850ecr177],[2,84321431490,118381331246,20399505046,2165485316,2588413982,15559198470,15559198870,79999994000,19665364903,4321425250,3454919616,58780836692]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr26,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr171,lp16c72850ecr113,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr173,lp16c72850ecr175],[1,7779599235,72220404085,68267136175,9465612380,19665364903,1082742658,1294206991,1727459808,200,29605673563,21826077528,29605676363]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr176,lp16c72850ecr173,lp16c72850ecr177],[2,15559198470,84321431490,118381331246,20399505046,2165485316,1294206991,2160712625,400,79999994000,19665364903,4321425250,58780836692]⟩,⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr172,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr176,lp16c72850ecr178],[6,475123365488,2458973586,2417678446,58780836692,6496455948,3882620973,6482137875,46677595410,46677596610,4876635232,29605676363,71745112442]⟩]
private theorem lp16c72850eck10:FQ.allOk 12 lp16c72850ecc10=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc11:List FQ.C:=[⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr26,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr179,lp16c72850ecr172,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr176,lp16c72850ecr111,lp16c72850ecr181],[10,728254916758,159277508978,19885573404,121883098634,10827426580,21607126250,77795992350,221286219234,71745084442,-71745112442,73257831419,17274598080,71745112442]⟩,⟨[lp16c72850ecr167,lp16c72850ecr42,lp16c72850ecr182,lp16c72850ecr26,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr183,lp16c72850ecr170,lp16c72850ecr184,lp16c72850ecr180,lp16c72850ecr176,lp16c72850ecr185,lp16c72850ecr186],[6,1119444814098,111551133891,157582327394,218780842532,6496455948,10364758848,4321425250,480000000720,364127458379,-115872559141,189605682203,-278422714892,-46677595410]⟩,⟨[lp16c72850ecr167,lp16c72850ecr187,lp16c72850ecr42,lp16c72850ecr26,lp16c72850ecr107,lp16c72850ecr112,lp16c72850ecr188,lp16c72850ecr113,lp16c72850ecr172,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr176,lp16c72850ecr189],[2,93929970160,258706182266,62182579358,82582084404,1294206991,2165485316,2160712625,15559198470,176373306282,90950377672,-80407053706,64195089697,82572539022]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr193,lp16c72850ecr194,lp16c72850ecr195],[3,23338797705,163480940048,251767567167,30599257569,10379076921,119999991000,27239790818,97960512324,86961860776,3248227974,159104279289,7810532472,26000141865]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr191,lp16c72850ecr193,lp16c72850ecr196,lp16c72850ecr197,lp16c72850ecr198],[96,746841526560,4985774529262,979176242208,258241276423,124243871136,8825774241262,887532953319,2920840136380,2291548440284,2999535341912,165836141568,154297981255,309054140846]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr182,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr199,lp16c72850ecr192,lp16c72850ecr193,lp16c72850ecr200,lp16c72850ecr201],[2,15559198470,270680265037,33817447969,20399505046,4315873790,58997597298,6263753697,-29498798449,86104126335,863729904,53999303046,1301755412,158054896063]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr192,lp16c72850ecr193,lp16c72850ecr200,lp16c72850ecr202,lp16c72850ecr198],[2,15559198470,206398166959,20399505046,4315873790,375107389424,286398160959,122079511199,56605327886,863729904,53999303046,1301755412,313951855231,632219584252]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr204,lp16c72850ecr205,lp16c72850ecr206],[10,77795992350,6213232394006,101997525230,226207555716,21579368950,6613232364006,3267513823252,1039828480479,6535027644504,4318649520,5565431559490,219698778656,3019713019936]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr205,lp16c72850ecr208,lp16c72850ecr193],[203,1579258644705,11660745871670,2070549762169,628476225182,71620712385,19780745262670,883598912812,1328573162749,7081490436020,51024537526,459704003134,146576190920,9042977151425]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr205,lp16c72850ecr209,lp16c72850ecr193],[36,280065572460,2251135762690,367191090828,115605700514,3691135654690,193341391874,308897129248,128254167055,1622271293540,15547138272,92174103098,77685728220,1640324724830]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr210,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr211,lp16c72850ecr193,lp16c72850ecr212,lp16c72850ecr209],[5,38897996175,487210474450,141265750732,50998762615,199999985000,21763520020,32723476915,174420946700,4352704004,1061009286,222733427375,8773516976,215176427963]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr193,lp16c72850ecr212,lp16c72850ecr213],[5,38897996175,291454526594,376279042170,50998762615,17298461535,199999985000,27068566450,35906504773,197763150992,5413713290,265173798815,13017554120,7427065002]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr193,lp16c72850ecr141],[1,7779599235,62747144320,67828743432,10199752523,8666713955,39999997000,5413713290,8666713955,3713532501,45494282200,1082742658,45607694761,2603510824]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr191,lp16c72850ecr204,lp16c72850ecr193,lp16c72850ecr214,lp16c72850ecr215],[1,7779599235,63991565964,25625643225,10199752523,1082742658,1294206991,39999997000,1082742658,2165485116,22908820186,18386994707,1727459808,22913592877]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr193,lp16c72850ecr214,lp16c72850ecr216],[2,15559198470,99053547727,6020764015,20399505046,2165485316,2588413982,86020758015,2165485316,11454410093,50148610604,36773989414,3454919616,11444864711]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr104,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr217,lp16c72850ecr218,lp16c72850ecr219,lp16c72850ecr201,lp16c72850ecr220],[6,46677595410,167093842390,61198515138,3882620973,6482137875,169376954388,94139719809,338753907576,63988535038,72906139610,3248227974,561823744902,646718135820]⟩]
private theorem lp16c72850eck11:FQ.allOk 13 lp16c72850ecc11=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc12:List FQ.C:=[⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr219,lp16c72850ecr221,lp16c72850ecr222],[2,15559198470,245192811194,72906139610,20399505046,1294206991,2160712625,79999994000,102090543012,31379906603,204181085624,1082742658,165192804954,91263116432]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr217,lp16c72850ecr221,lp16c72850ecr223,lp16c72850ecr224],[62,482335152570,586936748830,632384656426,40120416721,66982091375,3066936562830,3444887502926,2328504284093,6889774993452,2431373689246,538310244636,101351381368,135572717940]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr217,lp16c72850ecr218,lp16c72850ecr221,lp16c72850ecr225],[4,31118396940,239812146715,40799010092,2588413982,4321425250,191333277165,112917969592,62759813206,225835938384,122596405597,11976417155,56596260612,2165485316]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr226,lp16c72850ecr227,lp16c72850ecr15,lp16c72850ecr222],[6,46677595410,73511218457,61198515138,3882620973,6482137875,115078682217,371236188516,94139719809,282157646964,155049854659,3248227974,460014396139,58482421605]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr226,lp16c72850ecr15,lp16c72850ecr228,lp16c72850ecr218,lp16c72850ecr223],[6,46677595410,188589900674,61198515138,3882620973,6482137875,141078824082,94139719809,282157646964,270128536876,344935713922,56596260612,165192804954,3248227974]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr226,lp16c72850ecr15,lp16c72850ecr225,lp16c72850ecr2,lp16c72850ecr229],[10,77795992350,178610747856,6471034955,10803563125,-54137132900,134572822752,156899533015,430017023208,284199038368,792473274168,5413713290,101997525230,60368582598]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr226,lp16c72850ecr15,lp16c72850ecr225,lp16c72850ecr230,lp16c72850ecr231],[10,77795992350,224646940512,101997525230,6471034955,10803563125,-54137132900,71813009546,178977770384,201316364296,709590600096,5413713290,123128395804,313799066030]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr15,lp16c72850ecr225,lp16c72850ecr232,lp16c72850ecr233,lp16c72850ecr234],[2,15559198470,36215851930,20399505046,1294206991,2160712625,123745396172,31379906603,247490791944,101654847160,1082742658,116690293920,134572822752,346847658354]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr169,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr203,lp16c72850ecr15,lp16c72850ecr232,lp16c72850ecr235,lp16c72850ecr2,lp16c72850ecr1,lp16c72850ecr236],[14,108914389290,9059448937,15124988375,868366882356,-997949637526,281883098874,68075374101,559999958000,1683766199428,997949637526,142796535322,997949598326,15158397212]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr112,lp16c72850ecr188,lp16c72850ecr113,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr15,lp16c72850ecr237,lp16c72850ecr238,lp16c72850ecr2,lp16c72850ecr1,lp16c72850ecr239],[18,140032786230,11647862919,19489367844,19446413625,-26290091000,91644826126,313999118904,719999946000,45779458844,1642779022256,183595545414,533366953166,330965904726]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr240],[6,46677595410,380145045236,314929168386,61198515138,3882620973,6482137875,554929150386,91215389522,306128448306,52000283730,159104279289,455396472244,6496455948]⟩,⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr183,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr241,lp16c72850ecr180,lp16c72850ecr185,lp16c72850ecr186],[12,828798587570,131769718771,30550124039,24853735079,12992911896,20729517696,8642850500,237955830868,73257831419,33496585579,177634058178,-31118402540,-93355190820]⟩,⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr183,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr241,lp16c72850ecr180,lp16c72850ecr242,lp16c72850ecr243],[12,828798587570,131769718771,30550124039,24853735079,12992911896,20729517696,8642850500,237955830868,73257831419,33496585579,177634058178,-5600,31118396940]⟩,⟨[lp16c72850ecr167,lp16c72850ecr103,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr107,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr172,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr199,lp16c72850ecr244],[6,463535860381,77281741641,32023354809,29175160329,6496455948,3882620973,6482137875,31118394140,32023338009,15559197670,46677593010,42139436079,15559201270]⟩]
private theorem lp16c72850eck12:FQ.allOk 13 lp16c72850ecc12=true:=by decide +kernel
@[reducible] private noncomputable def lp16c72850ecc13:List FQ.C:=[⟨[lp16c72850ecr167,lp16c72850ecr42,lp16c72850ecr26,lp16c72850ecr108,lp16c72850ecr112,lp16c72850ecr183,lp16c72850ecr245,lp16c72850ecr246,lp16c72850ecr172,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr241,lp16c72850ecr180,lp16c72850ecr176,lp16c72850ecr232],[24,2439882959488,777197762946,25985823792,41459035392,17285701000,299336082194,299336082194,186710381640,1841945776326,1338613539492,510995911749,-827617694943,394295270433,1092382375137]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr248,lp16c72850ecr249],[2,15559198470,188173591191,20399505046,1301755412,4315873790,3459692307,268173585191,102553180019,316739637296,127463643881,223266554116,863729904,3459692307,190513941420]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr248,lp16c72850ecr193,lp16c72850ecr212],[2,15559198470,111876198017,159178330823,20399505046,6919384614,8666713955,79999994000,21048765197,82640436126,81085811064,2165485316,8666713955,106069519526,5207021648]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr180,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr248,lp16c72850ecr193,lp16c72850ecr194,lp16c72850ecr250],[2,15559198470,247403462437,20399505046,6919384614,415248507215,327403456437,156576029617,895804022646,1165303926424,2165485316,415248507215,106069519526,5207021648,813163586520]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr248,lp16c72850ecr197,lp16c72850ecr251],[30,233387977050,1386859347599,305992575690,122079511199,64738106850,2937164344369,2586859257599,3124023598368,893312817641,6248047190736,12955948560,2937164344369,102553180019,5565431559490]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr252,lp16c72850ecr221],[2,15559198470,319911608446,119485948866,20399505046,1301755412,4315873790,120605290944,79999994000,126225695876,32206673171,252451391352,863729904,120605290944,234291197274]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr246,lp16c72850ecr169,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr193,lp16c72850ecr196,lp16c72850ecr253,lp16c72850ecr195],[1,7779599235,41082745778,25625643225,10199752523,1082742658,1294206991,22908820186,43652155256,39999997000,-21826077528,18386994707,1727459808,22908820186,45822413063]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr248,lp16c72850ecr251],[2,15559198470,85620411172,119485948866,20399505046,1301755412,4315873790,120605290944,79999994000,126225695876,32206673171,252451391352,863729904,120605290944,234291197274]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr42,lp16c72850ecr106,lp16c72850ecr188,lp16c72850ecr171,lp16c72850ecr246,lp16c72850ecr170,lp16c72850ecr190,lp16c72850ecr207,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr254,lp16c72850ecr255],[10,77795992350,289553523568,101997525230,6508777060,21579368950,283956813178,689553493568,85284929506,126225695876,161033365855,163763063480,4318649520,283956813178,476284853550]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr246,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr211,lp16c72850ecr193,lp16c72850ecr256,lp16c72850ecr208,lp16c72850ecr59],[9,70016393115,442982912942,325258778452,91797772707,30468928028,359999973000,-30468928028,41491442431,105027911868,9744683922,87525480987,30468928028,15547138272,19446413625]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr171,lp16c72850ecr247,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr212,lp16c72850ecr257,lp16c72850ecr258],[2,15559198470,90827432820,222324626414,20399505046,6919384614,177882529072,79999994000,188709955652,53034759763,377419910904,2165485316,5207021648,338431630234,177882529072]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr246,lp16c72850ecr170,lp16c72850ecr207,lp16c72850ecr191,lp16c72850ecr192,lp16c72850ecr193,lp16c72850ecr259,lp16c72850ecr257,lp16c72850ecr256,lp16c72850ecr208],[10,77795992350,506750754937,455752960700,101997525230,10803563125,399999970000,47973580306,191894319224,2160712625,183679039430,8666713955,26366454056,10803563125,8631747580]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr103,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr246,lp16c72850ecr170,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr217,lp16c72850ecr253,lp16c72850ecr260],[6,46677595410,118116920086,355143993738,61198515138,3882620973,6482137875,67423687192,239999982000,54459411442,29175160329,108918821684,121883098634,67423687192,6496455948]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr247,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr226,lp16c72850ecr15,lp16c72850ecr225,lp16c72850ecr261,lp16c72850ecr262],[2,15559198470,267447624166,20399505046,1294206991,2160712625,134572822752,123745396172,31379906603,247490791944,115615886118,217270733278,1082742658,134572822752,230157364434]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr247,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr191,lp16c72850ecr226,lp16c72850ecr15,lp16c72850ecr225,lp16c72850ecr263,lp16c72850ecr173],[2,15559198470,267447624166,20399505046,1294206991,2160712625,134572822752,123745396172,31379906603,247490791944,115615886118,217270733278,1082742658,134572822752,230157364434]⟩,⟨[lp16c72850ecr167,lp16c72850ecr102,lp16c72850ecr6,lp16c72850ecr106,lp16c72850ecr112,lp16c72850ecr113,lp16c72850ecr246,lp16c72850ecr169,lp16c72850ecr180,lp16c72850ecr203,lp16c72850ecr226,lp16c72850ecr15,lp16c72850ecr225,lp16c72850ecr264,lp16c72850ecr265],[2,15559198470,114009381210,20399505046,1294206991,2160712625,95584541682,212823936924,-106411968262,31379906603,38896764640,140551611800,1082742658,95584541682,230157364434]⟩]
private theorem lp16c72850eck13:FQ.allOk 14 lp16c72850ecc13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x289tr2:EvenRules53 64 ⟨29390421146,19190668623,-39999997000,9725053443,21826077528,40000000000,-19665364903,0,7779599235,40000000120,1082742658,1727459808,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp16c72850eck9 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so h.pay.pos ezr d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp16c72850eck9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pos h.pay.pole.1 ut erz d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp16c72850eck9 2 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.pay.pos h.pay.pole.1 ut ezr erz d0x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 0 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut kz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 0 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut kz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 0 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut kz d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 1 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut d0x0 d1x1 d1x2 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 2 ζ h.q.hc h.q.he.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut d0x0 d1x1 d1x2 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 h.pay.floor ut az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f11 lp16c72850eck9 3 ζ h.q.hc h.q.he.1 h.q.hv.2 h.q.hK h.bi h.so h.pay.pos h.pay.pole.1 uk kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 ur hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases splitGap53 h.q.hp (by decide) (25) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 0 ζ h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 av yn ya cm hg ie la high.eq d0x0 d1x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp16c72850eck1 0 d2x0 d3x0 d4x0)
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 5 ζ h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un cm hg ie d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 6 ζ h.q.he.1 h.q.hi h.bi h.pay.pos un cm hg ie d0x0 d1x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 0 ζ h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos um cm hg ie high.eq d0x0 d2x0 d3x2
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 k (38) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un ut hg ie d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut hg ie d0x0 d1x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 1 ζ h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av ie hw high.eq d0x0 d3x0 d3x1
     ·exact False.elim (FQ.f8 lp16c72850eck7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0)
     ·exact False.elim (FQ.f8 lp16c72850eck7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f2 lp16c72850eck1 1 ay d2x1 d3x0)
     ·rcases step53 r (52) with d4x0|d4x0
      ·exact False.elim (FQ.f9 lp16c72850eck8 0 h.q.hv.1 h.b0 h.so hg ie high.eq d0x0 d1x0 d2x1 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lp16c72850eck10 9 ζ h.q.he.1 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut cm hg ie d0x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 2 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut cm hg ie high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f1 lp16c72850eck0 0 d2x0 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (53) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 1 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ay ie lm high.eq d0x0 d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.modT (by decide) (22) with d6x0|d6x0
        ·rcases step53 p (58) with d7x0|d7x0
         ·exact False.elim (FQ.f11 lp16c72850eck9 4 h.q.he.1 h.q.hi un ay lm high.eq d1x0 d3x1 d4x0 d5x0 d6x0 d7x0)
         ·rcases step53 T (87) with d8x0|d8x0
          ·rcases step53 p (62) with d9x0|d9x0
           ·exact False.elim (FQ.f11 lp16c72850eck9 5 h.q.he.1 h.q.hi un ay lm high.eq d1x0 d3x1 d4x0 d5x0 d8x0 d9x0)
           ·rcases splitGap53 h.modT (by decide) (21) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay ie lm high.eq d1x0 d3x1 d4x0 d5x0 d10x0
            ·exact False.elim (FQ.f2 lp16c72850eck1 2 un d8x0 d10x0)
          ·rcases step53 w (86) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie lm high.eq d1x0 d3x1 d5x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 3 ζ h.q.hc h.q.hv.1 h.bi un ay ie lm high.eq d1x0 d3x1 d4x0 d5x0 d6x0 d9x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 r (44) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie lm high.eq d1x0 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ay ie high.eq d0x0 d1x0 d3x1 d4x0 d7x0 d8x0
         ·rcases step53 a (2) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (21) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 5 ζ h.q.hc h.q.hv.1 h.q.ha h.bi un hg ie high.eq high.w2 d3x1 d5x0 d7x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay ie high.eq d0x0 d1x0 d3x1 d9x0 d10x0
           ·rcases step53 w (86) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ya hg ie high.eq d5x0 d6x0 d9x0 d10x0
            ·exact False.elim (FQ.f7 lp16c72850eck6 0 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d8x0 d10x0)
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 6 ζ h.q.hc h.q.hv.1 h.bi un hg ie lm high.eq d3x1 d5x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ay ie high.eq d0x0 d1x0 d3x1 d4x0 d9x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ya ie lm high.w5 d0x0 d1x0 d3x1 d4x0 d5x0
       ·rcases step53 p (47) with d6x0|d6x0
        ·rcases step53 a (6) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq d0x0 d1x0 d3x1 d5x0 d6x0 d7x0
         ·rcases step53 T (83) with d8x0|d8x0
          ·exact False.elim (FQ.f11 lp16c72850eck9 6 h.q.hv.1 h.pay.floor un ie high.eq high.w5 d0x0 d1x0 d3x1 d6x0 d7x0 d8x0)
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp16c72850eck6 1 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor un ie high.eq high.w5 d1x0 d3x1 d6x0 d8x0 d10x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact False.elim (FQ.f7 lp16c72850eck6 1 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.floor ie high.eq high.w5 d0x0 d1x0 d3x1 d6x0 d9x0 d10x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact False.elim (FQ.f7 lp16c72850eck6 1 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d5x0 d7x0)
         ·rcases splitGap53 h.modT (by decide) (21) with d8x0|d8x0
          ·rcases step53 p (48) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d10x0|d10x0
            ·exact False.elim (FQ.f11 lp16c72850eck9 7 h.q.he.1 h.pay.floor un ay high.eq high.w5 d1x0 d3x1 d7x0 d8x0 d9x0 d10x0)
            ·rcases step53 T (83) with d11x0|d11x0
             ·exact False.elim (FQ.f11 lp16c72850eck9 8 h.q.he.1 h.q.hv.1 un ie high.eq high.w5 d0x0 d1x0 d3x1 d7x0 d9x0 d11x0)
             ·rcases h.uCases with d12x0|⟨d12x0,d12x1,d12x2,d12x3,d12x4⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi ya ie high.eq high.w5 d1x0 d6x0 d7x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv high.eq high.w5 d1x0 d3x1 d6x0 d7x0 d8x0 d12x0
           ·rcases step53 r (47) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (23) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq high.w5 d1x0 d3x1 d7x0 d8x0 d11x0
             ·exact False.elim (FQ.f2 lp16c72850eck1 3 h.q.he.1 d10x0 d11x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay ie high.eq d0x0 d1x0 d3x1 d8x0 d10x0 d11x0
             ·rcases step53 T (83) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ie high.eq high.w5 d0x0 d1x0 d3x1 d7x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi ya ie high.w5 d1x0 d3x1 d7x0 d9x0 d10x0 d11x0 d12x0
          ·rcases step53 w (88) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.floor un ie high.eq d1x0 d5x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.floor un ie high.eq high.w5 d1x0 d7x0 d8x0 d9x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
     ·rcases step53 r (42) with d4x0|d4x0
      ·exact False.elim (FQ.f7 lp16c72850eck6 2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d2x1 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck11 15 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x1 d2x2 d2x3 d3x0 d4x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lp16c72850eck0 1 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ie high.eq d0x0 d1x0 d2x3 d3x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp16c72850eck1 1 ay d4x1 d5x0)
       ·rcases step53 p (189) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 1 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ie high.eq d0x0 d1x0 d2x1 d3x0 d4x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ya ie high.eq d0x0 d1x0 d2x1 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ie high.eq d0x0 d1x0 d2x1 d2x2 d3x0 d4x3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lp16c72850eck0 1 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut lm high.eq d0x0 d1x0 d2x1 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x1 d3x0 d4x1 d4x2 d4x3
      ·rcases step53 a (18) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d6x0|d6x0
        ·rcases splitGap53 h.q.hp (by decide) (25) with d7x0|d7x0
         ·rcases step53 a (14) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (24) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·rcases step53 a (7) with d14x0|d14x0
                ·rcases step53 r (46) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 5 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x3 d12x0 d15x0
                 ·exact False.elim (FQ.f5 lp16c72850eck4 0 high.eq d0x0 d1x0 d11x0 d14x0 d15x0)
                ·exact False.elim (FQ.f8 lp16c72850eck7 2 high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d11x0 d13x0 d14x0)
               ·exact False.elim (FQ.f3 lp16c72850eck2 0 h.q.he.2 d2x1 d3x0 d13x0)
              ·exact False.elim (FQ.f4 lp16c72850eck3 0 h.q.he.2 h.bi d2x1 d3x0 d12x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x1 d3x0 d4x3 d9x0 d10x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lp16c72850eck7 3 h.q.he.2 ya hg high.eq high.w5 d2x1 d3x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d3x0 d4x3 d7x0 d8x0 d10x0
          ·rcases step53 k (54) with d9x0|d9x0
           ·exact False.elim (FQ.f8 lp16c72850eck7 4 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d8x0 d9x0)
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases step53 p (74) with d12x0|d12x0
              ·exact False.elim (FQ.f9 lp16c72850eck8 1 h.q.he.2 high.eq high.w5 d1x0 d3x0 d4x3 d7x0 d9x0 d11x0 d12x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 8 ζ h.q.hc h.pay.pole.1 ut hg high.eq high.w5 d0x0 d3x0 d7x0 d8x0 d10x0 d11x0 d12x0
             ·exact False.elim (FQ.f3 lp16c72850eck2 0 h.q.he.2 d2x1 d3x0 d11x0)
            ·exact False.elim (FQ.f4 lp16c72850eck3 0 h.q.he.2 h.bi d2x1 d3x0 d10x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x1 d3x0 d4x3 d6x0 d7x0
        ·rcases step53 w (93) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp16c72850eck13 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d0x0 d2x1 d3x0 d4x3 d6x0 d7x0
         ·exact False.elim (FQ.f7 lp16c72850eck6 3 h.q.he.2 high.eq high.w5 d1x0 d2x1 d3x0 d5x0 d7x0)
       ·rcases step53 p (52) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f3 lp16c72850eck2 1 h.q.hi d2x1 d3x0 d7x0)
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·exact False.elim (FQ.f8 lp16c72850eck7 5 h.pay.floor high.eq high.w5 d0x0 d1x0 d5x0 d6x0 d7x0 d9x0)
           ·exact False.elim (FQ.f3 lp16c72850eck2 0 h.q.he.2 d2x1 d3x0 d9x0)
          ·exact False.elim (FQ.f4 lp16c72850eck3 0 h.q.he.2 h.bi d2x1 d3x0 d8x0)
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f3 lp16c72850eck2 1 h.q.hi d2x1 d3x0 d7x0)
         ·rcases step53 b (0) with d8x0|d8x0
          ·rcases step53 i (0) with d9x0|d9x0
           ·rcases step53 p (54) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lp16c72850eck7 6 h.pay.floor high.eq high.w5 d0x0 d1x0 d5x0 d7x0 d9x0 d10x0)
            ·rcases step53 k (55) with d11x0|d11x0
             ·exact False.elim (FQ.f7 lp16c72850eck6 4 high.eq high.w5 d0x0 d1x0 d5x0 d7x0 d9x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 9 ζ h.q.hc h.pay.pole.1 h.pay.floor ut high.eq high.w5 d1x0 d3x0 d5x0 d7x0 d8x0 d9x0 d11x0
           ·exact False.elim (FQ.f3 lp16c72850eck2 0 h.q.he.2 d2x1 d3x0 d9x0)
          ·exact False.elim (FQ.f4 lp16c72850eck3 0 h.q.he.2 h.bi d2x1 d3x0 d8x0)
     ·exact False.elim (FQ.f6 lp16c72850eck5 0 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ie lm high.eq high.w5 d0x0 d1x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ie lm high.eq high.w5 d0x0 d1x0 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 11 ζ h.q.he.1 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 av ie lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 12 ζ h.q.he.1 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 av ie lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp16c72850eck12 13 ζ h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x289tr2

section ProofsLocalPay71PriceProofE6463x98
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpf602f21f53r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpf602f21f53r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpf602f21f53r2:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpf602f21f53r3:FQ.R:=.le (.add (.k 685) (.k 1)) (.v 1)
private noncomputable def lpf602f21f53r4:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 342))
private noncomputable def lpf602f21f53r5:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpf602f21f53r6:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpf602f21f53r7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpf602f21f53r8:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpf602f21f53r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpf602f21f53r10:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpf602f21f53r11:FQ.R:=.le (.v 2) (.add (.v 3) (.v 1))
private noncomputable def lpf602f21f53r12:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lpf602f21f53r13:FQ.R:=.le (.mul (1024) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 2)))
private noncomputable def lpf602f21f53r14:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def lpf602f21f53r15:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def lpf602f21f53r16:FQ.R:=.le (.v 2) (.add (.v 3) (.v 0))
private noncomputable def lpf602f21f53r17:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lpf602f21f53r18:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def lpf602f21f53r19:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpf602f21f53r20:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpf602f21f53r21:FQ.R:=.le (.add (.k 4096) (.k 1)) (.v 4)
private noncomputable def lpf602f21f53r22:FQ.R:=.le (.v 3) (.k 2048)
private noncomputable def lpf602f21f53r23:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpf602f21f53r24:FQ.R:=.le (.k 1024) (.v 1)
private noncomputable def lpf602f21f53r25:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpf602f21f53r26:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpf602f21f53r27:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lpf602f21f53r28:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lpf602f21f53r29:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lpf602f21f53r30:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpf602f21f53r31:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def lpf602f21f53r32:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 342))
private noncomputable def lpf602f21f53r33:FQ.R:=.le (.add (.k 1367) (.k 1)) (.v 1)
private noncomputable def lpf602f21f53r34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpf602f21f53r35:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpf602f21f53r36:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpf602f21f53r37:FQ.R:=.eq (.v 5) (.mul (3) (.k 1024))
private noncomputable def lpf602f21f53r38:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 1023))
private noncomputable def lpf602f21f53r39:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpf602f21f53r40:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (1024) (.k 2))
private noncomputable def lpf602f21f53r41:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 409))
private noncomputable def lpf602f21f53r42:FQ.R:=.le (.add (.k 1229) (.k 1)) (.v 5)
private noncomputable def lpf602f21f53r43:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpf602f21f53r44:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpf602f21f53r45:FQ.R:=.le (.mul (1024) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lpf602f21f53r46:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lpf602f21f53r47:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lpf602f21f53r48:FQ.R:=.le (.v 6) (.k 852)
private noncomputable def lpf602f21f53r49:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def lpf602f21f53r50:FQ.R:=.le (.mul (2) (.add (.k 342) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lpf602f21f53r51:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpf602f21f53r52:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpf602f21f53r53:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpf602f21f53r54:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lpf602f21f53r55:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r56:FQ.R:=.le (.v 4) (.k 685)
private noncomputable def lpf602f21f53r57:FQ.R:=.le (.mul (1024) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 1)))
private noncomputable def lpf602f21f53r58:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 3) (.v 0))
private noncomputable def lpf602f21f53r59:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 342))
private noncomputable def lpf602f21f53r60:FQ.R:=.le (.k 1024) (.v 2)
private noncomputable def lpf602f21f53r61:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpf602f21f53r62:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lpf602f21f53r63:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lpf602f21f53r64:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lpf602f21f53r65:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 341))
private noncomputable def lpf602f21f53r66:FQ.R:=.le (.sub (.v 3) (.v 4)) (.v 3)
private noncomputable def lpf602f21f53r67:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def lpf602f21f53r68:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpf602f21f53r69:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpf602f21f53r70:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lpf602f21f53r71:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpf602f21f53r72:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lpf602f21f53r73:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpf602f21f53r74:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpf602f21f53r75:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpf602f21f53r76:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpf602f21f53r77:FQ.R:=.le (.v 6) (.k 684)
private noncomputable def lpf602f21f53r78:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpf602f21f53r79:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpf602f21f53r80:FQ.R:=.eq (.v 4) (.mul (3) (.k 1024))
private noncomputable def lpf602f21f53r81:FQ.R:=.le (.add (.k 4097) (.k 1)) (.v 6)
private noncomputable def lpf602f21f53r82:FQ.R:=.le (.v 3) (.k 2049)
private noncomputable def lpf602f21f53r83:FQ.R:=.le (.add (.v 1) (.mul (3) (.v 3))) (.v 4)
private noncomputable def lpf602f21f53r84:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 4) (.v 2))) (.v 0))
private noncomputable def lpf602f21f53r85:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lpf602f21f53r86:FQ.R:=.le (.sub (.v 7) (.mul (2) (.v 3))) (.mul (4) (.k 0))
private noncomputable def lpf602f21f53r87:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpf602f21f53r88:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpf602f21f53r89:FQ.R:=.le (.mul (1024) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 1)) (.v 5)))
private noncomputable def lpf602f21f53r90:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lpf602f21f53r91:FQ.R:=.le (.v 7) (.k 853)
private noncomputable def lpf602f21f53r92:FQ.R:=.le (.v 2) (.add (.k 1) (.sub (.v 2) (.v 3)))
private noncomputable def lpf602f21f53r93:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpf602f21f53r94:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpf602f21f53r95:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 5))
private noncomputable def lpf602f21f53r96:FQ.R:=.eq (.v 6) (.mul (3) (.k 1024))
private noncomputable def lpf602f21f53r97:FQ.R:=.le (.add (.k 4096) (.k 1)) (.v 7)
private noncomputable def lpf602f21f53r98:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 0))
private noncomputable def lpf602f21f53r99:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpf602f21f53r100:FQ.R:=.le (.k 1024) (.v 4)
private noncomputable def lpf602f21f53r101:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lpf602f21f53r102:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lpf602f21f53r103:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (1024) (.k 2))
private noncomputable def lpf602f21f53r104:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 409))
private noncomputable def lpf602f21f53r105:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpf602f21f53r106:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpf602f21f53r107:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpf602f21f53r108:FQ.R:=.le (.mul (1024) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 3)) (.v 0)))
private noncomputable def lpf602f21f53r109:FQ.R:=.eq (.v 1) (.k 1024)
private noncomputable def lpf602f21f53r110:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lpf602f21f53r111:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 0))) (.v 2)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lpf602f21f53r112:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpf602f21f53r113:FQ.R:=.le (.v 8) (.k 3352)
private noncomputable def lpf602f21f53r114:FQ.R:=.le (.v 2) (.k 4)
private noncomputable def lpf602f21f53r115:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpf602f21f53r116:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6)))
private noncomputable def lpf602f21f53r117:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 6))))) (.mul (2) (.v 8))
private noncomputable def lpf602f21f53r118:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 0))
private noncomputable def lpf602f21f53r119:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 7)
private noncomputable def lpf602f21f53r120:FQ.R:=.le (.v 8) (.k 3356)
private noncomputable def lpf602f21f53r121:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def lpf602f21f53r122:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpf602f21f53r123:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lpf602f21f53r124:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpf602f21f53r125:FQ.R:=.le (.mul (1024) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 2)))
private noncomputable def lpf602f21f53r126:FQ.R:=.eq (.v 3) (.k 1024)
private noncomputable def lpf602f21f53r127:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lpf602f21f53r128:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 2))) (.v 0)) (.v 5))) (.mul (15) (.v 5))) (.mul (42) (.v 6))) (.k 21)) (.mul (15) (.v 0))) (.mul (20) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6))))) (.mul (2) (.v 9))
private noncomputable def lpf602f21f53r129:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lpf602f21f53r130:FQ.R:=.le (.v 9) (.k 3352)
private noncomputable def lpf602f21f53r131:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 1))
private noncomputable def lpf602f21f53r132:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (7114500519) (.sub (.v 0) (.v 1))) (.mul (5556563966) (.v 1))) (.mul (-5346388494) (.v 2))) (.mul (2499867070) (.v 3))) (.mul (1875515905) (.sub (.v 4) (.v 5)))) (.mul (-3127882890) (.v 6))) (.mul (-2499249947) (.sub (.v 7) (.v 5)))) (.mul (623132920) (.v 8))) (.mul (5000) (.v 6))) (.mul (6000) (.v 9))) (.mul (6000) (.v 10))) (.k 0)
private noncomputable def lpf602f21f53r133:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpf602f21f53r134:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpf602f21f53r135:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpf602f21f53r136:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpf602f21f53r137:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf602f21f53r138:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpf602f21f53r139:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lpf602f21f53r140:FQ.R:=.le (.k 1024) (.v 10)
private noncomputable def lpf602f21f53r141:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.neg (.k 1)))
private noncomputable def lpf602f21f53r142:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpf602f21f53r143:FQ.R:=.le (.mul (1024) (.add (.neg (.k 1)) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf602f21f53r144:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpf602f21f53r145:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpf602f21f53r146:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.k 0))
private noncomputable def lpf602f21f53r147:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r148:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lpf602f21f53r149:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r150:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lpf602f21f53r151:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def lpf602f21f53r152:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpf602f21f53r153:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def lpf602f21f53r154:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r155:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1))
private noncomputable def lpf602f21f53r156:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lpf602f21f53r157:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r158:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpf602f21f53r159:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpf602f21f53r160:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lpf602f21f53r161:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpf602f21f53r162:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lpf602f21f53r163:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def lpf602f21f53r164:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpf602f21f53r165:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r166:FQ.R:=.le (.mul (1024) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf602f21f53r167:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r168:FQ.R:=.le (.sub (.v 10) (.k 1024)) (.v 8)
private noncomputable def lpf602f21f53r169:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.k 2))
private noncomputable def lpf602f21f53r170:FQ.R:=.le (.mul (2) (.add (.k 409) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r171:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpf602f21f53r172:FQ.R:=.le (.mul (1024) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf602f21f53r173:FQ.R:=.eq (.v 10) (.k 1024)
private noncomputable def lpf602f21f53r174:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lpf602f21f53r175:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpf602f21f53r176:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r177:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def lpf602f21f53r178:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r179:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 9) (.mul (2) (.v 5)))
private noncomputable def lpf602f21f53r180:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r181:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 342))
private noncomputable def lpf602f21f53r182:FQ.R:=.le (.add (.k 1367) (.k 1)) (.v 7)
private noncomputable def lpf602f21f53r183:FQ.R:=.le (.add (.k 854) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r184:FQ.R:=.le (.v 7) (.k 1367)
private noncomputable def lpf602f21f53r185:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.k 1)
private noncomputable def lpf602f21f53r186:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def lpf602f21f53r187:FQ.R:=.le (.mul (2) (.add (.k 342) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r188:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpf602f21f53r189:FQ.R:=.eq (.v 10) (.mul (3) (.k 1024))
private noncomputable def lpf602f21f53r190:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def lpf602f21f53r191:FQ.R:=.le (.v 7) (.k 4096)
private noncomputable def lpf602f21f53r192:FQ.R:=.le (.mul (2) (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r193:FQ.R:=.le (.mul (1024) (.add (.k 7) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpf602f21f53r194:FQ.R:=.le (.add (.k 2049) (.k 1)) (.v 4)
private noncomputable def lpf602f21f53r195:FQ.R:=.le (.add (.k 2048) (.k 1)) (.v 3)
private noncomputable def lpf602f21f53r196:FQ.R:=.le (.v 4) (.k 2050)
private noncomputable def lpf602f21f53r197:FQ.R:=.le (.mul (2) (.add (.k 1024) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpf602f21f53r198:FQ.R:=.le (.add (.k 2050) (.k 1)) (.v 4)
private noncomputable def lpf602f21f53r199:FQ.R:=.le (.v 7) (.k 4098)
private noncomputable def lpf602f21f53r200:FQ.R:=.le (.add (.k 4098) (.k 1)) (.v 7)
private noncomputable def lpf602f21f53r201:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpf602f21f53r202:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 11)) (.v 0))
private noncomputable def lpf602f21f53r203:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 11)) (.v 4))
private noncomputable def lpf602f21f53r204:FQ.R:=.le (.v 7) (.k 1229)
private noncomputable def lpf602f21f53r205:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 11) (.v 0))) (.v 6))
private noncomputable def lpf602f21f53r206:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 341))
private noncomputable def lpf602f21f53r207:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 11))
private noncomputable def lpf602f21f53r208:FQ.R:=.le (.v 11) (.k 1)
private noncomputable def lpf602f21f53r209:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpf602f21f53r210:FQ.R:=.le (.k 2) (.v 11)
private noncomputable def lpf602f21f53r211:FQ.R:=.eq (.v 10) (.mul (2) (.k 1024))
private noncomputable def lpf602f21f53r212:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lpf602f21f53r213:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.k 7))
private noncomputable def lpf602f21f53r214:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1024))
private noncomputable def lpf602f21f53r215:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lpf602f21f53r216:FQ.R:=.eq (.v 11) (.k 1)
private noncomputable def lpf602f21f53r217:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpf602f21f53r218:FQ.R:=.le (.v 11) (.add (.k 1) (.sub (.v 11) (.v 12)))
private noncomputable def lpf602f21f53r219:FQ.R:=.le (.sub (.v 11) (.v 12)) (.mul (2) (.k 1))
private noncomputable def lpf602f21f53r220:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lpf602f21f53r221:FQ.R:=.le (.v 12) (.k 6802)
private noncomputable def lpf602f21f53r222:FQ.R:=.le (.sub (.v 11) (.v 12)) (.v 11)
private noncomputable def lpf602f21f53r223:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 11) (.v 12))
private noncomputable def lpf602f21f53r224:FQ.R:=.le (.v 12) (.k 6784)
private noncomputable def lpf602f21f53r225:FQ.R:=.le (.sub (.v 11) (.v 12)) (.mul (2) (.k 3))
private noncomputable def lpf602f21f53r226:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 11) (.v 12))
private noncomputable def lpf602f21f53r227:FQ.R:=.le (.v 3) (.k 854)
private noncomputable def lpf602f21f53r228:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpf602f21f53r229:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lpf602f21f53r230:FQ.R:=.le (.v 12) (.k 6777)
private noncomputable def lpf602f21f53r231:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 11) (.v 12))
private noncomputable def lpf602f21f53r232:FQ.R:=.le (.v 7) (.k 4097)
private noncomputable def lpf602f21f53r233:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 11)) (.v 6))) (.mul (4) (.v 9))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 13)
private noncomputable def lpf602f21f53r234:FQ.R:=.le (.v 13) (.k 6790)
@[reducible] private noncomputable def lpf602f21f53c0:List FQ.C:=[⟨[lpf602f21f53r0,lpf602f21f53r1],[1,1]⟩,⟨[lpf602f21f53r1,lpf602f21f53r0],[1,1]⟩]
private theorem lpf602f21f53k0:FQ.allOk 1 lpf602f21f53c0=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c1:List FQ.C:=[⟨[lpf602f21f53r2,lpf602f21f53r3,lpf602f21f53r4],[1,1,1]⟩]
private theorem lpf602f21f53k1:FQ.allOk 2 lpf602f21f53c1=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c2:List FQ.C:=[⟨[lpf602f21f53r2,lpf602f21f53r5,lpf602f21f53r6,lpf602f21f53r7,lpf602f21f53r8],[3,2,1,1,2]⟩]
private theorem lpf602f21f53k2:FQ.allOk 4 lpf602f21f53c2=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c3:List FQ.C:=[⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r11,lpf602f21f53r12,lpf602f21f53r13],[2,2,2,2,1]⟩,⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r11,lpf602f21f53r14,lpf602f21f53r13],[2,2,2,2,1]⟩,⟨[lpf602f21f53r15,lpf602f21f53r16,lpf602f21f53r14,lpf602f21f53r17,lpf602f21f53r13],[2,2,2,-2,1]⟩,⟨[lpf602f21f53r15,lpf602f21f53r16,lpf602f21f53r18,lpf602f21f53r17,lpf602f21f53r13],[2,2,2,-2,1]⟩,⟨[lpf602f21f53r9,lpf602f21f53r19,lpf602f21f53r20,lpf602f21f53r21,lpf602f21f53r22,lpf602f21f53r23],[4,1,1,1,2,3]⟩]
private theorem lpf602f21f53k3:FQ.allOk 5 lpf602f21f53c3=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c4:List FQ.C:=[⟨[lpf602f21f53r2,lpf602f21f53r24,lpf602f21f53r25,lpf602f21f53r26,lpf602f21f53r27,lpf602f21f53r28,lpf602f21f53r29],[19,8,2,3,3,6,12]⟩,⟨[lpf602f21f53r2,lpf602f21f53r30,lpf602f21f53r26,lpf602f21f53r31,lpf602f21f53r27,lpf602f21f53r32,lpf602f21f53r33],[19,2,5,8,5,8,10]⟩,⟨[lpf602f21f53r2,lpf602f21f53r19,lpf602f21f53r34,lpf602f21f53r35,lpf602f21f53r36,lpf602f21f53r37,lpf602f21f53r38],[5,3,3,3,1,-4,6]⟩]
private theorem lpf602f21f53k4:FQ.allOk 6 lpf602f21f53c4=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c5:List FQ.C:=[⟨[lpf602f21f53r2,lpf602f21f53r19,lpf602f21f53r34,lpf602f21f53r35,lpf602f21f53r39,lpf602f21f53r40,lpf602f21f53r41,lpf602f21f53r42],[2,7,3,1,1,1,2,3]⟩,⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r43,lpf602f21f53r44,lpf602f21f53r45,lpf602f21f53r46,lpf602f21f53r47,lpf602f21f53r48],[10,4,6,2,5,8,2,10]⟩,⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r43,lpf602f21f53r44,lpf602f21f53r45,lpf602f21f53r46,lpf602f21f53r49,lpf602f21f53r50],[10,4,6,2,5,8,10,2]⟩,⟨[lpf602f21f53r2,lpf602f21f53r24,lpf602f21f53r51,lpf602f21f53r52,lpf602f21f53r53,lpf602f21f53r54,lpf602f21f53r55,lpf602f21f53r56],[11,12,-10,2,5,5,10,18]⟩,⟨[lpf602f21f53r2,lpf602f21f53r30,lpf602f21f53r26,lpf602f21f53r57,lpf602f21f53r31,lpf602f21f53r27,lpf602f21f53r58,lpf602f21f53r49],[9,2,5,5,8,5,2,10]⟩,⟨[lpf602f21f53r2,lpf602f21f53r24,lpf602f21f53r51,lpf602f21f53r52,lpf602f21f53r53,lpf602f21f53r54,lpf602f21f53r59,lpf602f21f53r55],[29,12,-10,2,5,5,18,10]⟩,⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r60,lpf602f21f53r61,lpf602f21f53r62,lpf602f21f53r63,lpf602f21f53r64,lpf602f21f53r65],[6,4,2,2,2,3,3,3]⟩,⟨[lpf602f21f53r2,lpf602f21f53r19,lpf602f21f53r34,lpf602f21f53r66,lpf602f21f53r67,lpf602f21f53r68,lpf602f21f53r69,lpf602f21f53r70],[5,3,3,3,4,1,3,6]⟩,⟨[lpf602f21f53r9,lpf602f21f53r71,lpf602f21f53r72,lpf602f21f53r73,lpf602f21f53r74,lpf602f21f53r75,lpf602f21f53r76,lpf602f21f53r77],[3,3,4,3,1,3,2,8]⟩,⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r43,lpf602f21f53r78,lpf602f21f53r79,lpf602f21f53r80,lpf602f21f53r81,lpf602f21f53r82],[3,2,1,1,3,2,3,3]⟩]
private theorem lpf602f21f53k5:FQ.allOk 7 lpf602f21f53c5=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c6:List FQ.C:=[⟨[lpf602f21f53r2,lpf602f21f53r19,lpf602f21f53r34,lpf602f21f53r83,lpf602f21f53r67,lpf602f21f53r84,lpf602f21f53r85,lpf602f21f53r86,lpf602f21f53r70],[10,12,6,6,8,2,9,9,12]⟩,⟨[lpf602f21f53r2,lpf602f21f53r87,lpf602f21f53r88,lpf602f21f53r53,lpf602f21f53r89,lpf602f21f53r31,lpf602f21f53r90,lpf602f21f53r91],[7,2,6,3,3,4,3,6]⟩,⟨[lpf602f21f53r9,lpf602f21f53r10,lpf602f21f53r92,lpf602f21f53r93,lpf602f21f53r94,lpf602f21f53r95,lpf602f21f53r96,lpf602f21f53r97,lpf602f21f53r98],[3,2,3,1,1,6,8,6,3]⟩]
private theorem lpf602f21f53k6:FQ.allOk 8 lpf602f21f53c6=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c7:List FQ.C:=[⟨[lpf602f21f53r2,lpf602f21f53r19,lpf602f21f53r99,lpf602f21f53r35,lpf602f21f53r100,lpf602f21f53r101,lpf602f21f53r102,lpf602f21f53r103,lpf602f21f53r104,lpf602f21f53r105],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[lpf602f21f53r106,lpf602f21f53r107,lpf602f21f53r53,lpf602f21f53r108,lpf602f21f53r109,lpf602f21f53r110,lpf602f21f53r111,lpf602f21f53r112,lpf602f21f53r113,lpf602f21f53r114],[1170,114,894,580,2796,314,29,1874,58,1460]⟩,⟨[lpf602f21f53r2,lpf602f21f53r115,lpf602f21f53r26,lpf602f21f53r31,lpf602f21f53r116,lpf602f21f53r117,lpf602f21f53r118,lpf602f21f53r119,lpf602f21f53r120,lpf602f21f53r121],[23,20,21,40,1,1,20,40,2,30]⟩]
private theorem lpf602f21f53k7:FQ.allOk 9 lpf602f21f53c7=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c8:List FQ.C:=[⟨[lpf602f21f53r122,lpf602f21f53r123,lpf602f21f53r124,lpf602f21f53r105,lpf602f21f53r125,lpf602f21f53r126,lpf602f21f53r127,lpf602f21f53r128,lpf602f21f53r129,lpf602f21f53r130,lpf602f21f53r131],[1460,1170,114,894,580,2796,314,29,1874,58,1460]⟩]
private theorem lpf602f21f53k8:FQ.allOk 10 lpf602f21f53c8=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c9:List FQ.C:=[⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r135,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r23,lpf602f21f53r141],[2,1246265840,6255755780,2362361982,6255829782,1868405022,1247468084,1247492084,12000,12000,5702904652,1875515905]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r142,lpf602f21f53r140,lpf602f21f53r6,lpf602f21f53r1,lpf602f21f53r143],[2,1246265840,19320118468,4387350758,7503223864,7503247864,12000,6255755780,12000,12511437558,14536426334,1252361985]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r144,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r145,lpf602f21f53r146],[1,623132920,2085239593,1319100862,108435786,1666372339,1042638297,623746042,6000,6000,2115383502,416438804]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r23,lpf602f21f53r147,lpf602f21f53r148,lpf602f21f53r146],[2,1246265840,7503223864,11113127932,3115873106,1247492084,12000,12000,10692776988,9998234034,1247468084,2499249947]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r149,lpf602f21f53r150,lpf602f21f53r1],[1,623132920,1252361985,4650611294,941313394,2499249947,623746042,6000,6000,1875515905,2498632824,383249322]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r23,lpf602f21f53r147,lpf602f21f53r149,lpf602f21f53r151,lpf602f21f53r145],[1,623132920,1252361985,1557936553,623746042,6000,6000,5346388494,2499867070,1875515905,2499249947,5556563966]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r150,lpf602f21f53r153],[3,1869398760,9383633670,4916772974,565174955,5238984614,1871238126,18000,18000,5626547715,2978368018,3367782488]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r23,lpf602f21f53r154,lpf602f21f53r155],[1,623132920,3751611932,3057314019,1557936553,623746042,6000,6000,2499249947,5346388494,2499867070,623734042]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r156,lpf602f21f53r157],[1,623132920,1443986646,3884112650,749688733,2307625286,623746042,6000,6000,191624661,2115383502,1683891244]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r140,lpf602f21f53r159,lpf602f21f53r160,lpf602f21f53r161,lpf602f21f53r150],[1,623132920,3127877890,5556563966,1557936553,6000,623734042,6000,5346388494,1875515905,2499249947,2498632824]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r140,lpf602f21f53r159,lpf602f21f53r160,lpf602f21f53r162,lpf602f21f53r154],[1,623132920,3127877890,5556563966,1557936553,6000,623734042,6000,5346388494,1875515905,2499249947,2499867070]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r140,lpf602f21f53r159,lpf602f21f53r146,lpf602f21f53r163],[2,1246265840,6255755780,1102852113,1259509869,4375382975,12000,1247468084,12000,-6808754912,1875515905,3127914891]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r164,lpf602f21f53r140,lpf602f21f53r165,lpf602f21f53r148,lpf602f21f53r146],[2,1246265840,7503223864,11113127932,3115873106,11940269072,12000,10692776988,12000,9998234034,1247468084,2499249947]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r164,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r148,lpf602f21f53r166],[1,623132920,3751611932,557446949,1557936553,5970134536,6000,5346388494,6000,4999117017,623734042,1249933535]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r165,lpf602f21f53r23],[1,623132920,3127877890,2433579977,934202511,623734042,623746042,6000,6000,1875515905,1252398986,2851452326]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r140,lpf602f21f53r165,lpf602f21f53r159,lpf602f21f53r161,lpf602f21f53r146],[2,1246265840,6255755780,11113127932,3115873106,12000,1247468084,12000,6255829782,10692776988,1247468084,1875515905]⟩]
private theorem lpf602f21f53k9:FQ.allOk 11 lpf602f21f53c9=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c10:List FQ.C:=[⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r164,lpf602f21f53r140,lpf602f21f53r167,lpf602f21f53r155,lpf602f21f53r146],[2,1246265840,7503223864,11113127932,3115873106,11940269072,12000,10692776988,12000,9998234034,1247468084,2499249947]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r164,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r155,lpf602f21f53r166],[1,623132920,3751611932,557446949,1557936553,5970134536,6000,5346388494,6000,4999117017,623734042,1249933535]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r167,lpf602f21f53r23],[1,623132920,3127877890,2433579977,934202511,623734042,623746042,6000,6000,1875515905,1252398986,2851452326]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r140,lpf602f21f53r157,lpf602f21f53r121,lpf602f21f53r159,lpf602f21f53r161],[1,623132920,1252361985,5556563966,1557936553,6000,623734042,6000,1875515905,2498632824,5346388494,2499249947]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r164,lpf602f21f53r140,lpf602f21f53r152,lpf602f21f53r55],[1,623132920,3127877890,2433579977,934202511,623734042,3475198368,6000,2851452326,6000,1875515905,1252398986]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r168,lpf602f21f53r140,lpf602f21f53r169,lpf602f21f53r170],[1,2085239593,2115383502,1319100862,108435786,1666372339,623746042,6000,623132920,623138920,416438804,1042638297]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r174,lpf602f21f53r175,lpf602f21f53r176,lpf602f21f53r177],[10,6231329200,4176735524,15579365530,11113127932,53463884940,15286570095,44452451728,3118730210,3118670210,4875787512,5574469490]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r174,lpf602f21f53r175,lpf602f21f53r178],[2,1246265840,3760819612,4875787512,3115873106,1247468084,10692776988,619420263,4989860336,623746042,623734042,3760893614]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r8,lpf602f21f53r180,lpf602f21f53r181],[5,3115664600,11260309819,23076252860,3118730210,2499249947,26731942470,9996969788,30000,15286570095,12499335350,619420263]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r178,lpf602f21f53r181,lpf602f21f53r182],[5,3115664600,17374937857,7789682765,3118730210,5556563966,26731942470,22226225864,30000,12499335350,12848676339,15286570095]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r178,lpf602f21f53r8],[2,1246265840,3760819612,7991660618,1247492084,1247468084,10692776988,619420263,4989860336,12000,3760893614,4875787512]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r183],[2,1246265840,3760819612,4875787512,3115873106,1247492084,1247468084,10692776988,619420263,4989860336,12000,3760893614]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r183],[2,1246265840,3760819612,4875787512,3115873106,12000,1247468084,1247468084,10692776988,619420263,4989860336,3760893614]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r140,lpf602f21f53r23,lpf602f21f53r176,lpf602f21f53r178,lpf602f21f53r184],[1,623132920,1252361985,5556563966,1557936553,6000,623734042,6000,5346388494,1875515905,2499867070,2499249947]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r185,lpf602f21f53r186,lpf602f21f53r180,lpf602f21f53r181],[10,6231329200,15579365530,60000,6237340420,4998499894,38177314845,19993939576,15286570095,23339090647,24998670700,24577931173]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r8,lpf602f21f53r187],[5,3115664600,3760708609,10576917510,30000,3118670210,4999117017,26731942470,6249667675,19996438068,2787234745,1880446807]⟩]
private theorem lpf602f21f53k10:FQ.allOk 11 lpf602f21f53c10=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c11:List FQ.C:=[⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r185,lpf602f21f53r186,lpf602f21f53r188,lpf602f21f53r177],[11,6854462120,66000,6861074462,15087745777,57399885022,23973489734,60350917108,1410388412,8226671315,17137302083,20448441698]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r185,lpf602f21f53r188,lpf602f21f53r178],[6,3738797520,16453342630,36000,3742404252,3742404252,28317511352,1858260789,14969581008,3760819612,9347619318,11282680842]⟩,⟨[lpf602f21f53r132,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r23,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r191,lpf602f21f53r192,lpf602f21f53r193],[6,25854353286,5605104063,3742515255,3742476252,36000,17108269944,-2492567680,1246265840,18767156337,18767267340,3757085955]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r99,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r171,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r22,lpf602f21f53r145,lpf602f21f53r194],[15,41270287986,13280365770,23369048295,9356190630,90000,2823940182,5064341528,3115664600,9240090540,22490661990,16836977847]⟩,⟨[lpf602f21f53r132,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r195,lpf602f21f53r196,lpf602f21f53r197],[15,45859710285,23369048295,9356190630,90000,7497749841,80195827410,23759580164,3115664600,37498006050,33780929457,31922668668]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r23,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r195,lpf602f21f53r198,lpf602f21f53r199],[3,9383633670,16669691898,4673809659,1871238126,18000,16039165482,-1246283840,623132920,7499601210,5626547715,7497749841]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r200],[12,26281439250,8547624177,3696036216,14999202420,7484952504,72000,5626547715,4159852248,17521055500,2492531680,13140941631]⟩]
private theorem lpf602f21f53k11:FQ.allOk 11 lpf602f21f53c11=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c12:List FQ.C:=[⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r201,lpf602f21f53r19,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r168,lpf602f21f53r140,lpf602f21f53r202,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r145,lpf602f21f53r204],[1,1877944355,625582370,941930517,623746042,6000,623132920,4374170730,1249933535,-1875515905,346654354,2114766379,3124832317]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r138,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r206,lpf602f21f53r177,lpf602f21f53r188],[1,623132920,1380111759,623746042,2371500173,7114500519,5346388494,2307625286,4742994346,6000,623734042,2115383502,1557936553]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r206,lpf602f21f53r8],[1,623132920,2085239593,2115383502,623746042,1666372339,4999117017,5346388494,1249933535,3332738678,6000,623734042,557446949]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r206,lpf602f21f53r178],[3,1869398760,8755585849,9171942057,4673809659,1871238126,2499249947,7497749841,16039165482,4998481894,18000,1871202126,7499601210]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r201,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r207],[9,5608196280,3127442056,1889580485,14021428977,54000,5613606378,9365366314,35599285805,38724729098,11249401815,33737052354,9392767348]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r208,lpf602f21f53r178],[1,623132920,2398750248,3369181040,1557936553,6000,623734042,729127642,2499249947,5346388494,2081983326,311867021,2499867070]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r209,lpf602f21f53r210,lpf602f21f53r207],[9,5608196280,12492808370,14021428977,54000,5613606378,16868553177,29359362784,11249401815,33737052354,9365366314,11254946799,28123499976]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r205,lpf602f21f53r202,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r211,lpf602f21f53r212],[6,13763836544,8935104054,30580371,5621002731,3742476252,36000,3124832317,1878598479,7495898472,2079926124,-1246365844,-3738797520]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r99,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r202,lpf602f21f53r203,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r213],[15,37534423677,12963263184,32298172494,14138196354,18739755303,9356190630,90000,9383744673,-9383744673,-24998908546,3115664600,9374496951]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r97,lpf602f21f53r195,lpf602f21f53r214],[3,14870213887,4673809659,1871238126,18000,5556563966,16669691898,16039165482,9866844092,623132920,9171942057,7499601210,11043144183]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r168,lpf602f21f53r205,lpf602f21f53r202,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r215],[6,13763836544,8935104054,30580371,5621002731,3742476252,36000,2492431676,3124832317,1878598479,7495898472,2079926124,1246365844]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r19,lpf602f21f53r137,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r168,lpf602f21f53r140,lpf602f21f53r203,lpf602f21f53r159,lpf602f21f53r216,lpf602f21f53r169],[5,15639389450,7449002619,1584817227,9374499992,30000,3118670210,3115664600,9371524382,-3127914891,-10766057498,-3127914891,3124832317]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r203,lpf602f21f53r217,lpf602f21f53r159,lpf602f21f53r216,lpf602f21f53r172,lpf602f21f53r173],[3,1869398760,9383633670,7295191906,4673809659,18000,1871202126,5622851059,9374499992,-21458834486,5622851059,3749800605,11245684118]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r203,lpf602f21f53r217,lpf602f21f53r159,lpf602f21f53r216,lpf602f21f53r211,lpf602f21f53r212],[3,9383633670,6045258371,924009054,3749800605,18000,1871202126,623116919,3124832317,-11459366206,623116919,-623182922,-1869398760]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r203,lpf602f21f53r217,lpf602f21f53r159,lpf602f21f53r216,lpf602f21f53r189,lpf602f21f53r190],[3,9383633670,6045258371,924009054,3749800605,18000,1871202126,623116919,3124832317,-11459366206,623116919,-50002,623132920]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r168,lpf602f21f53r203,lpf602f21f53r217,lpf602f21f53r159,lpf602f21f53r216,lpf602f21f53r215],[3,9383633670,6045258371,924009054,3749800605,18000,1871202126,1246215838,623116919,3124832317,-11459366206,623116919,623182922]⟩]
private theorem lpf602f21f53k12:FQ.allOk 12 lpf602f21f53c12=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c13:List FQ.C:=[⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r218,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r174,lpf602f21f53r175,lpf602f21f53r176,lpf602f21f53r219],[5,3115664600,9042953524,7789682765,6255718779,6246622102,24995585085,26731942470,6249667675,25004651762,1559365105,1559335105,9392767348,6255718779]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r220,lpf602f21f53r206,lpf602f21f53r221,lpf602f21f53r178],[3,1869398760,8755585849,9172090557,4673809659,1871247126,2499272447,7497839841,16039165482,4998571894,4500,1871247126,4500,7499781210]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r218,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r176,lpf602f21f53r219],[5,3115664600,9042953524,7789682765,3118730210,6255718779,6246622102,24995585085,26731942470,6249667675,25004651762,30000,9392767348,6255718779]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r138,lpf602f21f53r222,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r176,lpf602f21f53r223,lpf602f21f53r177,lpf602f21f53r188],[20,12462658400,12474920840,5170883794,-5170883794,28458002076,106927769880,43567063823,103490120716,120000,5641553648,5170883794,37136786246,31158731060]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r220,lpf602f21f53r224,lpf602f21f53r8,lpf602f21f53r180,lpf602f21f53r181],[5,3115664600,11260279819,23076500360,3118745210,37500,2499272447,26731942470,9997134788,7500,7500,15286817595,12499635350,619472763]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r222,lpf602f21f53r140,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r179,lpf602f21f53r223,lpf602f21f53r178,lpf602f21f53r184],[1,623132920,3127877890,5556563966,1557936553,623746042,1875515905,3751037810,-1875515905,5346388494,6000,1875515905,2499867070,4374765852]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r138,lpf602f21f53r218,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r178,lpf602f21f53r187,lpf602f21f53r225],[7,4361930440,32661507952,10905555871,4366222294,11260309819,11260309819,1246887962,37424719458,27508129486,42000,17499069490,19401369306,11260309819]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r138,lpf602f21f53r222,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r179,lpf602f21f53r226,lpf602f21f53r227,lpf602f21f53r188],[20,12462658400,5641553648,12474920840,7991660618,-7991660618,28458002076,106927769880,42156675411,97848567068,120000,7991660618,34316009422,31158731060]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r218,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r209,lpf602f21f53r187,lpf602f21f53r225],[3,1869398760,29162936102,4673809659,18000,1871202126,14997351051,14997351051,22285787584,3749800605,29994684102,6246622102,28123499976,14997351051]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r222,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r187,lpf602f21f53r226,lpf602f21f53r227,lpf602f21f53r188],[20,12462658400,120000,12474680840,5170883794,-5170883794,28458002076,106927769880,43567063823,103490120716,5641553648,5170883794,37136786246,31158731060]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r218,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r209,lpf602f21f53r176,lpf602f21f53r219],[3,1869398760,29162936102,4673809659,18000,1871202126,14997351051,14997351051,22285787584,3749800605,29994684102,6246622102,28123499976,14997351051]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r222,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r226,lpf602f21f53r227,lpf602f21f53r188],[20,12462658400,5641553648,120000,12474680840,7991660618,-7991660618,28458002076,106927769880,42156675411,97848567068,7991660618,34316009422,31158731060]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r9,lpf602f21f53r136,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r218,lpf602f21f53r205,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r219,lpf602f21f53r176],[5,3115664600,9042953524,7789682765,30000,3118670210,6255718779,6246622102,24995585085,26731942470,6249667675,25004651762,6255718779,9392767348]⟩,⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r158,lpf602f21f53r138,lpf602f21f53r228,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r229,lpf602f21f53r186,lpf602f21f53r230,lpf602f21f53r188],[35,21809652200,210000,21830691470,113520537002,12339405235,62140510636,73603060288,93105294665,273240643014,2467881047,15631008696,2467881047,54527779355]⟩,⟨[lpf602f21f53r132,lpf602f21f53r134,lpf602f21f53r136,lpf602f21f53r137,lpf602f21f53r138,lpf602f21f53r139,lpf602f21f53r222,lpf602f21f53r203,lpf602f21f53r23,lpf602f21f53r189,lpf602f21f53r190,lpf602f21f53r231,lpf602f21f53r145,lpf602f21f53r232],[3,9383633670,924009054,3749800605,1871238126,18000,5626547715,-5626547715,1039963062,-12499379270,623132920,5626547715,9170090688,9374496951]⟩]
private theorem lpf602f21f53k13:FQ.allOk 13 lpf602f21f53c13=true:=by decide +kernel
@[reducible] private noncomputable def lpf602f21f53c14:List FQ.C:=[⟨[lpf602f21f53r132,lpf602f21f53r133,lpf602f21f53r134,lpf602f21f53r138,lpf602f21f53r222,lpf602f21f53r203,lpf602f21f53r171,lpf602f21f53r23,lpf602f21f53r172,lpf602f21f53r173,lpf602f21f53r233,lpf602f21f53r226,lpf602f21f53r227,lpf602f21f53r234,lpf602f21f53r188],[20,12462658400,5640827648,12474980840,7991654618,-7991504618,28458290076,106927769880,42157173411,97850031068,30000,7991654618,34315805422,30000,31158731060]⟩]
private theorem lpf602f21f53k14:FQ.allOk 14 lpf602f21f53c14=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x98:EvenRules53 1024 ⟨7114500519,5556563966,-5346388494,2499867070,1875515905,-3127882890,-2499249947,0,623132920,5000,0,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,ezr,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.so,un,ut,erz,d0x0]
  ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,un,ut,kwz,d0x0]
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 1 ζ h.q.hc h.q.hv.1 h.b0 h.so un ut ue hg d2x0 d3x0 d4x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so re un ut hg d3x0 d4x0
      ·exact False.elim (FQ.f5 lpf602f21f53k3 0 h.q.hv.1 h.q.hv.2 hw d2x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut hg d1x0 d2x0 d3x0 d4x0
      ·exact False.elim (FQ.f5 lpf602f21f53k3 1 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0)
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 5 ζ h.q.hc h.q.he.2 h.bi un ut hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut hg hw d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut hg hw d0x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d1x0 d1x2 d1x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d1x0 d1x2 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un hg d1x0 d2x0 d3x0
    ·exact False.elim (FQ.f5 lpf602f21f53k3 2 h.q.hv.2 hw d0x0 d1x0 d2x0)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k9 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d3x0 d3x3 d4x0
      ·exact False.elim (FQ.f5 lpf602f21f53k3 3 h.q.hv.2 hw d2x0 d3x0 d4x0)
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d3x0 d4x0 d5x0 d5x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv hg hw d4x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (409) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact False.elim (FQ.f9 lpf602f21f53k7 0 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d1x0 d2x0 d3x0)
     ·rcases step53 w (1229) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 0 ζ h.q.he.2 h.q.ha h.b0 un ut cm hg la high.eq d0x0 d3x0 d4x0
      ·exact False.elim (FQ.f7 lpf602f21f53k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d1x0 d2x0 d4x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut cm hg d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact False.elim (FQ.f8 lpf602f21f53k6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 av hg lm d3x0 d4x0 d5x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 0 ζ h.q.hc h.q.hi h.bi ay lm high.eq d0x0 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 k (853) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 6 ζ h.q.hc h.q.he.2 h.bi high.w5 d0x0 d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi high.w5 d0x0 d1x0 d2x0 d3x0 d4x0 d7x0
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lpf602f21f53k0 0 d3x0 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (341) with d6x0|d6x0
        ·rcases step53 p (6802) with d7x0|d7x0
         ·rcases step53 k (853) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 1 ζ h.q.hc h.q.he.2 un lm high.eq d0x0 d1x0 d2x0 d4x0 d6x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 2 ζ h.q.hc h.q.he.2 h.bi un lm high.eq d0x0 d1x0 d2x0 d4x0 d6x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi un lm high.eq d0x0 d2x0 d5x1 d6x0 d7x0 d8x0
         ·rcases step53 k (853) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 1 ζ h.q.hc h.q.he.2 un lm high.eq d0x0 d1x0 d2x0 d4x0 d6x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 2 ζ h.q.hc h.q.he.2 h.bi un lm high.eq d0x0 d1x0 d2x0 d4x0 d6x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi un lm high.eq d0x0 d2x0 d4x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 2 ζ h.q.hc h.q.hi h.bi un ay lm high.eq d0x0 d1x0 d2x0 d4x0 d6x0 d7x0
         ·rcases step53 k (853) with d8x0|d8x0
          ·rcases step53 p (6784) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 3 ζ h.q.hc un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 k (852) with d11x0|d11x0
             ·exact False.elim (FQ.f7 lpf602f21f53k5 1 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 4 ζ h.q.hc h.q.he.2 h.bi un high.eq high.w5 d0x0 d2x0 d5x1 d9x0 d10x0 d11x0 d12x0
              ·exact False.elim (FQ.f7 lpf602f21f53k5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d8x0 d12x0)
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 3 ζ h.q.hc un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 k (852) with d11x0|d11x0
             ·exact False.elim (FQ.f7 lpf602f21f53k5 1 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d6x0 d11x0)
             ·rcases splitGap53 h.q.hp (by decide) (342) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 8 ζ h.q.hc h.q.he.2 h.bi un high.w5 d0x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact False.elim (FQ.f7 lpf602f21f53k5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d8x0 d12x0)
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·rcases step53 w (1367) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ya hg high.eq d0x0 d4x0 d7x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 9 ζ h.q.hc h.q.he.2 h.bi un high.w5 d0x0 d2x0 d4x0 d8x0 d9x0 d10x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 6 ζ h.q.hc h.q.hi h.bi un ay high.eq high.w5 d0x0 d2x0 d4x0 d8x0 d9x0 d10x0
            ·rcases step53 k (854) with d11x0|d11x0
             ·rcases step53 p (6790) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpf602f21f53k14 0 ζ h.q.hc h.q.he.2 un ya high.eq high.w5 d0x0 d1x0 d2x0 d5x1 d10x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 10 ζ h.q.hc h.q.he.2 h.bi un high.w5 d0x0 d1x0 d2x0 d4x0 d8x0 d13x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 7 ζ h.q.hc h.q.he.2 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 10 ζ h.q.hc h.q.he.2 h.bi un high.w5 d0x0 d1x0 d2x0 d4x0 d8x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un high.w5 d0x0 d1x0 d2x0 d4x0 d11x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 4 ζ h.q.hc h.q.hi h.q.ha h.bi h.pay.pole.1 un lm high.eq d0x0 d1x0 d2x0 d3x2
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lpf602f21f53k0 1 d3x0 d4x0)
      ·rcases step53 k (853) with d5x0|d5x0
       ·exact False.elim (FQ.f8 lpf602f21f53k6 1 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un lm high.eq d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact False.elim (FQ.f6 lpf602f21f53k4 0 h.q.he.2 hg lm d0x0 d3x1 d4x1 d5x0)
       ·rcases step53 p (3352) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact False.elim (FQ.f10 lpf602f21f53k8 0 ay high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x3 d5x0 d6x0 d7x0)
         ·rcases step53 a (4) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lpf602f21f53k7 1 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x3 d5x0 d6x0 d8x0)
          ·rcases step53 r (685) with d9x0|d9x0
           ·exact False.elim (FQ.f7 lpf602f21f53k5 3 h.q.he.2 hg high.eq high.w5 d0x0 d3x1 d8x0 d9x0)
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·exact False.elim (FQ.f2 lpf602f21f53k1 0 h.q.he.2 d9x0 d10x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d10x0 d11x0
             ·rcases step53 k (854) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 9 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0 d13x0
               ·exact False.elim (FQ.f4 lpf602f21f53k2 0 h.q.he.2 h.bi d0x0 d3x1 d13x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d5x0 d7x0
         ·rcases step53 k (853) with d8x0|d8x0
          ·exact False.elim (FQ.f7 lpf602f21f53k5 4 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d5x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·rcases step53 p (3356) with d10x0|d10x0
            ·rcases step53 a (4) with d11x0|d11x0
             ·exact False.elim (FQ.f9 lpf602f21f53k7 2 h.q.he.2 high.eq d0x0 d2x0 d3x1 d4x3 d5x0 d8x0 d10x0 d11x0)
             ·exact False.elim (FQ.f7 lpf602f21f53k5 5 h.q.he.2 hg high.eq high.w5 d0x0 d3x1 d9x0 d11x0)
            ·rcases step53 w (1367) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d5x0 d8x0 d11x0
             ·exact False.elim (FQ.f6 lpf602f21f53k4 1 h.q.he.2 high.w5 d0x0 d2x0 d3x1 d9x0 d11x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 k (854) with d11x0|d11x0
             ·rcases step53 b (0) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 11 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·exact False.elim (FQ.f4 lpf602f21f53k2 0 h.q.he.2 h.bi d0x0 d3x1 d12x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d11x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lpf602f21f53k5 6 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 12 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lpf602f21f53k5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d4x0 d5x0)
       ·rcases step53 r (684) with d6x0|d6x0
        ·exact False.elim (FQ.f7 lpf602f21f53k5 8 h.q.hv.1 ya hg ie lm d4x0 d5x0 d6x0)
        ·rcases step53 k (852) with d7x0|d7x0
         ·exact False.elim (FQ.f7 lpf602f21f53k5 1 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d7x0)
         ·rcases step53 p (6777) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 13 ζ h.q.hc h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d6x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 14 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d0x0 d2x0 d3x2 d6x0 d7x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 k (853) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 0 ζ h.q.hc h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d3x2 d6x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 1 ζ h.q.hc h.q.hi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 14 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d0x0 d2x0 d3x2 d6x0 d7x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lpf602f21f53k5 6 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 12 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (341) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lpf602f21f53k5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d4x0 d5x0)
       ·rcases step53 r (684) with d6x0|d6x0
        ·exact False.elim (FQ.f7 lpf602f21f53k5 8 h.q.hv.1 ya hg ie lm d4x0 d5x0 d6x0)
        ·rcases step53 k (852) with d7x0|d7x0
         ·exact False.elim (FQ.f7 lpf602f21f53k5 1 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d7x0)
         ·rcases step53 p (6777) with d8x0|d8x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 13 ζ h.q.hc h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d6x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 14 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d0x0 d2x0 d3x2 d6x0 d7x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
          ·rcases step53 b (0) with d9x0|d9x0
           ·rcases step53 k (853) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 0 ζ h.q.hc h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d3x2 d6x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 1 ζ h.q.hc h.q.hi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (342) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 14 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d0x0 d2x0 d3x2 d6x0 d7x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k10 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 7 ζ h.q.he.2 h.q.hi h.b0 h.so un ut lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 w (4096) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (1023) with d4x0|d4x0
      ·exact False.elim (FQ.f6 lpf602f21f53k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 8 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 2 ζ h.q.hi h.bi h.so un ut d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
     ·rcases step53 k (2048) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f8 lpf602f21f53k6 2 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d2x0 d3x0 d5x0)
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact False.elim (FQ.f5 lpf602f21f53k3 4 h.q.hv.1 h.b0 h.so d3x0 d4x0 d6x0)
        ·rcases step53 w (4097) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpf602f21f53k13 14 ζ h.q.he.2 h.bi h.so un ut ya high.eq d0x0 d2x0 d2x1 d5x0 d6x0 d7x0
         ·rcases step53 r (2049) with d8x0|d8x0
          ·exact False.elim (FQ.f7 lpf602f21f53k5 9 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 3 ζ h.q.he.2 h.q.hv.1 h.so un ut high.w5 d2x0 d2x1 d4x0 d6x0 d8x0
      ·rcases step53 r (2050) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (1024) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 9 ζ h.q.he.2 h.bi un ut lm high.eq d0x0 d2x0 d2x1 d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 4 ζ h.q.hi h.bi un ut high.w5 d0x0 d2x0 d2x1 d4x0 d5x0 d6x0
       ·rcases step53 w (4098) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 5 ζ h.q.he.2 h.q.hi h.bi un ut d0x0 d2x0 d2x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f11 lpf602f21f53k11 6 ζ h.q.he.2 h.q.hi h.bi h.so un ut high.w5 d0x0 d2x0 d2x1 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 10 ζ h.q.he.2 h.q.hi h.b0 h.so un ut cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un cm hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 13 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 14 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 lpf602f21f53k12 15 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un cm high.eq high.w2 d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x98

section ProofsLocalPay72PriceProofE6463x494tr1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp48f297f4c5r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp48f297f4c5r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp48f297f4c5r2:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp48f297f4c5r3:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp48f297f4c5r4:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp48f297f4c5r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp48f297f4c5r6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp48f297f4c5r7:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp48f297f4c5r8:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp48f297f4c5r9:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp48f297f4c5r10:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp48f297f4c5r11:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp48f297f4c5r12:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp48f297f4c5r13:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp48f297f4c5r14:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp48f297f4c5r15:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp48f297f4c5r16:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp48f297f4c5r17:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.v 4)) (.v 0))
private noncomputable def lp48f297f4c5r18:FQ.R:=.le (.mul (2) (.add (.k 84) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp48f297f4c5r19:FQ.R:=.le (.v 3) (.k 170)
private noncomputable def lp48f297f4c5r20:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp48f297f4c5r21:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lp48f297f4c5r22:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp48f297f4c5r23:FQ.R:=.le (.v 4) (.k 220)
private noncomputable def lp48f297f4c5r24:FQ.R:=.le (.v 2) (.k 61)
private noncomputable def lp48f297f4c5r25:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 3)
private noncomputable def lp48f297f4c5r26:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp48f297f4c5r27:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp48f297f4c5r28:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp48f297f4c5r29:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp48f297f4c5r30:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp48f297f4c5r31:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp48f297f4c5r32:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp48f297f4c5r33:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lp48f297f4c5r34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp48f297f4c5r35:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 84))
private noncomputable def lp48f297f4c5r36:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 0)) (.v 4)) (.v 2))
private noncomputable def lp48f297f4c5r37:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lp48f297f4c5r38:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 3)) (.v 0)))
private noncomputable def lp48f297f4c5r39:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def lp48f297f4c5r40:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 4))
private noncomputable def lp48f297f4c5r41:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 5)
private noncomputable def lp48f297f4c5r42:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 3))) (.mul (256) (.k 2))
private noncomputable def lp48f297f4c5r43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp48f297f4c5r44:FQ.R:=.eq (.v 5) (.mul (3) (.k 256))
private noncomputable def lp48f297f4c5r45:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 255))
private noncomputable def lp48f297f4c5r46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp48f297f4c5r47:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp48f297f4c5r48:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp48f297f4c5r49:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lp48f297f4c5r50:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp48f297f4c5r51:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp48f297f4c5r52:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lp48f297f4c5r53:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 104))
private noncomputable def lp48f297f4c5r54:FQ.R:=.le (.add (.k 372) (.k 1)) (.v 1)
private noncomputable def lp48f297f4c5r55:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp48f297f4c5r56:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp48f297f4c5r57:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp48f297f4c5r58:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp48f297f4c5r59:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp48f297f4c5r60:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp48f297f4c5r61:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp48f297f4c5r62:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp48f297f4c5r63:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 5)
private noncomputable def lp48f297f4c5r64:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp48f297f4c5r65:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp48f297f4c5r66:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lp48f297f4c5r67:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 0)) (.mul (2) (.v 1)))
private noncomputable def lp48f297f4c5r68:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def lp48f297f4c5r69:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lp48f297f4c5r70:FQ.R:=.le (.v 6) (.k 171)
private noncomputable def lp48f297f4c5r71:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 2)))
private noncomputable def lp48f297f4c5r72:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp48f297f4c5r73:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp48f297f4c5r74:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 3)) (.v 0)))
private noncomputable def lp48f297f4c5r75:FQ.R:=.le (.v 7) (.k 220)
private noncomputable def lp48f297f4c5r76:FQ.R:=.le (.add (.k 61) (.k 1)) (.v 2)
private noncomputable def lp48f297f4c5r77:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp48f297f4c5r78:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp48f297f4c5r79:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp48f297f4c5r80:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp48f297f4c5r81:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def lp48f297f4c5r82:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def lp48f297f4c5r83:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp48f297f4c5r84:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp48f297f4c5r85:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp48f297f4c5r86:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp48f297f4c5r87:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lp48f297f4c5r88:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 6)) (.v 3)))
private noncomputable def lp48f297f4c5r89:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lp48f297f4c5r90:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp48f297f4c5r91:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp48f297f4c5r92:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp48f297f4c5r93:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp48f297f4c5r94:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 2)) (.mul (2) (.v 1)))
private noncomputable def lp48f297f4c5r95:FQ.R:=.le (.v 5) (.k 341)
private noncomputable def lp48f297f4c5r96:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (256) (.k 2))
private noncomputable def lp48f297f4c5r97:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp48f297f4c5r98:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 7)) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp48f297f4c5r99:FQ.R:=.le (.v 4) (.k 171)
private noncomputable def lp48f297f4c5r100:FQ.R:=.le (.add (.sub (.mul (4) (.v 3)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp48f297f4c5r101:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def lp48f297f4c5r102:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 5)) (.k 1)) (.v 0)) (.v 6)) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 1)))
private noncomputable def lp48f297f4c5r103:FQ.R:=.le (.add (.k 171) (.k 1)) (.v 4)
private noncomputable def lp48f297f4c5r104:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul (2) (.k 1))
private noncomputable def lp48f297f4c5r105:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp48f297f4c5r106:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp48f297f4c5r107:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp48f297f4c5r108:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 5)) (.v 3)))
private noncomputable def lp48f297f4c5r109:FQ.R:=.le (.v 8) (.k 220)
private noncomputable def lp48f297f4c5r110:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 29))
private noncomputable def lp48f297f4c5r111:FQ.R:=.le (.mul (2) (.add (.k 101) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lp48f297f4c5r112:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27572021367) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (9020773236) (.v 3))) (.mul (21091304418) (.sub (.v 4) (.v 5)))) (.mul (-30112077254) (.v 6))) (.mul (-18551245331) (.sub (.v 7) (.v 5)))) (.mul (2373682803) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (6990413408) (.v 11))) (.mul (1009512274) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp48f297f4c5r113:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp48f297f4c5r114:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp48f297f4c5r115:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp48f297f4c5r116:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp48f297f4c5r117:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp48f297f4c5r118:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp48f297f4c5r119:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp48f297f4c5r120:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp48f297f4c5r121:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp48f297f4c5r122:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp48f297f4c5r123:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp48f297f4c5r124:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp48f297f4c5r125:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp48f297f4c5r126:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp48f297f4c5r127:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp48f297f4c5r128:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp48f297f4c5r129:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp48f297f4c5r130:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp48f297f4c5r131:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp48f297f4c5r132:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp48f297f4c5r133:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp48f297f4c5r134:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp48f297f4c5r135:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp48f297f4c5r136:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp48f297f4c5r137:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp48f297f4c5r138:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp48f297f4c5r139:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def lp48f297f4c5r140:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp48f297f4c5r141:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp48f297f4c5r142:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp48f297f4c5r143:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp48f297f4c5r144:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp48f297f4c5r145:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lp48f297f4c5r146:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp48f297f4c5r147:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp48f297f4c5r148:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp48f297f4c5r149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp48f297f4c5r150:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp48f297f4c5r151:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp48f297f4c5r152:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp48f297f4c5r153:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp48f297f4c5r154:FQ.R:=.le (.k 256) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp48f297f4c5r155:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp48f297f4c5r156:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp48f297f4c5r157:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27572021367) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (9020773236) (.v 3))) (.mul (21091304418) (.sub (.v 4) (.v 5)))) (.mul (-30112077254) (.v 6))) (.mul (-18551245331) (.sub (.v 7) (.v 5)))) (.mul (2373682803) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (6990413408) (.v 11))) (.mul (40000000120) (.v 6))) (.mul (1009512274) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp48f297f4c5r158:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp48f297f4c5r159:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def lp48f297f4c5r160:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp48f297f4c5r161:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 0))
private noncomputable def lp48f297f4c5r162:FQ.R:=.le (.mul (256) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp48f297f4c5r163:FQ.R:=.le (.sub (.v 13) (.k 256)) (.v 11)
private noncomputable def lp48f297f4c5r164:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp48f297f4c5r165:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp48f297f4c5r166:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 2))
private noncomputable def lp48f297f4c5r167:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp48f297f4c5r168:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp48f297f4c5r169:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp48f297f4c5r170:FQ.R:=.eq (.v 13) (.k 256)
private noncomputable def lp48f297f4c5r171:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp48f297f4c5r172:FQ.R:=.eq (.v 13) (.mul (2) (.k 256))
private noncomputable def lp48f297f4c5r173:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp48f297f4c5r174:FQ.R:=.eq (.v 13) (.mul (3) (.k 256))
private noncomputable def lp48f297f4c5r175:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp48f297f4c5r176:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lp48f297f4c5r177:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp48f297f4c5r178:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp48f297f4c5r179:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp48f297f4c5r180:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp48f297f4c5r181:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp48f297f4c5r182:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp48f297f4c5r183:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lp48f297f4c5r184:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 12)
private noncomputable def lp48f297f4c5r185:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp48f297f4c5r186:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 3)
private noncomputable def lp48f297f4c5r187:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp48f297f4c5r188:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp48f297f4c5r189:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp48f297f4c5r190:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp48f297f4c5r191:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lp48f297f4c5r192:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp48f297f4c5r193:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp48f297f4c5r194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp48f297f4c5r195:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def lp48f297f4c5r196:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp48f297f4c5r197:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp48f297f4c5r198:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp48f297f4c5r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp48f297f4c5r200:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp48f297f4c5r201:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp48f297f4c5r202:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 28))
private noncomputable def lp48f297f4c5r203:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 101))
private noncomputable def lp48f297f4c5r204:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp48f297f4c5r205:FQ.R:=.le (.v 4) (.k 204)
private noncomputable def lp48f297f4c5r206:FQ.R:=.le (.mul (2) (.add (.k 29) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp48f297f4c5r207:FQ.R:=.le (.add (.k 220) (.k 1)) (.v 3)
private noncomputable def lp48f297f4c5r208:FQ.R:=.le (.v 7) (.k 372)
private noncomputable def lp48f297f4c5r209:FQ.R:=.le (.v 12) (.k 324)
private noncomputable def lp48f297f4c5r210:FQ.R:=.le (.v 8) (.k 68)
private noncomputable def lp48f297f4c5r211:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 104))
private noncomputable def lp48f297f4c5r212:FQ.R:=.le (.add (.k 324) (.k 1)) (.v 12)
private noncomputable def lp48f297f4c5r213:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 8)
private noncomputable def lp48f297f4c5r214:FQ.R:=.le (.mul (2) (.add (.k 104) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp48f297f4c5r215:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def lp48f297f4c5r216:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
@[reducible] private noncomputable def lp48f297f4c5c0:List FQ.C:=[⟨[lp48f297f4c5r0,lp48f297f4c5r1],[1,1]⟩,⟨[lp48f297f4c5r1,lp48f297f4c5r0],[1,1]⟩]
private theorem lp48f297f4c5k0:FQ.allOk 1 lp48f297f4c5c0=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c1:List FQ.C:=[⟨[lp48f297f4c5r2,lp48f297f4c5r3,lp48f297f4c5r4],[1,1,1]⟩,⟨[lp48f297f4c5r0,lp48f297f4c5r3,lp48f297f4c5r5],[1,2,1]⟩,⟨[lp48f297f4c5r6,lp48f297f4c5r0,lp48f297f4c5r4],[1,1,1]⟩]
private theorem lp48f297f4c5k1:FQ.allOk 2 lp48f297f4c5c1=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c2:List FQ.C:=[⟨[lp48f297f4c5r7,lp48f297f4c5r8,lp48f297f4c5r3,lp48f297f4c5r9],[3,1,1,2]⟩]
private theorem lp48f297f4c5k2:FQ.allOk 3 lp48f297f4c5c2=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c3:List FQ.C:=[⟨[lp48f297f4c5r7,lp48f297f4c5r10,lp48f297f4c5r11,lp48f297f4c5r12,lp48f297f4c5r13],[3,2,1,1,2]⟩]
private theorem lp48f297f4c5k3:FQ.allOk 4 lp48f297f4c5c3=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c4:List FQ.C:=[⟨[lp48f297f4c5r14,lp48f297f4c5r15,lp48f297f4c5r16,lp48f297f4c5r17,lp48f297f4c5r18,lp48f297f4c5r19],[2,2,-1,1,1,4]⟩,⟨[lp48f297f4c5r20,lp48f297f4c5r21,lp48f297f4c5r22,lp48f297f4c5r23,lp48f297f4c5r24,lp48f297f4c5r25],[2,4,1,2,2,4]⟩]
private theorem lp48f297f4c5k4:FQ.allOk 5 lp48f297f4c5c4=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c5:List FQ.C:=[⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r27,lp48f297f4c5r28,lp48f297f4c5r29,lp48f297f4c5r30,lp48f297f4c5r31],[5,3,3,4,1,3,6]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r27,lp48f297f4c5r32,lp48f297f4c5r33,lp48f297f4c5r34,lp48f297f4c5r35],[5,3,3,3,4,1,6]⟩,⟨[lp48f297f4c5r20,lp48f297f4c5r36,lp48f297f4c5r18,lp48f297f4c5r21,lp48f297f4c5r37,lp48f297f4c5r38],[1,1,1,2,2,1]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r39,lp48f297f4c5r40,lp48f297f4c5r41,lp48f297f4c5r31,lp48f297f4c5r42],[4,2,4,-2,2,4,1]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r27,lp48f297f4c5r32,lp48f297f4c5r43,lp48f297f4c5r44,lp48f297f4c5r45],[5,3,3,3,1,-4,6]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r15,lp48f297f4c5r46,lp48f297f4c5r47,lp48f297f4c5r48,lp48f297f4c5r49,lp48f297f4c5r50],[19,8,2,3,3,6,12]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r51,lp48f297f4c5r47,lp48f297f4c5r48,lp48f297f4c5r52,lp48f297f4c5r53,lp48f297f4c5r54],[19,2,5,5,8,8,10]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r55,lp48f297f4c5r56,lp48f297f4c5r57,lp48f297f4c5r58],[2,1,1,1,-3,1]⟩]
private theorem lp48f297f4c5k5:FQ.allOk 6 lp48f297f4c5c5=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c6:List FQ.C:=[⟨[lp48f297f4c5r7,lp48f297f4c5r59,lp48f297f4c5r60,lp48f297f4c5r61,lp48f297f4c5r62,lp48f297f4c5r63,lp48f297f4c5r52,lp48f297f4c5r64],[7,2,12,3,3,12,16,6]⟩,⟨[lp48f297f4c5r14,lp48f297f4c5r65,lp48f297f4c5r66,lp48f297f4c5r67,lp48f297f4c5r68,lp48f297f4c5r69,lp48f297f4c5r70,lp48f297f4c5r71],[4,6,2,2,8,2,10,5]⟩]
private theorem lp48f297f4c5k6:FQ.allOk 7 lp48f297f4c5c6=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c7:List FQ.C:=[⟨[lp48f297f4c5r20,lp48f297f4c5r72,lp48f297f4c5r73,lp48f297f4c5r62,lp48f297f4c5r21,lp48f297f4c5r74,lp48f297f4c5r75,lp48f297f4c5r48,lp48f297f4c5r76],[-6,12,8,8,36,27,54,44,6]⟩,⟨[lp48f297f4c5r14,lp48f297f4c5r77,lp48f297f4c5r78,lp48f297f4c5r79,lp48f297f4c5r80,lp48f297f4c5r81,lp48f297f4c5r82],[3,1,3,1,2,2,1]⟩]
private theorem lp48f297f4c5k7:FQ.allOk 8 lp48f297f4c5c7=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c8:List FQ.C:=[⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r27,lp48f297f4c5r83,lp48f297f4c5r84,lp48f297f4c5r85,lp48f297f4c5r86,lp48f297f4c5r87,lp48f297f4c5r88,lp48f297f4c5r89],[20,42,42,25,15,1,50,5,20,2]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r90,lp48f297f4c5r32,lp48f297f4c5r91,lp48f297f4c5r92,lp48f297f4c5r93,lp48f297f4c5r94,lp48f297f4c5r95,lp48f297f4c5r96],[4,1,2,1,1,4,-2,2,1,1]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r27,lp48f297f4c5r32,lp48f297f4c5r97,lp48f297f4c5r92,lp48f297f4c5r93,lp48f297f4c5r98,lp48f297f4c5r99,lp48f297f4c5r96],[4,8,2,2,2,4,-2,2,2,1]⟩,⟨[lp48f297f4c5r7,lp48f297f4c5r26,lp48f297f4c5r90,lp48f297f4c5r100,lp48f297f4c5r101,lp48f297f4c5r102,lp48f297f4c5r63,lp48f297f4c5r103,lp48f297f4c5r104,lp48f297f4c5r96],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[lp48f297f4c5r14,lp48f297f4c5r77,lp48f297f4c5r105,lp48f297f4c5r106,lp48f297f4c5r107,lp48f297f4c5r86,lp48f297f4c5r108,lp48f297f4c5r109,lp48f297f4c5r110,lp48f297f4c5r111],[8,6,6,4,4,12,3,6,6,12]⟩]
private theorem lp48f297f4c5k8:FQ.allOk 9 lp48f297f4c5c8=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c9:List FQ.C:=[⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r117,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r120,lp48f297f4c5r121,lp48f297f4c5r122,lp48f297f4c5r123,lp48f297f4c5r124],[1,6990413408,40979183389,18381346378,9190671989,1009512274,2373681503,2373682803,18381343578,11730733676,1300,9360570742,16394909390,11647543584]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r125,lp48f297f4c5r126,lp48f297f4c5r119,lp48f297f4c5r120,lp48f297f4c5r127,lp48f297f4c5r122,lp48f297f4c5r128],[1,6990413408,38605501886,18381346378,9190671989,1009512274,25668769071,2373682803,18381343578,11730731076,2600,9360570742,4747365806]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r129,lp48f297f4c5r90,lp48f297f4c5r130,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r122,lp48f297f4c5r133,lp48f297f4c5r134],[2,13980826816,50063912960,250864220404,69718886120,55144036734,2019024548,2207306919,7287424693,4747365606,110288067468,-27536277284,4747365606,115035438674]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r14,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r135,lp48f297f4c5r125,lp48f297f4c5r126,lp48f297f4c5r120,lp48f297f4c5r122,lp48f297f4c5r136,lp48f297f4c5r137],[1,6990413408,3000,27572018367,1009512274,4747365806,10112078754,32712572307,2373682803,19999998500,18551245331,27572018167,27572018567]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r127,lp48f297f4c5r122,lp48f297f4c5r133,lp48f297f4c5r138,lp48f297f4c5r139],[2,13980826816,10336240762,55144036734,2019024548,2207306919,7287424693,25031956880,30112074254,30112080254,-43073503352,25031956880,55144031934,20284591274]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r122,lp48f297f4c5r133,lp48f297f4c5r62,lp48f297f4c5r141],[6,41942480448,62380029168,100793325056,115035438674,50396671528,6057073644,6621920757,21862274079,14242096818,32426606822,14242096818,86551243838,94121219686]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r119,lp48f297f4c5r127,lp48f297f4c5r122,lp48f297f4c5r138,lp48f297f4c5r142,lp48f297f4c5r143],[2,13980826816,85432111402,55144036734,2019024548,2207306919,7287424693,55144031134,55144037134,-18041546472,5080118174,4747365606,50063913760]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r122,lp48f297f4c5r144,lp48f297f4c5r145,lp48f297f4c5r12],[2,13980826816,100672481524,25031956480,30112080254,2019024548,2207306919,7287424693,4747365606,60224154508,86869538476,84626493674,44686929640,39939569234]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r127,lp48f297f4c5r122,lp48f297f4c5r144,lp48f297f4c5r145,lp48f297f4c5r147],[6,41942480448,20672481524,165432110202,6057073644,6621920757,21862274079,14242096818,79999982000,80000000000,90272374666,73206999498,43724548158,71190014584]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r127,lp48f297f4c5r122,lp48f297f4c5r144,lp48f297f4c5r145,lp48f297f4c5r147],[2,13980826816,10336240762,55144036734,2019024548,2207306919,7287424693,4747365606,30112074254,30112080254,26645377968,24402333166,14574849386,20284591274]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r127,lp48f297f4c5r122,lp48f297f4c5r144,lp48f297f4c5r145,lp48f297f4c5r148,lp48f297f4c5r147],[6,41942480448,146997251155,18434859047,6621920757,21862274079,14242096818,164799013016,730766398,248547203755,231218190472,1588670765,3028536822,155725407485]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r119,lp48f297f4c5r122,lp48f297f4c5r144,lp48f297f4c5r145,lp48f297f4c5r149],[402,2810146190016,12327134077992,6908583006478,4175368377056,246065657212,443668690719,1464772363293,954220486806,11705659363768,17181200249038,15651979874518,5507330334282,79879138468]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r150,lp48f297f4c5r151,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r152,lp48f297f4c5r119,lp48f297f4c5r121,lp48f297f4c5r153,lp48f297f4c5r154],[54,377482324032,2126058915316,2698715043961,1488888991818,38708462361,196909435074,129916150044,128178871362,5268400145,1587343709355,166887333723,1935719892204,503762729716]⟩,⟨[lp48f297f4c5r112,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r119,lp48f297f4c5r155,lp48f297f4c5r156],[6,41942480448,15600,161248614460,110288073068,55144037134,6057073644,6621920757,21862274079,14242096818,180672447924,70384391656,63273913254]⟩]
private theorem lp48f297f4c5k9:FQ.allOk 13 lp48f297f4c5c9=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c10:List FQ.C:=[⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r135,lp48f297f4c5r132,lp48f297f4c5r158,lp48f297f4c5r126,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r161],[2,13980826816,20576137976,40000003120,15144033614,2019024548,7063275065,20224151788,2431456547,9711936292,4747365606,400,39999997520,10979228524]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r150,lp48f297f4c5r132,lp48f297f4c5r117,lp48f297f4c5r126,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r153,lp48f297f4c5r162],[8,55923307264,124101348192,354837704916,220576146936,2995980018,16449404937,5080118174,21529521511,5080118174,18989462424,1600,84183501102,281537566624,56403565640]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r125,lp48f297f4c5r126,lp48f297f4c5r163,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r128,lp48f297f4c5r166],[5,146104577326,30736367284,44983799786,22491900393,5047561370,11036534595,11868414015,34952067040,105336459696,84631810158,35192195828,-35192195828,23736829030,35132163131]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r129,lp48f297f4c5r14,lp48f297f4c5r114,lp48f297f4c5r125,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r128,lp48f297f4c5r169,lp48f297f4c5r170,lp48f297f4c5r171],[1,6990413408,2778556863,7735078318,27572018367,4226331467,2373682803,39999997000,22227673533,74104264772,2807698047,709316710,24700632098,70528627400,1009512274]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r125,lp48f297f4c5r126,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r128,lp48f297f4c5r172,lp48f297f4c5r173],[6,27770407641,37999090774,111307470786,6057073644,13243841514,8331114225,5910982593,121522020035,35132163131,27062319708,84245152278,28484194836,-13980829616,-41942480448]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r125,lp48f297f4c5r126,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r128,lp48f297f4c5r174,lp48f297f4c5r175],[6,27770407641,37999090774,111307470786,6057073644,13243841514,8331114225,5910982593,121522020035,35132163131,27062319708,84245152278,28484194836,-2800,13980826816]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r125,lp48f297f4c5r126,lp48f297f4c5r163,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r128,lp48f297f4c5r176],[6,27770407641,43910073367,117218453379,5910982593,6057073644,13243841514,14242096818,27961650832,115611037442,35132163131,21151337115,84245152278,28484194836,13980829616]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r118,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r123,lp48f297f4c5r177,lp48f297f4c5r178,lp48f297f4c5r171,lp48f297f4c5r166],[50,349520670400,4347381615364,138141659629,1378600918350,10387615893,118684140150,703843926560,694836132335,-351921958280,77016299072,36508743420,671046087465,40087997807,351321631310]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r129,lp48f297f4c5r114,lp48f297f4c5r179,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r123,lp48f297f4c5r177,lp48f297f4c5r171,lp48f297f4c5r170,lp48f297f4c5r169],[1,6990413408,10513635181,27572018367,7735078318,2373682803,32264918682,22227673533,74104264772,2807698047,709316710,10542776365,1009512274,70528627400,24700632098]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r123,lp48f297f4c5r177,lp48f297f4c5r178,lp48f297f4c5r171,lp48f297f4c5r172,lp48f297f4c5r173],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,65061410482,-181750785008,-545252245824]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r123,lp48f297f4c5r177,lp48f297f4c5r178,lp48f297f4c5r171,lp48f297f4c5r174,lp48f297f4c5r175],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,65061410482,-36400,181750748608]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r118,lp48f297f4c5r163,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r123,lp48f297f4c5r177,lp48f297f4c5r178,lp48f297f4c5r171,lp48f297f4c5r176],[78,5045436854037,497579066782,1653038365844,13680546890,185147258634,363501460816,1553283156661,456718120703,1095186979614,110048890940,82194978766,785421693539,65061410482,181750785008]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r166],[10,69904134080,292209154652,61472734568,89967599572,44983800786,10095122740,11036534595,36437123465,23736828030,140768785312,169263620316,70384391656,-70384391656,70264326262]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r165,lp48f297f4c5r180,lp48f297f4c5r181,lp48f297f4c5r170,lp48f297f4c5r182,lp48f297f4c5r183,lp48f297f4c5r169,lp48f297f4c5r184],[2,13980826816,7796163835,55144036734,2207306919,7287424693,4747365606,27572018567,27572015567,3000,55144036734,79999991000,32652136741,9020773236,2019024548]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r140,lp48f297f4c5r185,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r150,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r170,lp48f297f4c5r182,lp48f297f4c5r186,lp48f297f4c5r166],[4,27961653632,81589769416,1042069078,110288073468,4414613838,4038049096,14574849386,9494731212,43589740560,2995980018,5991959236,34820478024,155748683402,43680598845]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r14,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r187,lp48f297f4c5r170,lp48f297f4c5r188,lp48f297f4c5r139,lp48f297f4c5r169],[2,13980826816,133125019626,95524535134,55144036734,2207306919,7287424693,85429405354,175524529134,95524528094,1009512274,191049055788,155748683402,80682039748,29211018716]⟩]
private theorem lp48f297f4c5k10:FQ.allOk 14 lp48f297f4c5c10=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c11:List FQ.C:=[⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r150,lp48f297f4c5r132,lp48f297f4c5r189,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r170,lp48f297f4c5r182,lp48f297f4c5r186,lp48f297f4c5r142,lp48f297f4c5r166],[4,27961653632,81589769416,110288073468,4414613838,4038049096,14574849386,1042069078,43589740560,2995980018,5991959236,34820478024,155748683402,10536800290,43680598845]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r180,lp48f297f4c5r187,lp48f297f4c5r170,lp48f297f4c5r182,lp48f297f4c5r188,lp48f297f4c5r169],[2,13980826816,28239059870,55144036734,2207306919,7287424693,4747365606,14160449638,55183508220,40341019874,1009512274,110367016040,37600484492,34725623780,29211018716]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r126,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r190,lp48f297f4c5r191,lp48f297f4c5r48,lp48f297f4c5r166],[5,34952067040,65928563112,80175995614,57684096221,5047561370,23736829030,11868414015,70384392656,49439614330,-35192195828,-146104577326,-35192195828,36437123465,35132163131]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r126,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r192,lp48f297f4c5r187,lp48f297f4c5r170,lp48f297f4c5r190,lp48f297f4c5r191,lp48f297f4c5r48,lp48f297f4c5r169],[3,20971240224,111809837365,82716055101,14242097418,7121048409,29663768598,65412450440,77874341701,1514268411,130824900280,-332970981767,50269766330,21862274079,43816528074]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r140,lp48f297f4c5r185,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r160,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r192,lp48f297f4c5r180,lp48f297f4c5r172,lp48f297f4c5r173],[30,189995453870,68479820938,556537353930,30285368220,33109603785,109311370395,71210484090,158253734962,135311598540,69904130080,77626081752,273695549558,-69904148080,-209712402240]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r185,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r192,lp48f297f4c5r180,lp48f297f4c5r174,lp48f297f4c5r175,lp48f297f4c5r193],[60,82275786546,1383697904940,270623197080,60570736440,66219207570,218622740790,142420968180,696498377664,302461786365,155252163504,384737572911,325307024410,139808268160,487960578615]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r114,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r163,lp48f297f4c5r160,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r192,lp48f297f4c5r180,lp48f297f4c5r181,lp48f297f4c5r176],[6,182477093260,111307470786,6057073644,6621920757,21862274079,14242096818,27961650832,159343983502,27062319708,13980826016,29221180538,3044054950,37999090774,13980829616]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r146,lp48f297f4c5r14,lp48f297f4c5r185,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r163,lp48f297f4c5r159,lp48f297f4c5r165,lp48f297f4c5r194,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r195,lp48f297f4c5r169],[2,20604645228,53125018186,90509523528,2207306919,7287424693,4747365606,13980826816,215190119752,-100604646268,1009512274,100190239480,55144036734,216319419842,29211018716]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r90,lp48f297f4c5r26,lp48f297f4c5r115,lp48f297f4c5r131,lp48f297f4c5r150,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r159,lp48f297f4c5r165,lp48f297f4c5r196,lp48f297f4c5r197,lp48f297f4c5r166],[2,13980826816,306715304287,150476002213,38535505402,93679542136,2207306919,2019024548,7287424693,4747365606,194899904944,-97449952272,40025829905,104216342426,76582670708]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r165,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r198,lp48f297f4c5r181,lp48f297f4c5r199,lp48f297f4c5r169],[6,41942480448,39070773689,6621920757,21862274079,14242096818,130824900880,136631892563,220883191161,165432110202,261649800560,69451247560,155748683402,3028536822,87633056148]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r14,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r165,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r200,lp48f297f4c5r188,lp48f297f4c5r201,lp48f297f4c5r169],[6,41942480448,550804603786,6621920757,21862274079,377429688942,347144320722,195714774614,496285493054,165432110202,694288640244,3028536822,648958259526,363187592124,87633056148]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r200,lp48f297f4c5r169,lp48f297f4c5r1,lp48f297f4c5r202],[54,377482324032,59597286813,196760466711,152075902848,-120492411132,648958259526,247197032632,2952333498592,1488888991818,2354848205040,27256831398,788697505332,1316021741344,23897031486]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r189,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r200,lp48f297f4c5r169,lp48f297f4c5r1,lp48f297f4c5r203,lp48f297f4c5r204],[14,97865787712,15451148433,51011972851,97904598872,-168570458052,195714774614,701331676360,386008257138,445718179552,7066585918,204477131012,606698745768,247197032632,131136158114]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r200,lp48f297f4c5r169,lp48f297f4c5r1,lp48f297f4c5r205,lp48f297f4c5r206],[30,209712402240,33109603785,109311370395,-151426841100,377429688942,148596566488,1651450158688,827160551010,1206865067568,15142684110,438165280740,793080038944,152075902848,71210484090]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r159,lp48f297f4c5r165,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r200,lp48f297f4c5r169,lp48f297f4c5r207,lp48f297f4c5r208,lp48f297f4c5r209],[2,13980826816,1083105008948,2207306919,7287424693,4747365606,541945696528,-270972848064,631440421340,55144036734,27572021367,114395119614,892132161924,1088306005294,53125018186]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r146,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r200,lp48f297f4c5r207,lp48f297f4c5r210],[6,41942480448,5122819640,6621920757,21862274079,14242096818,6085966796,33158448326,3208593536,303779311976,165432110202,144805725696,3028536822,175266112296,22129238198]⟩]
private theorem lp48f297f4c5k11:FQ.allOk 14 lp48f297f4c5c11=true:=by decide +kernel
@[reducible] private noncomputable def lp48f297f4c5c12:List FQ.C:=[⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r14,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r159,lp48f297f4c5r165,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r211,lp48f297f4c5r207,lp48f297f4c5r208,lp48f297f4c5r212,lp48f297f4c5r213],[2,13980826816,55144042734,2207306919,7287424693,4747365606,123916909536,-61958454568,79999994000,55144036734,19775845732,18041546472,99060945230,2019024548,66705820174]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r131,lp48f297f4c5r150,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r170,lp48f297f4c5r169,lp48f297f4c5r214,lp48f297f4c5r1],[30,209712402240,33109603785,30285368220,109311370395,71210484090,101495852310,217817824668,379476177518,1579476087518,827160551010,1074262997292,256453071420,375869829018,441822542114]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r14,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r167,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r172,lp48f297f4c5r173],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,105396489393,63454011345,252735456834,115611037442,510863146946,351655360137,-41942488848,-125827441344]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r14,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r167,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r174,lp48f297f4c5r175],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,105396489393,63454011345,252735456834,115611037442,510863146946,351655360137,-8400,41942480448]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r14,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r126,lp48f297f4c5r163,lp48f297f4c5r167,lp48f297f4c5r164,lp48f297f4c5r165,lp48f297f4c5r196,lp48f297f4c5r182,lp48f297f4c5r3,lp48f297f4c5r176],[18,104314102594,17732947779,18171220932,19865762271,65586822237,42726290454,83884952496,105396489393,63454011345,252735456834,115611037442,510863146946,351655360137,41942488848]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r26,lp48f297f4c5r115,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r163,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r215,lp48f297f4c5r216,lp48f297f4c5r166],[2,958741085134,192758500176,95068192746,150212229480,2207306919,7287424693,4747365606,13980826816,273489517296,245133661038,-129754345040,144596833386,2019024548,100810965284]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r113,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r168,lp48f297f4c5r216,lp48f297f4c5r169,lp48f297f4c5r170],[2,13980826816,123842537176,47619564270,55144036734,2207306919,7287424693,4747365606,156222966906,44455347066,148208529544,5615396094,2019024548,49401264196,141057254800]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r189,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r142,lp48f297f4c5r172,lp48f297f4c5r173],[6,27770407641,65061410482,138369790494,27062319708,6057073644,6621920757,21862274079,21151337115,94459700327,35132163131,84245152278,35393433933,-13980829616,-41942480448]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r189,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r142,lp48f297f4c5r174,lp48f297f4c5r175],[6,27770407641,65061410482,138369790494,27062319708,6057073644,6621920757,21862274079,21151337115,94459700327,35132163131,84245152278,35393433933,-2800,13980826816]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r90,lp48f297f4c5r140,lp48f297f4c5r114,lp48f297f4c5r115,lp48f297f4c5r116,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r189,lp48f297f4c5r163,lp48f297f4c5r160,lp48f297f4c5r167,lp48f297f4c5r165,lp48f297f4c5r142,lp48f297f4c5r176],[6,27770407641,65061410482,138369790494,27062319708,6057073644,6621920757,21862274079,21151337115,27961650832,94459700327,35132163131,84245152278,35393433933,13980829616]⟩,⟨[lp48f297f4c5r157,lp48f297f4c5r146,lp48f297f4c5r90,lp48f297f4c5r26,lp48f297f4c5r115,lp48f297f4c5r131,lp48f297f4c5r132,lp48f297f4c5r118,lp48f297f4c5r163,lp48f297f4c5r159,lp48f297f4c5r160,lp48f297f4c5r165,lp48f297f4c5r215,lp48f297f4c5r216,lp48f297f4c5r166],[2,192758500176,958741085134,95068192746,150212229480,2207306919,7287424693,4747365606,13980826816,273489517296,437892161214,-129754345040,144596833386,2019024548,100810965284]⟩]
private theorem lp48f297f4c5k12:FQ.allOk 14 lp48f297f4c5c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE6463x494tr1:EvenRules53 256 ⟨27572021367,3000,-39999997000,9020773236,21091304418,-30112077254,-18551245331,2373682803,6990413408,40000000120,1009512274,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos av ay ez ezr az d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 1 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos un yn ez ezr erz d0x0 d2x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 2 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 3 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp48f297f4c5k1 0 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ay d0x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 6 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ez erz d0x0 d2x0 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 9 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 7 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 10 ζ h.q.hc h.bi h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d1x3 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 11 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.floor um ut ay rb ez az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp48f297f4c5k9 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ut uk yn hg ie d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut av yn hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f2 lp48f297f4c5k1 1 d0x0 d1x0 d2x0)
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 2 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos un yn cm hg ie la high.eq d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp48f297f4c5k0 0 d0x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay ie lm high.eq high.w5 d2x0 d3x0 d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 4 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pos un yn ay ie lm la high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 5 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pos un yn ay ie lm la high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 6 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos un yn cm ie lm la high.eq d2x0 d4x1
   ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
    ·exact False.elim (FQ.f1 lp48f297f4c5k0 0 d0x0 d2x0)
    ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp48f297f4c5k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d1x2 d3x0)
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pos ay hg ie high.eq d0x0 d1x0 d1x2 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 8 ζ h.q.hc h.q.he.1 h.bi uv ay ie lm high.eq high.w5 d0x0 d1x0 d2x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 9 ζ h.q.hv.1 h.bi h.so h.pay.pos ay ie lm high.eq d0x0 d1x0 d1x2 d2x1 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 10 ζ h.q.hv.1 h.bi h.so h.pay.pos ay ie lm high.eq d0x0 d1x0 d1x2 d2x1 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 11 ζ h.q.hv.1 h.bi h.so h.pay.pos ay cm ie lm high.eq d0x0 d1x0 d1x2 d2x1 d4x1
  ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
   ·exact False.elim (FQ.f6 lp48f297f4c5k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 k (170) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 12 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut yn hg ie la high.eq d5x0
       ·exact False.elim (FQ.f6 lp48f297f4c5k5 2 high.eq d0x1 d1x0 d2x0 d4x0 d5x0)
      ·rcases step53 r (170) with d5x0|d5x0
       ·exact False.elim (FQ.f5 lp48f297f4c5k4 0 h.q.ha hg high.eq d0x1 d1x0 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lp48f297f4c5k5 3 h.q.he.2 h.q.ha hg high.eq d4x0 d6x0 d7x0)
         ·rcases step53 p (798) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp48f297f4c5k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq d0x1 d0x3 d2x0 d6x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 13 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x1 d0x2 d2x0 d3x0 d5x0 d7x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 14 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.pay.pole.1 h.pay.floor ut yn ie high.eq d2x0 d3x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k10 15 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 ut ay ie high.eq d0x3 d2x0 d6x0 d7x0 d8x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 h.pay.floor ut ya ie high.eq d2x0 d3x0 d4x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 1 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq d0x1 d0x3 d2x0 d3x0 d6x0 d8x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 2 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 yn hg ie high.eq d3x0 d3x1 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 3 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn ie high.eq high.w2 d0x3 d2x0 d3x0 d3x1 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 4 ζ h.q.hv.2 h.q.ha h.bi h.pay.pos h.pay.pole.1 ut yn ie la high.eq high.w2 d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
     ·exact False.elim (FQ.f6 lp48f297f4c5k5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 5 ζ h.q.ha h.bi h.so h.pay.pos h.pay.pole.1 ut yn ie high.eq high.w2 d0x1 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 6 ζ h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut yn cm ie la high.eq high.w2 d0x1 d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (341) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f9 lp48f297f4c5k8 1 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d0x2 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 7 ζ h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 ut yn cm hg high.eq d0x3 d1x0 d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 lp48f297f4c5k0 1 d0x0 d5x0)
       ·exact False.elim (FQ.f7 lp48f297f4c5k6 0 h.q.he.2 lm high.eq d0x1 d1x0 d3x0 d4x0 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg high.eq d0x1 d0x2 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 9 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d4x0 d5x1 d5x2 d5x3 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lp48f297f4c5k1 2 ay d5x1 d6x0)
        ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lp48f297f4c5k5 5 h.q.he.2 hg lm d0x1 d1x0 d5x1 d7x0)
         ·rcases step53 k (171) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact False.elim (FQ.f9 lp48f297f4c5k8 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d0x2 d8x0 d9x0)
           ·exact False.elim (FQ.f7 lp48f297f4c5k6 1 h.q.hv.1 h.q.hv.2 high.w5 d0x1 d4x0 d7x0 d8x0 d9x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lp48f297f4c5k8 3 h.q.he.2 h.q.hi h.b0 h.so ay d0x2 d3x0 d8x0 d9x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 10 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d4x0 d5x3 d7x0 d9x0 d10x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg high.eq d0x1 d0x2 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (104) with d11x0|d11x0
             ·rcases step53 k (220) with d12x0|d12x0
              ·rcases step53 i (0) with d13x0|d13x0
               ·rcases step53 a (61) with d14x0|d14x0
                ·rcases step53 r (204) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (101) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 11 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d5x3 d10x0 d13x0 d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 12 ζ h.q.hc h.pay.pole.1 ut ya high.eq high.w5 d1x0 d2x0 d4x0 d5x3 d10x0 d13x0 d17x0 d18x0
                   ·exact False.elim (FQ.f9 lp48f297f4c5k8 4 h.q.hi ay high.eq d0x1 d1x0 d4x0 d10x0 d12x0 d16x0 d17x0)
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 13 ζ h.q.hc h.pay.pole.1 ut high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d5x3 d10x0 d13x0 d15x0 d16x0
                 ·exact False.elim (FQ.f5 lp48f297f4c5k4 1 high.eq d4x0 d10x0 d12x0 d14x0 d15x0)
                ·exact False.elim (FQ.f8 lp48f297f4c5k7 0 high.eq high.w5 d0x1 d1x0 d4x0 d10x0 d12x0 d13x0 d14x0)
               ·exact False.elim (FQ.f3 lp48f297f4c5k2 0 h.q.he.2 d0x1 d1x0 d13x0)
              ·rcases step53 w (372) with d13x0|d13x0
               ·rcases step53 p (324) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 14 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay hg high.eq d1x0 d2x0 d5x3 d10x0 d12x0 d13x0 d14x0
                ·rcases step53 a (68) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k11 15 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d5x3 d12x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay hg high.eq d1x0 d2x0 d11x0 d12x0 d13x0 d14x0 d15x0
               ·exact False.elim (FQ.f6 lp48f297f4c5k5 6 h.q.he.2 high.w5 d0x1 d1x0 d4x0 d11x0 d13x0)
             ·rcases step53 i (0) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 1 ζ h.q.hc h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact False.elim (FQ.f3 lp48f297f4c5k2 0 h.q.he.2 d0x1 d1x0 d12x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 2 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 3 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 4 ζ h.q.hi h.so h.pay.pos h.pay.pole.1 ut yn cm lm la high.eq d0x1 d1x0 d2x0 d4x1
    ·exact False.elim (FQ.f4 lp48f297f4c5k3 0 h.q.he.2 h.bi d0x1 d1x0 d2x0)
   ·exact False.elim (FQ.f6 lp48f297f4c5k5 7 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact False.elim (FQ.f8 lp48f297f4c5k7 1 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 5 ζ h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay cm hg ie high.eq d0x1 d0x3 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d0x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 8 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ya cm ie lm high.eq d1x0 d3x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact False.elim (FQ.f8 lp48f297f4c5k7 1 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay cm hg ie high.eq d0x1 d0x3 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 6 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d0x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 8 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp48f297f4c5k12 9 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pos h.pay.pole.1 ut ya cm ie lm high.eq d1x0 d3x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE6463x494tr1

section ProofsLocalPay71PriceProofE6463x253p0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpedf8177c23r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpedf8177c23r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpedf8177c23r2:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def lpedf8177c23r3:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lpedf8177c23r4:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpedf8177c23r5:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpedf8177c23r6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpedf8177c23r7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpedf8177c23r8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpedf8177c23r9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpedf8177c23r10:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpedf8177c23r11:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def lpedf8177c23r12:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpedf8177c23r13:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 1)) (.v 4)) (.v 2))
private noncomputable def lpedf8177c23r14:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lpedf8177c23r15:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 2)
private noncomputable def lpedf8177c23r16:FQ.R:=.le (.v 3) (.k 44)
private noncomputable def lpedf8177c23r17:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpedf8177c23r18:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def lpedf8177c23r19:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 4))
private noncomputable def lpedf8177c23r20:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpedf8177c23r21:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 5)
private noncomputable def lpedf8177c23r22:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 3))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r23:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpedf8177c23r24:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpedf8177c23r25:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpedf8177c23r26:FQ.R:=.eq (.v 5) (.mul (2) (.k 64))
private noncomputable def lpedf8177c23r27:FQ.R:=.eq (.v 5) (.mul (3) (.k 64))
private noncomputable def lpedf8177c23r28:FQ.R:=.le (.mul (4) (.k 64)) (.v 5)
private noncomputable def lpedf8177c23r29:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lpedf8177c23r30:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 0)) (.v 4)) (.v 2))
private noncomputable def lpedf8177c23r31:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lpedf8177c23r32:FQ.R:=.le (.v 5) (.k 44)
private noncomputable def lpedf8177c23r33:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 3)) (.v 0)))
private noncomputable def lpedf8177c23r34:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lpedf8177c23r35:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpedf8177c23r36:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lpedf8177c23r37:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 5)
private noncomputable def lpedf8177c23r38:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lpedf8177c23r39:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r40:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lpedf8177c23r41:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpedf8177c23r42:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpedf8177c23r43:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpedf8177c23r44:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpedf8177c23r45:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 1)) (.k 1)) (.v 4)) (.v 2)) (.k 0)
private noncomputable def lpedf8177c23r46:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 22))
private noncomputable def lpedf8177c23r47:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 3)) (.v 1))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r48:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpedf8177c23r49:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpedf8177c23r50:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 5)
private noncomputable def lpedf8177c23r51:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r52:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpedf8177c23r53:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpedf8177c23r54:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpedf8177c23r55:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lpedf8177c23r56:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpedf8177c23r57:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpedf8177c23r58:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpedf8177c23r59:FQ.R:=.le (.v 4) (.k 42)
private noncomputable def lpedf8177c23r60:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpedf8177c23r61:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpedf8177c23r62:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpedf8177c23r63:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpedf8177c23r64:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpedf8177c23r65:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lpedf8177c23r66:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpedf8177c23r67:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpedf8177c23r68:FQ.R:=.le (.v 2) (.k 18)
private noncomputable def lpedf8177c23r69:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 0)
private noncomputable def lpedf8177c23r70:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpedf8177c23r71:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lpedf8177c23r72:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 4)) (.k 1)) (.v 0)) (.v 1)) (.k 0)
private noncomputable def lpedf8177c23r73:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 6)
private noncomputable def lpedf8177c23r74:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpedf8177c23r75:FQ.R:=.le (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r76:FQ.R:=.le (.sub (.v 2) (.v 3)) (.v 2)
private noncomputable def lpedf8177c23r77:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lpedf8177c23r78:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lpedf8177c23r79:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpedf8177c23r80:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lpedf8177c23r81:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def lpedf8177c23r82:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpedf8177c23r83:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 3))
private noncomputable def lpedf8177c23r84:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpedf8177c23r85:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def lpedf8177c23r86:FQ.R:=.le (.v 7) (.k 43)
private noncomputable def lpedf8177c23r87:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 6)))
private noncomputable def lpedf8177c23r88:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 5))
private noncomputable def lpedf8177c23r89:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 6))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpedf8177c23r90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 5)) (.v 3)) (.v 6)) (.v 2))
private noncomputable def lpedf8177c23r91:FQ.R:=.eq (.v 4) (.mul (3) (.k 64))
private noncomputable def lpedf8177c23r92:FQ.R:=.le (.v 7) (.k 129)
private noncomputable def lpedf8177c23r93:FQ.R:=.le (.mul (64) (.add (.k 8) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lpedf8177c23r94:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 3)) (.v 0)))
private noncomputable def lpedf8177c23r95:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 2)
private noncomputable def lpedf8177c23r96:FQ.R:=.le (.v 7) (.k 55)
private noncomputable def lpedf8177c23r97:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpedf8177c23r98:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpedf8177c23r99:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpedf8177c23r100:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 5)) (.v 7)) (.k 1)) (.v 4)) (.v 1)) (.k 0)
private noncomputable def lpedf8177c23r101:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 0))
private noncomputable def lpedf8177c23r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpedf8177c23r103:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpedf8177c23r104:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def lpedf8177c23r105:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpedf8177c23r106:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpedf8177c23r107:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r108:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpedf8177c23r109:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpedf8177c23r110:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpedf8177c23r111:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 8)) (.mul (2) (.v 2)))
private noncomputable def lpedf8177c23r112:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpedf8177c23r113:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lpedf8177c23r114:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def lpedf8177c23r115:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpedf8177c23r116:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 3)
private noncomputable def lpedf8177c23r117:FQ.R:=.le (.v 5) (.k 52)
private noncomputable def lpedf8177c23r118:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpedf8177c23r119:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lpedf8177c23r120:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 6)
private noncomputable def lpedf8177c23r121:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpedf8177c23r122:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 8)) (.v 4)) (.k 1)) (.v 6)) (.v 7)) (.k 0)
private noncomputable def lpedf8177c23r123:FQ.R:=.le (.v 3) (.k 43)
private noncomputable def lpedf8177c23r124:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r125:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def lpedf8177c23r126:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 7)
private noncomputable def lpedf8177c23r127:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 8)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 7))
private noncomputable def lpedf8177c23r128:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 9)) (.mul (4) (.v 8))) (.mul (2) (.v 7))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpedf8177c23r129:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lpedf8177c23r130:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4)))
private noncomputable def lpedf8177c23r131:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (-8965517041) (.v 3))) (.mul (20000000200) (.sub (.v 4) (.v 5)))) (.mul (20000000000) (.v 6))) (.mul (-8965517241) (.sub (.v 7) (.v 5)))) (.mul (4991263100) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (6896551724) (.v 11))) (.mul (2686476449) (.v 12))) (.mul (2234468648) (.v 10))) (.k 0)
private noncomputable def lpedf8177c23r132:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpedf8177c23r133:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpedf8177c23r134:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpedf8177c23r135:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpedf8177c23r136:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpedf8177c23r137:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpedf8177c23r138:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lpedf8177c23r139:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpedf8177c23r140:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpedf8177c23r141:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpedf8177c23r142:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lpedf8177c23r143:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpedf8177c23r144:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lpedf8177c23r145:FQ.R:=.le (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.mul (3) (.add (.add (.v 12) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpedf8177c23r146:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lpedf8177c23r147:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpedf8177c23r148:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpedf8177c23r149:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpedf8177c23r150:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpedf8177c23r151:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpedf8177c23r152:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpedf8177c23r153:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3000) (.sub (.v 0) (.v 1))) (.mul (3000) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (-8965517041) (.v 3))) (.mul (20000000200) (.sub (.v 4) (.v 5)))) (.mul (20000000000) (.v 6))) (.mul (-8965517241) (.sub (.v 7) (.v 5)))) (.mul (4991263100) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (6896551724) (.v 11))) (.mul (20000000120) (.v 6))) (.mul (2686476449) (.v 12))) (.mul (2234468648) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lpedf8177c23r154:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def lpedf8177c23r155:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpedf8177c23r156:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 0))
private noncomputable def lpedf8177c23r157:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpedf8177c23r158:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lpedf8177c23r159:FQ.R:=.le (.mul (64) (.add (.k 0) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpedf8177c23r160:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpedf8177c23r161:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpedf8177c23r162:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
private noncomputable def lpedf8177c23r163:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lpedf8177c23r164:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpedf8177c23r165:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lpedf8177c23r166:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpedf8177c23r167:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def lpedf8177c23r168:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpedf8177c23r169:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lpedf8177c23r170:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def lpedf8177c23r171:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def lpedf8177c23r172:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpedf8177c23r173:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lpedf8177c23r174:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def lpedf8177c23r175:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpedf8177c23r176:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpedf8177c23r177:FQ.R:=.eq (.v 13) (.mul (2) (.k 64))
private noncomputable def lpedf8177c23r178:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lpedf8177c23r179:FQ.R:=.eq (.v 13) (.mul (3) (.k 64))
private noncomputable def lpedf8177c23r180:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lpedf8177c23r181:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
private noncomputable def lpedf8177c23r182:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpedf8177c23r183:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lpedf8177c23r184:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpedf8177c23r185:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lpedf8177c23r186:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lpedf8177c23r187:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpedf8177c23r188:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpedf8177c23r189:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def lpedf8177c23r190:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lpedf8177c23r191:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpedf8177c23r192:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpedf8177c23r193:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lpedf8177c23r194:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpedf8177c23r195:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpedf8177c23r196:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def lpedf8177c23r197:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lpedf8177c23r198:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lpedf8177c23r199:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lpedf8177c23r200:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpedf8177c23r201:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def lpedf8177c23r202:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpedf8177c23r203:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpedf8177c23r204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpedf8177c23r205:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 8))
private noncomputable def lpedf8177c23r206:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 3)
private noncomputable def lpedf8177c23r207:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpedf8177c23r208:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpedf8177c23r209:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lpedf8177c23r210:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 8))
private noncomputable def lpedf8177c23r211:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpedf8177c23r212:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def lpedf8177c23r213:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def lpedf8177c23r214:FQ.R:=.le (.v 8) (.k 19)
private noncomputable def lpedf8177c23r215:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 8)
private noncomputable def lpedf8177c23r216:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lpedf8177c23r217:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
@[reducible] private noncomputable def lpedf8177c23c0:List FQ.C:=[⟨[lpedf8177c23r0,lpedf8177c23r1],[1,1]⟩,⟨[lpedf8177c23r1,lpedf8177c23r0],[1,1]⟩,⟨[lpedf8177c23r2,lpedf8177c23r3],[1,1]⟩,⟨[lpedf8177c23r0,lpedf8177c23r3],[1,1]⟩]
private theorem lpedf8177c23k0:FQ.allOk 1 lpedf8177c23c0=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c1:List FQ.C:=[⟨[lpedf8177c23r0,lpedf8177c23r4,lpedf8177c23r5],[1,2,1]⟩,⟨[lpedf8177c23r6,lpedf8177c23r0,lpedf8177c23r7],[1,1,1]⟩]
private theorem lpedf8177c23k1:FQ.allOk 2 lpedf8177c23c1=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c2:List FQ.C:=[⟨[lpedf8177c23r8,lpedf8177c23r9,lpedf8177c23r4,lpedf8177c23r10],[3,1,1,2]⟩]
private theorem lpedf8177c23k2:FQ.allOk 3 lpedf8177c23c2=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c3:List FQ.C:=[⟨[lpedf8177c23r11,lpedf8177c23r12,lpedf8177c23r13,lpedf8177c23r14,lpedf8177c23r15,lpedf8177c23r16],[2,-1,1,1,2,4]⟩]
private theorem lpedf8177c23k3:FQ.allOk 5 lpedf8177c23c3=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c4:List FQ.C:=[⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r18,lpedf8177c23r19,lpedf8177c23r20,lpedf8177c23r21,lpedf8177c23r22],[4,2,4,-2,4,2,1]⟩,⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r23,lpedf8177c23r24,lpedf8177c23r25,lpedf8177c23r20,lpedf8177c23r26],[5,3,3,3,1,6,-4]⟩,⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r23,lpedf8177c23r24,lpedf8177c23r25,lpedf8177c23r20,lpedf8177c23r27],[5,3,3,3,1,6,-4]⟩,⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r23,lpedf8177c23r24,lpedf8177c23r25,lpedf8177c23r20,lpedf8177c23r28],[5,3,3,3,1,6,4]⟩,⟨[lpedf8177c23r29,lpedf8177c23r30,lpedf8177c23r14,lpedf8177c23r31,lpedf8177c23r32,lpedf8177c23r33],[1,1,1,2,2,1]⟩,⟨[lpedf8177c23r8,lpedf8177c23r34,lpedf8177c23r35,lpedf8177c23r36,lpedf8177c23r37,lpedf8177c23r38,lpedf8177c23r39],[4,4,-2,2,2,4,1]⟩,⟨[lpedf8177c23r8,lpedf8177c23r34,lpedf8177c23r35,lpedf8177c23r37,lpedf8177c23r38,lpedf8177c23r40,lpedf8177c23r39],[4,4,-2,2,4,2,1]⟩,⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r41,lpedf8177c23r42,lpedf8177c23r43,lpedf8177c23r44],[2,1,1,1,-3,1]⟩,⟨[lpedf8177c23r11,lpedf8177c23r12,lpedf8177c23r45,lpedf8177c23r21,lpedf8177c23r46,lpedf8177c23r47],[2,-1,1,2,1,1]⟩]
private theorem lpedf8177c23k4:FQ.allOk 6 lpedf8177c23c4=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c5:List FQ.C:=[⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r23,lpedf8177c23r24,lpedf8177c23r48,lpedf8177c23r49,lpedf8177c23r50,lpedf8177c23r51],[2,7,3,1,1,2,3,1]⟩,⟨[lpedf8177c23r52,lpedf8177c23r53,lpedf8177c23r54,lpedf8177c23r55,lpedf8177c23r56,lpedf8177c23r57,lpedf8177c23r58,lpedf8177c23r59],[3,3,5,6,1,-1,1,9]⟩,⟨[lpedf8177c23r8,lpedf8177c23r60,lpedf8177c23r55,lpedf8177c23r61,lpedf8177c23r62,lpedf8177c23r49,lpedf8177c23r63,lpedf8177c23r44],[3,1,2,-1,1,3,-5,-1]⟩,⟨[lpedf8177c23r29,lpedf8177c23r64,lpedf8177c23r65,lpedf8177c23r66,lpedf8177c23r31,lpedf8177c23r67,lpedf8177c23r68,lpedf8177c23r69],[12,3,2,2,36,11,12,27]⟩,⟨[lpedf8177c23r52,lpedf8177c23r70,lpedf8177c23r55,lpedf8177c23r71,lpedf8177c23r72,lpedf8177c23r73,lpedf8177c23r74,lpedf8177c23r75],[4,2,4,-2,4,6,2,3]⟩,⟨[lpedf8177c23r52,lpedf8177c23r53,lpedf8177c23r76,lpedf8177c23r77,lpedf8177c23r78,lpedf8177c23r79,lpedf8177c23r80,lpedf8177c23r81],[3,2,3,4,1,1,3,6]⟩]
private theorem lpedf8177c23k5:FQ.allOk 7 lpedf8177c23c5=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c6:List FQ.C:=[⟨[lpedf8177c23r52,lpedf8177c23r53,lpedf8177c23r54,lpedf8177c23r82,lpedf8177c23r83,lpedf8177c23r84,lpedf8177c23r85,lpedf8177c23r86,lpedf8177c23r87],[8,5,3,3,1,1,5,10,5]⟩,⟨[lpedf8177c23r52,lpedf8177c23r53,lpedf8177c23r54,lpedf8177c23r88,lpedf8177c23r89,lpedf8177c23r90,lpedf8177c23r91,lpedf8177c23r92,lpedf8177c23r93],[20,20,6,2,4,8,20,30,15]⟩,⟨[lpedf8177c23r29,lpedf8177c23r64,lpedf8177c23r65,lpedf8177c23r66,lpedf8177c23r94,lpedf8177c23r31,lpedf8177c23r67,lpedf8177c23r95,lpedf8177c23r96],[-6,12,8,8,27,36,44,6,54]⟩,⟨[lpedf8177c23r52,lpedf8177c23r70,lpedf8177c23r97,lpedf8177c23r98,lpedf8177c23r99,lpedf8177c23r100,lpedf8177c23r101],[3,1,3,1,2,2,1]⟩]
private theorem lpedf8177c23k6:FQ.allOk 8 lpedf8177c23c6=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c7:List FQ.C:=[⟨[lpedf8177c23r8,lpedf8177c23r17,lpedf8177c23r23,lpedf8177c23r24,lpedf8177c23r102,lpedf8177c23r103,lpedf8177c23r104,lpedf8177c23r105,lpedf8177c23r106,lpedf8177c23r107],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lpedf8177c23r108,lpedf8177c23r109,lpedf8177c23r110,lpedf8177c23r111,lpedf8177c23r112,lpedf8177c23r113,lpedf8177c23r114,lpedf8177c23r115,lpedf8177c23r116,lpedf8177c23r117],[27,24,60,49,49,108,288,1039,3,27]⟩,⟨[lpedf8177c23r52,lpedf8177c23r53,lpedf8177c23r54,lpedf8177c23r118,lpedf8177c23r119,lpedf8177c23r120,lpedf8177c23r121,lpedf8177c23r122,lpedf8177c23r123,lpedf8177c23r124],[14,4,2,2,4,2,-2,2,2,1]⟩]
private theorem lpedf8177c23k7:FQ.allOk 9 lpedf8177c23c7=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c8:List FQ.C:=[⟨[lpedf8177c23r52,lpedf8177c23r53,lpedf8177c23r54,lpedf8177c23r118,lpedf8177c23r125,lpedf8177c23r126,lpedf8177c23r127,lpedf8177c23r128,lpedf8177c23r129,lpedf8177c23r123,lpedf8177c23r130],[43,20,5,5,3,3,1,1,3,20,5]⟩]
private theorem lpedf8177c23k8:FQ.allOk 10 lpedf8177c23c8=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c9:List FQ.C:=[⟨[lpedf8177c23r131,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r52,lpedf8177c23r102,lpedf8177c23r134,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r139,lpedf8177c23r140],[6,41379310344,179999991000,16800,6206906954,200,16118858694,70250932611,3051036477,29947578600,59999991000,53793103046]⟩,⟨[lpedf8177c23r131,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r142,lpedf8177c23r143,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r145,lpedf8177c23r146,lpedf8177c23r147,lpedf8177c23r148],[54,372413793096,1178137559463,6503387163824,7583387001824,98137559463,754126426662,284260371528,269528207400,15644056261,367665766863,1380962566290,463362402965]⟩,⟨[lpedf8177c23r131,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r141,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r149,lpedf8177c23r138,lpedf8177c23r150,lpedf8177c23r151,lpedf8177c23r152],[1,6896551724,20000000000,11034480159,2686476449,6191248489,6025746359,8965516441,4991263100,200,11034482959,10000000100]⟩]
private theorem lpedf8177c23k9:FQ.allOk 13 lpedf8177c23c9=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c10:List FQ.C:=[⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r52,lpedf8177c23r102,lpedf8177c23r134,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r156],[6,41379310344,120000018720,119999998800,66206897954,200,16118858694,10250941611,63051027477,29947578600,1200,119999982000,26896551523]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r54,lpedf8177c23r136,lpedf8177c23r142,lpedf8177c23r137,lpedf8177c23r158,lpedf8177c23r138,lpedf8177c23r145,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r147,lpedf8177c23r159],[96,662068965504,7043239497062,9475580348834,530955850185,256170276126,628023951399,256170276126,479161257600,577154326,19200,11139409784708,3108672592272,605879373056]⟩,⟨[lpedf8177c23r153,lpedf8177c23r52,lpedf8177c23r160,lpedf8177c23r161,lpedf8177c23r158,lpedf8177c23r138,lpedf8177c23r162,lpedf8177c23r154,lpedf8177c23r163,lpedf8177c23r164,lpedf8177c23r165,lpedf8177c23r166,lpedf8177c23r167,lpedf8177c23r168],[2,257901745104,330716617458,137579848870,39999994000,9982526200,13793103448,701496797784,-343851846968,2942178104,5372952898,106864764730,666229021248,98493540919]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r161,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r164,lpedf8177c23r165,lpedf8177c23r166,lpedf8177c23r170,lpedf8177c23r171,lpedf8177c23r168],[10,68965517240,396346374166,87899334350,49912631000,596346344166,628618356562,2020178892136,14710890520,26864764490,566595836046,408293020736,1525884356024,492467704595]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r135,lpedf8177c23r161,lpedf8177c23r158,lpedf8177c23r138,lpedf8177c23r173,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r164,lpedf8177c23r174],[10,68965517240,333793131046,22068966718,22068966718,26864764490,170721504292,45517232974,70602296180,20689665180,132413798308,66206870154,-66206898154,122169948480,66896551923]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r52,lpedf8177c23r161,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r164,lpedf8177c23r165,lpedf8177c23r171,lpedf8177c23r168],[6,41379310344,497819706442,37115566542,52739600610,29947578600,119999982000,227052330280,791698862910,35086531986,8826534312,16118858694,815534531444,295480622757]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r161,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r176,lpedf8177c23r164,lpedf8177c23r165,lpedf8177c23r177,lpedf8177c23r178],[40,1629195515153,669655219087,98493540919,154610255562,199650524000,62758507287,47126432435,186206882510,351724147950,452817725756,8965517041,-91954041680,-275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r161,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r176,lpedf8177c23r164,lpedf8177c23r165,lpedf8177c23r179,lpedf8177c23r180],[120,4887586545459,2008965657261,295480622757,463830766686,598951572000,188275521861,141379297305,558620647530,1055172443850,1358453177268,26896551123,-56080,275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r161,lpedf8177c23r138,lpedf8177c23r162,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r176,lpedf8177c23r164,lpedf8177c23r165,lpedf8177c23r181],[40,1629195515153,669655219087,98493540919,154610255562,199650524000,183908027280,62758507287,47126432435,186206882510,351724147950,452817725756,8965517041,91954041680]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r135,lpedf8177c23r143,lpedf8177c23r149,lpedf8177c23r144,lpedf8177c23r162,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r182,lpedf8177c23r183,lpedf8177c23r174],[10,333793131046,22068966718,22068966718,26864764490,164652858616,45517232974,49912631000,68965517240,201379315548,66206870154,-66206898154,122169948480,116119529154,66896551923]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r149,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r182,lpedf8177c23r184,lpedf8177c23r168,lpedf8177c23r171,lpedf8177c23r165],[6,41379310344,534935272984,37115566542,29947578600,82884415458,227052330280,791698862910,35086531986,8826534312,72202098528,295480622757,815534531444,16118858694]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r135,lpedf8177c23r143,lpedf8177c23r149,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r182,lpedf8177c23r185,lpedf8177c23r183,lpedf8177c23r177,lpedf8177c23r178],[40,1198850697185,98493540919,619990715180,131034480770,199650524000,668965399230,222988506410,537931030460,327300487182,8965517041,375512597975,-91954041680,-275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r135,lpedf8177c23r143,lpedf8177c23r149,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r182,lpedf8177c23r185,lpedf8177c23r183,lpedf8177c23r179,lpedf8177c23r180],[120,3596552091555,295480622757,1859972145540,393103442310,598951572000,2006896197690,668965519230,1613793091380,981901461546,26896551123,1126537793925,-56080,275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r135,lpedf8177c23r143,lpedf8177c23r149,lpedf8177c23r144,lpedf8177c23r162,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r182,lpedf8177c23r185,lpedf8177c23r183,lpedf8177c23r181],[40,1198850697185,98493540919,619990715180,131034480770,199650524000,183908027280,668965399230,222988506410,537931030460,327300487182,8965517041,375512597975,91954041680]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r163,lpedf8177c23r186,lpedf8177c23r187,lpedf8177c23r166,lpedf8177c23r188,lpedf8177c23r171,lpedf8177c23r168],[2,13793103448,72832010858,112832004858,3416980537,21017009159,9982526200,67161911425,40297146935,2686476449,39702853305,48339437178,134323822450,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r160,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r174,lpedf8177c23r189],[8,55172413792,197241405353,153103457837,51034486479,51034486479,21491811592,13667922148,84068036636,39930104800,306206917274,153103435437,-153103457837,86896554643,166896565523]⟩]
private theorem lpedf8177c23k10:FQ.allOk 14 lpedf8177c23c10=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c11:List FQ.C:=[⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r52,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r171,lpedf8177c23r190,lpedf8177c23r174,lpedf8177c23r191],[2,13793103448,62068972958,40000000000,5372952898,3416980537,21017009159,9982526200,39999994000,400,400,400,8965517041,22068966718]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r187,lpedf8177c23r192,lpedf8177c23r171,lpedf8177c23r190,lpedf8177c23r168],[2,13793103448,96696020060,72832010858,3416980537,21017009159,9982526200,112832004858,107459058360,2686476449,129528024678,214918116320,80594293870,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r52,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r193,lpedf8177c23r194,lpedf8177c23r174],[10,68965517240,288275898072,45517232974,22068966718,22068966718,26864764490,17084902685,105085045795,132413798308,111724103128,-66206898154,66206898154,49912631000,66896551923]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r192,lpedf8177c23r171,lpedf8177c23r195,lpedf8177c23r194,lpedf8177c23r196,lpedf8177c23r168],[2,13793103448,96696020060,72832010858,3416980537,21017009159,112832004858,107459058360,129528024678,214918116320,2686476449,9982526200,80594293870,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r171,lpedf8177c23r195,lpedf8177c23r197,lpedf8177c23r198,lpedf8177c23r199,lpedf8177c23r168],[2,13793103448,72832010858,112832004858,3416980537,21017009159,80594293870,107459058360,214918116320,2686476449,80000000240,209528024918,70611767670,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r163,lpedf8177c23r186,lpedf8177c23r171,lpedf8177c23r195,lpedf8177c23r197,lpedf8177c23r198,lpedf8177c23r200,lpedf8177c23r168],[2,13793103448,72832010858,112832004858,3416980537,21017009159,67161911425,40297146935,134323822450,2686476449,39702853305,48339437178,9982526200,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r142,lpedf8177c23r137,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r193,lpedf8177c23r194,lpedf8177c23r201,lpedf8177c23r174],[12,82758620688,256000038688,16237716140,20501883222,16000001248,126102054954,68413792916,496000002688,-34206895258,50206896506,59895157200,226206912634,102896553571]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r186,lpedf8177c23r171,lpedf8177c23r195,lpedf8177c23r202,lpedf8177c23r168],[2,13793103448,72832010858,44527515280,3416980537,21017009159,9982526200,68304489578,72153174525,35305883835,144306348650,2686476449,23610373173,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r136,lpedf8177c23r142,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r154,lpedf8177c23r163,lpedf8177c23r203,lpedf8177c23r174],[2,13793103448,200595634150,479481926760,215681489916,111696181122,111696181122,3416980537,5372952898,21017009159,9982526200,255257629492,-127628814546,142984293644,99169886571]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r186,lpedf8177c23r192,lpedf8177c23r171,lpedf8177c23r204,lpedf8177c23r115,lpedf8177c23r168],[2,13793103448,92884097362,5372946898,3416980537,21017009159,9982526200,72153174525,89035412815,23610373173,144306348650,2686476449,88356576082,44764011939]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r158,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r176,lpedf8177c23r186,lpedf8177c23r187,lpedf8177c23r177,lpedf8177c23r178],[80,1913563474156,179056047756,810472351159,166887236681,449195419786,399301048000,832643421198,183908035280,79540229754,453793114246,17931034082,-183908083360,-551724137920]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r158,lpedf8177c23r138,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r176,lpedf8177c23r186,lpedf8177c23r179,lpedf8177c23r180,lpedf8177c23r205],[12,435862104004,32237717388,96019129107,50584809069,50344830590,59895157200,37930997882,-44137931036,37931033882,6206899554,-143448278264,27586206896,53793102246]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r187,lpedf8177c23r179,lpedf8177c23r180,lpedf8177c23r206],[120,1150345176834,1249655197566,148584069234,205018832220,1261020549540,392055026310,206896545690,3649654837566,1075862068920,86896552323,1599999975920,275862068960,2400000048000]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r158,lpedf8177c23r138,lpedf8177c23r162,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r176,lpedf8177c23r186,lpedf8177c23r187,lpedf8177c23r181],[80,1913563474156,179056047756,810472351159,166887236681,449195419786,399301048000,367816054560,832643421198,183908035280,79540229754,453793114246,17931034082,183908083360]⟩,⟨[lpedf8177c23r153,lpedf8177c23r157,lpedf8177c23r54,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r136,lpedf8177c23r142,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r162,lpedf8177c23r154,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r203,lpedf8177c23r174],[2,524117869024,155959691886,111696181122,111696181122,3416980537,5372952898,21017009159,9982526200,13793103448,269050732940,-127628814546,107840744958,142984293644,99169886571]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r208,lpedf8177c23r115,lpedf8177c23r168,lpedf8177c23r171,lpedf8177c23r190],[4,27586206896,410206336355,6833961074,42034018318,19965052400,96905537206,322377174680,150731252707,5372952898,338190298667,89528023878,257132199736,85390092042]⟩]
private theorem lpedf8177c23k11:FQ.allOk 14 lpedf8177c23c11=true:=by decide +kernel
@[reducible] private noncomputable def lpedf8177c23c12:List FQ.C:=[⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r115,lpedf8177c23r168,lpedf8177c23r171,lpedf8177c23r193,lpedf8177c23r209,lpedf8177c23r195],[2,13793103448,132424015273,3416980537,21017009159,9982526200,64283050134,99592010655,96415996429,44764011939,128566099868,15740248782,43176008226,2686476449]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r207,lpedf8177c23r115,lpedf8177c23r168,lpedf8177c23r171,lpedf8177c23r204,lpedf8177c23r1,lpedf8177c23r189],[6,41379310344,10250941611,63051027477,29947578600,-50646714870,106842495378,13958398016,295146966956,134292035817,326076550572,8059429347,522414521552,89432623548]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r52,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r115,lpedf8177c23r168,lpedf8177c23r171,lpedf8177c23r204,lpedf8177c23r210,lpedf8177c23r191],[2,13793103448,170132089034,3416980537,21017009159,188053351830,161188587340,87752517966,181482040946,44764011939,322377174280,2686476449,178070825630,290716611618]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r173,lpedf8177c23r154,lpedf8177c23r163,lpedf8177c23r115,lpedf8177c23r168,lpedf8177c23r204,lpedf8177c23r1,lpedf8177c23r211,lpedf8177c23r212],[2,13793103448,27459057720,3416980537,21017009159,102663259788,259056048956,-129528024278,93729522980,44764011939,2686476449,5372946898,112645785988,290716611618]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r136,lpedf8177c23r142,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r115,lpedf8177c23r171,lpedf8177c23r204,lpedf8177c23r1,lpedf8177c23r213,lpedf8177c23r214],[118,813793103432,201601851683,7936797252,1240003540381,588969045800,546823302776,726705831594,5450673883300,4000469908328,154533711865,4188636942512,5186911841778,1495254578374]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r136,lpedf8177c23r142,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r207,lpedf8177c23r115,lpedf8177c23r171,lpedf8177c23r1,lpedf8177c23r213,lpedf8177c23r215],[18,124137931032,30752824833,48356576082,189153082431,89842735800,-42308617704,79422846474,309067423730,669067369730,233074146888,1278033189452,225473301918,180507929586]⟩,⟨[lpedf8177c23r153,lpedf8177c23r52,lpedf8177c23r160,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r208,lpedf8177c23r115,lpedf8177c23r177,lpedf8177c23r178],[120,868046359204,124137955080,268584071634,205018832220,1261020549540,598951572000,668965519230,1613793091380,1464367829570,26896551123,4402298492030,-275862125040,-827586206880]⟩,⟨[lpedf8177c23r153,lpedf8177c23r52,lpedf8177c23r160,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r208,lpedf8177c23r115,lpedf8177c23r179,lpedf8177c23r180],[120,868046359204,124137955080,268584071634,205018832220,1261020549540,598951572000,668965519230,1613793091380,1464367829570,26896551123,4402298492030,-56080,275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r52,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r138,lpedf8177c23r173,lpedf8177c23r162,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r207,lpedf8177c23r208,lpedf8177c23r115,lpedf8177c23r181],[120,868046359204,268584071634,205018832220,1261020549540,723089527080,124137955080,551724081840,668965519230,1613793091380,1464367829570,26896551123,4402298492030,275862125040]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r216,lpedf8177c23r171,lpedf8177c23r199,lpedf8177c23r168],[6,41379310344,1057542417351,13105922612,10250941611,63051027477,47490844593,1164436476739,279682128259,967131522840,16118858694,815534531444,17543265993,295480622757]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r54,lpedf8177c23r141,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r216,lpedf8177c23r171,lpedf8177c23r197,lpedf8177c23r198,lpedf8177c23r168],[2,13793103448,358361894448,398361888448,3416980537,21017009159,9982526200,36847290690,57105976718,5372952898,302118487852,409130069596,454540535652,98493540919]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r157,lpedf8177c23r54,lpedf8177c23r17,lpedf8177c23r172,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r154,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r217,lpedf8177c23r216,lpedf8177c23r174],[2,13793103448,353887123892,1907804046720,262138862266,262138862266,3416980537,21017009159,9982526200,427192122228,899248591656,-213596060914,250443351604,5372952898,163645321347]⟩,⟨[lpedf8177c23r153,lpedf8177c23r132,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r144,lpedf8177c23r155,lpedf8177c23r163,lpedf8177c23r175,lpedf8177c23r216,lpedf8177c23r171,lpedf8177c23r202,lpedf8177c23r168],[2,13793103448,56178647204,358361894448,3416980537,21017009159,9982526200,398361888448,36847290690,57105976718,5372952898,302118487852,45410466056,98493540919]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r173,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r216,lpedf8177c23r194,lpedf8177c23r177,lpedf8177c23r178],[40,1324367935759,57241377091,98493540919,68339610740,420340183180,175862073975,857241257091,222988506410,537931030460,8965517041,375512597975,-91954041680,-275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r173,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r216,lpedf8177c23r194,lpedf8177c23r179,lpedf8177c23r180],[120,3973103807277,171724131273,295480622757,205018832220,1261020549540,527586221925,2571723771273,668965519230,1613793091380,26896551123,1126537793925,-56080,275862068960]⟩,⟨[lpedf8177c23r153,lpedf8177c23r133,lpedf8177c23r54,lpedf8177c23r135,lpedf8177c23r136,lpedf8177c23r137,lpedf8177c23r173,lpedf8177c23r162,lpedf8177c23r155,lpedf8177c23r169,lpedf8177c23r163,lpedf8177c23r216,lpedf8177c23r194,lpedf8177c23r181],[40,1324367935759,57241377091,98493540919,68339610740,420340183180,175862073975,183908027280,857241257091,222988506410,537931030460,8965517041,375512597975,91954041680]⟩]
private theorem lpedf8177c23k12:FQ.allOk 14 lpedf8177c23c12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x253p0r0:EvenRules53 64 ⟨3000,3000,-19999997000,-8965517041,20000000200,20000000000,-8965517241,4991263100,6896551724,20000000120,2686476449,2234468648,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpedf8177c23k9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.pay.pos h.pay.pole.1 ut yn ezr d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpedf8177c23k9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.pay.floor um ut ay rb az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpedf8177c23k9 2 ζ h.q.hc h.q.he.1 h.q.hv.2 h.pay.pos h.pay.pole.1 ut uv yn kz kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.pay.pos h.pay.pole.1 ut yn hg ie d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.pay.pole.1 h.pay.floor ut av yn rb hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases h.mains60 high.toHigh53 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
  ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f2 lpedf8177c23k1 0 d0x0 d1x0 d2x0)
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f1 lpedf8177c23k0 0 d0x0 d3x0)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 w (85) with d5x0|d5x0
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lpedf8177c23k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d4x0 d7x0)
         ·exact False.elim (FQ.f8 lpedf8177c23k6 0 h.q.hv.1 h.q.hv.2 h.q.ha ie lm high.w5 d5x0 d6x0 d7x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lpedf8177c23k4 0 h.q.he.2 h.q.ha hg high.eq d4x0 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 2 ζ h.q.hi h.q.ha un av yn cm hg high.eq d2x0 d3x1 d4x0 d5x0 d7x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f7 lpedf8177c23k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d4x0 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 3 ζ h.q.hc h.q.hv.1 un yn ie lm high.eq d2x0 d3x1 d4x0 d5x0 d6x0 d7x0
        ·exact False.elim (FQ.f6 lpedf8177c23k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d4x0 d6x0)
        ·exact False.elim (FQ.f6 lpedf8177c23k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d4x0 d6x0)
        ·exact False.elim (FQ.f6 lpedf8177c23k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d4x0 d6x0)
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 4 ζ h.q.hc h.q.he.1 h.b0 h.so h.pay.pos un av yn ya hg ie high.eq d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 5 ζ h.q.hc h.q.he.1 h.q.hi un ay ie lm high.eq high.w5 d2x0 d3x1 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 6 ζ h.q.he.1 h.q.hv.1 h.pay.pos un yn ie lm high.eq high.w2 d2x0 d3x1 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 7 ζ h.q.he.1 h.q.hv.1 h.pay.pos un yn ie lm high.eq high.w2 d2x0 d3x1 d5x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 8 ζ h.q.he.1 h.q.hv.1 h.pay.pos un yn cm ie lm high.eq high.w2 d2x0 d3x1 d5x1
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 9 ζ h.q.he.1 h.b0 h.so h.pay.pos um uv ay cm hg ie high.eq d0x0 d1x2 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f1 lpedf8177c23k0 0 d0x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 10 ζ h.q.hc h.q.he.1 uv ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 11 ζ h.q.he.1 h.pay.pos um uv ay ie lm high.eq d0x0 d0x1 d1x2 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 12 ζ h.q.he.1 h.pay.pos um uv ay ie lm high.eq d0x0 d0x1 d1x2 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 13 ζ h.q.he.1 h.pay.pos um uv ay cm ie lm high.eq d0x0 d0x1 d1x2 d3x1
  ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
   ·rcases step53 r (42) with d2x0|d2x0
    ·exact False.elim (FQ.f7 lpedf8177c23k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lpedf8177c23k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 14 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut yn high.eq d0x1 d0x3 d1x0 d2x0 d3x0 d5x0
      ·exact False.elim (FQ.f7 lpedf8177c23k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d4x0 d4x1)
     ·exact False.elim (FQ.f6 lpedf8177c23k4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpedf8177c23k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpedf8177c23k4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d1x0 d3x0)
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact False.elim (FQ.f1 lpedf8177c23k0 1 d0x0 d3x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k10 15 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 ut yn hg ie high.eq d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 0 ζ h.q.hc h.q.he.1 h.q.hi h.pay.pos h.pay.pole.1 ut yn ie high.eq d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.pay.pole.1 ut yn ie high.eq d0x3 d1x0 d2x0 d3x0 d4x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lpedf8177c23k1 1 ay d3x1 d4x0)
      ·rcases step53 k (44) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut hg ie high.eq d3x1 d4x0 d6x0
        ·exact False.elim (FQ.f6 lpedf8177c23k4 4 high.eq d0x1 d1x0 d2x0 d5x0 d6x0)
       ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
        ·rcases step53 a (2) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact False.elim (FQ.f6 lpedf8177c23k4 5 h.q.he.2 hg high.eq d3x1 d5x0 d6x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.pay.pole.1 ut ie high.eq d1x0 d2x0 d3x3 d4x0 d7x0 d8x0
         ·rcases h.vCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4,d8x5⟩
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact False.elim (FQ.f5 lpedf8177c23k3 0 hg high.eq d0x1 d1x0 d7x0 d9x0)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact False.elim (FQ.f6 lpedf8177c23k4 6 h.q.he.2 hg high.eq d5x0 d6x0 d7x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut ay high.eq d2x0 d3x3 d6x0 d9x0 d10x0 d11x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact False.elim (FQ.f6 lpedf8177c23k4 6 h.q.he.2 hg high.eq d5x0 d6x0 d7x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut high.eq d0x1 d2x0 d3x3 d6x0 d9x0 d10x0 d11x0
          ·exact False.elim (FQ.f1 lpedf8177c23k0 2 d7x0 d8x1)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 6 ζ h.q.hc h.q.hv.1 h.pay.pos h.pay.pole.1 h.pay.floor ut hg ie high.eq d3x1 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut ay ie high.eq d0x1 d2x0 d3x3 d6x0 d7x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg high.eq d3x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d3x3 d4x0 d5x0
      ·exact False.elim (FQ.f1 lpedf8177c23k0 3 d3x1 d4x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 10 ζ h.q.he.1 h.pay.pos h.pay.pole.1 ut av yn ie high.eq high.w2 d0x1 d0x3 d2x0 d2x1
    ·rcases step53 k (129) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (8) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 11 ζ h.q.he.1 h.pay.pos h.pay.pole.1 ut av yn ie high.eq high.w2 d0x1 d2x0 d2x1 d4x0
      ·exact False.elim (FQ.f8 lpedf8177c23k6 1 h.q.hv.1 h.q.hv.2 h.q.ha high.eq high.w5 d0x1 d2x0 d3x0 d4x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 12 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut yn ay ie high.eq d0x3 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 13 ζ h.q.he.1 h.pay.pos h.pay.pole.1 ut av yn cm ie high.eq high.w2 d0x1 d0x3 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 14 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay cm hg high.eq d0x1 d0x2 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lpedf8177c23k0 1 d0x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k11 15 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut yn lm high.eq d0x1 d0x3 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases step53 i (0) with d5x0|d5x0
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 1 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x1 d1x0 d2x0 d3x0 d4x3 d5x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 2 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d3x0 d4x3 d7x0 d8x0
         ·rcases step53 w (93) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 3 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut ya hg high.eq d1x0 d2x0 d4x3 d5x0 d7x0 d8x0
          ·exact False.elim (FQ.f7 lpedf8177c23k5 3 high.eq high.w5 d0x1 d1x0 d3x0 d5x0 d6x0 d8x0)
        ·rcases step53 p (52) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lpedf8177c23k7 1 h.pay.floor high.eq high.w5 d0x1 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0)
         ·rcases step53 k (55) with d8x0|d8x0
          ·exact False.elim (FQ.f8 lpedf8177c23k6 2 high.eq high.w5 d0x1 d1x0 d2x0 d3x0 d5x0 d6x0 d8x0)
          ·rcases step53 a (19) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 4 ζ h.q.hc h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d1x0 d3x0 d4x3 d5x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 5 ζ h.q.hc h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d0x1 d1x0 d3x0 d5x0 d8x0 d9x0
       ·exact False.elim (FQ.f3 lpedf8177c23k2 0 h.q.he.2 d0x1 d1x0 d5x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 6 ζ h.q.hi h.q.ha h.pay.pos h.pay.pole.1 ut yn lm high.eq d0x1 d0x3 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 7 ζ h.q.hi h.q.ha h.pay.pos h.pay.pole.1 ut yn lm high.eq d0x1 d0x3 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 8 ζ h.q.hi h.pay.pos h.pay.pole.1 ut yn ya cm lm high.eq d0x1 d0x3 d1x0 d3x1
   ·exact False.elim (FQ.f6 lpedf8177c23k4 7 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact False.elim (FQ.f8 lpedf8177c23k6 3 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
   ·rcases step53 k (43) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact False.elim (FQ.f9 lpedf8177c23k7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d2x0 d3x0)
     ·exact False.elim (FQ.f10 lpedf8177c23k8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie lm high.w5 d1x0 d2x0 d3x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lpedf8177c23k5 4 h.q.he.1 ay hg high.eq d0x1 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut ay ie lm high.eq d0x3 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·exact False.elim (FQ.f7 lpedf8177c23k5 5 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lpedf8177c23k4 8 hg high.eq d0x1 d2x0 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut ay high.eq high.w5 d0x3 d3x0 d5x0 d6x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay hg ie high.eq d0x1 d0x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.pay.pole.1 ut ay ie high.eq high.w5 d0x3 d3x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 13 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d0x3 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 14 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d0x3 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 15 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut ya cm ie lm high.eq d0x3 d1x0 d3x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact False.elim (FQ.f8 lpedf8177c23k6 3 h.q.hv.1 ay ie lm high.eq d0x1 d1x0)
   ·rcases step53 k (43) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact False.elim (FQ.f9 lpedf8177c23k7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d2x0 d3x0)
     ·exact False.elim (FQ.f10 lpedf8177c23k8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie lm high.w5 d1x0 d2x0 d3x0)
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact False.elim (FQ.f7 lpedf8177c23k5 4 h.q.he.1 ay hg high.eq d0x1 d2x0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 9 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut ay ie lm high.eq d0x3 d3x0 d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (22) with d5x0|d5x0
       ·rcases step53 r (44) with d6x0|d6x0
        ·exact False.elim (FQ.f7 lpedf8177c23k5 5 h.q.hv.1 h.q.hv.2 ya hg ie lm d4x0 d6x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lpedf8177c23k4 8 hg high.eq d0x1 d2x0 d5x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.pay.pole.1 ut ay high.eq high.w5 d0x3 d3x0 d5x0 d6x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay hg ie high.eq d0x1 d0x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.pay.pole.1 ut ay ie high.eq high.w5 d0x3 d3x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 13 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d0x3 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 14 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut ya ie lm high.eq d0x3 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpedf8177c23k12 15 ζ h.q.he.1 h.q.hv.1 h.pay.pos h.pay.pole.1 ut ya cm ie lm high.eq d0x3 d1x0 d3x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x253p0r0

section ProofsLocalPay71PriceProofE6463x267y2r7
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp81d350c29ar0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp81d350c29ar1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp81d350c29ar2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp81d350c29ar3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp81d350c29ar4:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp81d350c29ar5:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp81d350c29ar6:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 0)
private noncomputable def lp81d350c29ar7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp81d350c29ar8:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp81d350c29ar9:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar10:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp81d350c29ar11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp81d350c29ar12:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp81d350c29ar13:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp81d350c29ar14:FQ.R:=.le (.v 3) (.k 46)
private noncomputable def lp81d350c29ar15:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def lp81d350c29ar16:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp81d350c29ar17:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp81d350c29ar18:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp81d350c29ar19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp81d350c29ar20:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def lp81d350c29ar21:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def lp81d350c29ar22:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def lp81d350c29ar23:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp81d350c29ar24:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp81d350c29ar25:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lp81d350c29ar26:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp81d350c29ar27:FQ.R:=.le (.v 4) (.k 54)
private noncomputable def lp81d350c29ar28:FQ.R:=.le (.v 2) (.k 7)
private noncomputable def lp81d350c29ar29:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar30:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp81d350c29ar31:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp81d350c29ar32:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lp81d350c29ar33:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp81d350c29ar34:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp81d350c29ar35:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def lp81d350c29ar36:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp81d350c29ar37:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp81d350c29ar38:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp81d350c29ar39:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lp81d350c29ar40:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp81d350c29ar41:FQ.R:=.eq (.v 5) (.mul (2) (.k 64))
private noncomputable def lp81d350c29ar42:FQ.R:=.eq (.v 5) (.mul (3) (.k 64))
private noncomputable def lp81d350c29ar43:FQ.R:=.le (.mul (4) (.k 64)) (.v 5)
private noncomputable def lp81d350c29ar44:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def lp81d350c29ar45:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lp81d350c29ar46:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lp81d350c29ar47:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lp81d350c29ar48:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 21))
private noncomputable def lp81d350c29ar49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lp81d350c29ar50:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp81d350c29ar51:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp81d350c29ar52:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp81d350c29ar53:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp81d350c29ar54:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp81d350c29ar55:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp81d350c29ar56:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp81d350c29ar57:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lp81d350c29ar58:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lp81d350c29ar59:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp81d350c29ar60:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar61:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 5)) (.v 3)) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar62:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp81d350c29ar63:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lp81d350c29ar64:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 0))
private noncomputable def lp81d350c29ar65:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 3)) (.v 1)))
private noncomputable def lp81d350c29ar66:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lp81d350c29ar67:FQ.R:=.le (.v 5) (.k 53)
private noncomputable def lp81d350c29ar68:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp81d350c29ar69:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 0)))
private noncomputable def lp81d350c29ar70:FQ.R:=.le (.v 6) (.k 54)
private noncomputable def lp81d350c29ar71:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 2)
private noncomputable def lp81d350c29ar72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp81d350c29ar73:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp81d350c29ar74:FQ.R:=.le (.k 64) (.v 1)
private noncomputable def lp81d350c29ar75:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp81d350c29ar76:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp81d350c29ar77:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5)))
private noncomputable def lp81d350c29ar78:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 25))
private noncomputable def lp81d350c29ar79:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar80:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp81d350c29ar81:FQ.R:=.le (.v 3) (.k 18)
private noncomputable def lp81d350c29ar82:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 1)
private noncomputable def lp81d350c29ar83:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp81d350c29ar84:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp81d350c29ar85:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp81d350c29ar86:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp81d350c29ar87:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp81d350c29ar88:FQ.R:=.le (.mul (2) (.add (.k 2) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp81d350c29ar89:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lp81d350c29ar90:FQ.R:=.le (.mul (2) (.add (.k 6) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp81d350c29ar91:FQ.R:=.le (.v 5) (.k 50)
private noncomputable def lp81d350c29ar92:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def lp81d350c29ar93:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp81d350c29ar94:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar95:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp81d350c29ar96:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp81d350c29ar97:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp81d350c29ar98:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def lp81d350c29ar99:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 0) (.v 7)) (.v 1)))
private noncomputable def lp81d350c29ar100:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar101:FQ.R:=.le (.v 5) (.k 52)
private noncomputable def lp81d350c29ar102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp81d350c29ar103:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp81d350c29ar104:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def lp81d350c29ar105:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp81d350c29ar106:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lp81d350c29ar107:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 2))
private noncomputable def lp81d350c29ar108:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp81d350c29ar109:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def lp81d350c29ar110:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp81d350c29ar111:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp81d350c29ar112:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def lp81d350c29ar113:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 8) (.v 6))
private noncomputable def lp81d350c29ar114:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lp81d350c29ar115:FQ.R:=.le (.v 8) (.k 52)
private noncomputable def lp81d350c29ar116:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp81d350c29ar117:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp81d350c29ar118:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def lp81d350c29ar119:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def lp81d350c29ar120:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp81d350c29ar121:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp81d350c29ar122:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar123:FQ.R:=.le (.v 7) (.k 54)
private noncomputable def lp81d350c29ar124:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp81d350c29ar125:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp81d350c29ar126:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 8)) (.v 7)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar127:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 2))
private noncomputable def lp81d350c29ar128:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 5) (.v 8))
private noncomputable def lp81d350c29ar129:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29360033351) (.sub (.v 0) (.v 1))) (.mul (21861400136) (.v 1))) (.mul (-24320391232) (.v 2))) (.mul (9081065351) (.v 3))) (.mul (10732944430) (.sub (.v 4) (.v 5)))) (.mul (-19814009381) (.v 6))) (.mul (-11847722608) (.sub (.v 7) (.v 5)))) (.mul (557389189) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3881435836) (.v 11))) (.mul (335497361) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp81d350c29ar130:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp81d350c29ar131:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp81d350c29ar132:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp81d350c29ar133:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp81d350c29ar134:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp81d350c29ar135:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp81d350c29ar136:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp81d350c29ar137:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp81d350c29ar138:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp81d350c29ar139:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp81d350c29ar140:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp81d350c29ar141:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp81d350c29ar142:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp81d350c29ar143:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp81d350c29ar144:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp81d350c29ar145:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp81d350c29ar146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lp81d350c29ar147:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp81d350c29ar148:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp81d350c29ar149:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp81d350c29ar150:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp81d350c29ar151:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar152:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp81d350c29ar153:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def lp81d350c29ar154:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def lp81d350c29ar155:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp81d350c29ar156:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lp81d350c29ar157:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp81d350c29ar158:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp81d350c29ar159:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp81d350c29ar160:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp81d350c29ar161:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp81d350c29ar162:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp81d350c29ar163:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lp81d350c29ar164:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (29360033351) (.sub (.v 0) (.v 1))) (.mul (21861400136) (.v 1))) (.mul (-24320391232) (.v 2))) (.mul (9081065351) (.v 3))) (.mul (10732944430) (.sub (.v 4) (.v 5)))) (.mul (-19814009381) (.v 6))) (.mul (-11847722608) (.sub (.v 7) (.v 5)))) (.mul (557389189) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3881435836) (.v 11))) (.mul (30000000120) (.v 6))) (.mul (335497361) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp81d350c29ar165:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp81d350c29ar166:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp81d350c29ar167:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def lp81d350c29ar168:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp81d350c29ar169:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp81d350c29ar170:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp81d350c29ar171:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
private noncomputable def lp81d350c29ar172:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp81d350c29ar173:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp81d350c29ar174:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp81d350c29ar175:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp81d350c29ar176:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp81d350c29ar177:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp81d350c29ar178:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lp81d350c29ar179:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp81d350c29ar180:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp81d350c29ar181:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp81d350c29ar182:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def lp81d350c29ar183:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar184:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp81d350c29ar185:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp81d350c29ar186:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def lp81d350c29ar187:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp81d350c29ar188:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp81d350c29ar189:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def lp81d350c29ar190:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def lp81d350c29ar191:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar192:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp81d350c29ar193:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp81d350c29ar194:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def lp81d350c29ar195:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar196:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp81d350c29ar197:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp81d350c29ar198:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp81d350c29ar199:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp81d350c29ar200:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def lp81d350c29ar201:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp81d350c29ar202:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp81d350c29ar203:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp81d350c29ar204:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp81d350c29ar205:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp81d350c29ar206:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 22))
private noncomputable def lp81d350c29ar207:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar208:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 24))
private noncomputable def lp81d350c29ar209:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def lp81d350c29ar210:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 6))
private noncomputable def lp81d350c29ar211:FQ.R:=.le (.mul (2) (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp81d350c29ar212:FQ.R:=.le (.v 8) (.k 14)
private noncomputable def lp81d350c29ar213:FQ.R:=.le (.mul (2) (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp81d350c29ar214:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def lp81d350c29ar215:FQ.R:=.le (.v 12) (.k 74)
private noncomputable def lp81d350c29ar216:FQ.R:=.le (.v 8) (.k 15)
private noncomputable def lp81d350c29ar217:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 8)
private noncomputable def lp81d350c29ar218:FQ.R:=.le (.add (.k 74) (.k 1)) (.v 12)
private noncomputable def lp81d350c29ar219:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 8))
private noncomputable def lp81d350c29ar220:FQ.R:=.le (.mul (2) (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp81d350c29ar221:FQ.R:=.le (.v 7) (.k 93)
private noncomputable def lp81d350c29ar222:FQ.R:=.le (.add (.k 18) (.k 1)) (.v 8)
private noncomputable def lp81d350c29ar223:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 12)
private noncomputable def lp81d350c29ar224:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp81d350c29ar225:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp81d350c29ar226:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lp81d350c29ar227:FQ.R:=.eq (.v 13) (.mul (2) (.k 64))
private noncomputable def lp81d350c29ar228:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp81d350c29ar229:FQ.R:=.eq (.v 13) (.mul (3) (.k 64))
private noncomputable def lp81d350c29ar230:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp81d350c29ar231:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
@[reducible] private noncomputable def lp81d350c29ac0:List FQ.C:=[⟨[lp81d350c29ar0,lp81d350c29ar1],[1,1]⟩,⟨[lp81d350c29ar1,lp81d350c29ar0],[1,1]⟩]
private theorem lp81d350c29ak0:FQ.allOk 1 lp81d350c29ac0=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac1:List FQ.C:=[⟨[lp81d350c29ar0,lp81d350c29ar2,lp81d350c29ar3],[1,2,1]⟩,⟨[lp81d350c29ar4,lp81d350c29ar0,lp81d350c29ar5],[1,1,1]⟩,⟨[lp81d350c29ar4,lp81d350c29ar6,lp81d350c29ar7],[1,1,1]⟩]
private theorem lp81d350c29ak1:FQ.allOk 2 lp81d350c29ac1=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac2:List FQ.C:=[⟨[lp81d350c29ar8,lp81d350c29ar2,lp81d350c29ar9,lp81d350c29ar10],[2,1,1,3]⟩,⟨[lp81d350c29ar11,lp81d350c29ar2,lp81d350c29ar12,lp81d350c29ar13],[3,1,1,2]⟩]
private theorem lp81d350c29ak2:FQ.allOk 3 lp81d350c29ac2=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac3:List FQ.C:=[⟨[lp81d350c29ar8,lp81d350c29ar2,lp81d350c29ar9,lp81d350c29ar14,lp81d350c29ar15],[2,1,1,3,3]⟩,⟨[lp81d350c29ar11,lp81d350c29ar16,lp81d350c29ar17,lp81d350c29ar18,lp81d350c29ar19],[3,2,1,1,2]⟩]
private theorem lp81d350c29ak3:FQ.allOk 4 lp81d350c29ac3=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac4:List FQ.C:=[⟨[lp81d350c29ar11,lp81d350c29ar20,lp81d350c29ar21,lp81d350c29ar22,lp81d350c29ar23],[1,2,2,1,1]⟩,⟨[lp81d350c29ar24,lp81d350c29ar25,lp81d350c29ar26,lp81d350c29ar27,lp81d350c29ar28,lp81d350c29ar29],[2,4,1,2,2,4]⟩]
private theorem lp81d350c29ak4:FQ.allOk 5 lp81d350c29ac4=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac5:List FQ.C:=[⟨[lp81d350c29ar8,lp81d350c29ar30,lp81d350c29ar31,lp81d350c29ar32,lp81d350c29ar33,lp81d350c29ar34,lp81d350c29ar35],[3,2,3,4,1,1,6]⟩,⟨[lp81d350c29ar11,lp81d350c29ar36,lp81d350c29ar37,lp81d350c29ar38,lp81d350c29ar39,lp81d350c29ar40,lp81d350c29ar41],[5,3,3,3,1,6,-4]⟩,⟨[lp81d350c29ar11,lp81d350c29ar36,lp81d350c29ar37,lp81d350c29ar38,lp81d350c29ar39,lp81d350c29ar40,lp81d350c29ar42],[5,3,3,3,1,6,-4]⟩,⟨[lp81d350c29ar11,lp81d350c29ar36,lp81d350c29ar37,lp81d350c29ar38,lp81d350c29ar39,lp81d350c29ar40,lp81d350c29ar43],[5,3,3,3,1,6,4]⟩]
private theorem lp81d350c29ak5:FQ.allOk 6 lp81d350c29ac5=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac6:List FQ.C:=[⟨[lp81d350c29ar8,lp81d350c29ar30,lp81d350c29ar44,lp81d350c29ar45,lp81d350c29ar46,lp81d350c29ar47,lp81d350c29ar48,lp81d350c29ar49],[6,4,2,2,2,3,3,3]⟩,⟨[lp81d350c29ar11,lp81d350c29ar50,lp81d350c29ar32,lp81d350c29ar51,lp81d350c29ar52,lp81d350c29ar53,lp81d350c29ar54,lp81d350c29ar55],[3,1,2,-1,1,3,-5,-1]⟩,⟨[lp81d350c29ar8,lp81d350c29ar56,lp81d350c29ar57,lp81d350c29ar58,lp81d350c29ar59,lp81d350c29ar60,lp81d350c29ar61,lp81d350c29ar62],[8,3,9,6,4,1,3,6]⟩,⟨[lp81d350c29ar11,lp81d350c29ar63,lp81d350c29ar64,lp81d350c29ar58,lp81d350c29ar65,lp81d350c29ar59,lp81d350c29ar66,lp81d350c29ar67],[9,2,2,8,5,5,5,10]⟩,⟨[lp81d350c29ar24,lp81d350c29ar68,lp81d350c29ar25,lp81d350c29ar69,lp81d350c29ar70,lp81d350c29ar71,lp81d350c29ar72,lp81d350c29ar73],[-2,4,12,9,18,2,8,20]⟩,⟨[lp81d350c29ar11,lp81d350c29ar74,lp81d350c29ar75,lp81d350c29ar76,lp81d350c29ar59,lp81d350c29ar77,lp81d350c29ar78,lp81d350c29ar79],[29,12,-10,2,5,5,18,10]⟩,⟨[lp81d350c29ar11,lp81d350c29ar56,lp81d350c29ar80,lp81d350c29ar58,lp81d350c29ar59,lp81d350c29ar77,lp81d350c29ar81,lp81d350c29ar82],[11,8,2,24,5,5,8,18]⟩]
private theorem lp81d350c29ak6:FQ.allOk 7 lp81d350c29ac6=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac7:List FQ.C:=[⟨[lp81d350c29ar11,lp81d350c29ar83,lp81d350c29ar32,lp81d350c29ar84,lp81d350c29ar85,lp81d350c29ar86,lp81d350c29ar87,lp81d350c29ar88,lp81d350c29ar89],[29,10,12,-10,2,5,5,10,18]⟩,⟨[lp81d350c29ar11,lp81d350c29ar83,lp81d350c29ar32,lp81d350c29ar84,lp81d350c29ar85,lp81d350c29ar86,lp81d350c29ar87,lp81d350c29ar90,lp81d350c29ar91],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp81d350c29ar11,lp81d350c29ar56,lp81d350c29ar80,lp81d350c29ar58,lp81d350c29ar92,lp81d350c29ar86,lp81d350c29ar93,lp81d350c29ar94,lp81d350c29ar70],[22,-2,4,12,9,10,10,2,18]⟩,⟨[lp81d350c29ar95,lp81d350c29ar96,lp81d350c29ar97,lp81d350c29ar98,lp81d350c29ar99,lp81d350c29ar100,lp81d350c29ar101,lp81d350c29ar72,lp81d350c29ar10],[9,8,20,96,36,1,9,49,379]⟩]
private theorem lp81d350c29ak7:FQ.allOk 8 lp81d350c29ac7=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac8:List FQ.C:=[⟨[lp81d350c29ar11,lp81d350c29ar36,lp81d350c29ar37,lp81d350c29ar38,lp81d350c29ar102,lp81d350c29ar103,lp81d350c29ar104,lp81d350c29ar105,lp81d350c29ar106,lp81d350c29ar107],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lp81d350c29ar8,lp81d350c29ar36,lp81d350c29ar108,lp81d350c29ar109,lp81d350c29ar110,lp81d350c29ar111,lp81d350c29ar112,lp81d350c29ar113,lp81d350c29ar114,lp81d350c29ar115],[7,1,1,6,3,-3,1,3,3,8]⟩,⟨[lp81d350c29ar8,lp81d350c29ar116,lp81d350c29ar117,lp81d350c29ar118,lp81d350c29ar119,lp81d350c29ar120,lp81d350c29ar121,lp81d350c29ar122,lp81d350c29ar123,lp81d350c29ar124],[8,6,6,12,12,3,4,4,6,6]⟩,⟨[lp81d350c29ar8,lp81d350c29ar116,lp81d350c29ar117,lp81d350c29ar119,lp81d350c29ar125,lp81d350c29ar86,lp81d350c29ar126,lp81d350c29ar70,lp81d350c29ar127,lp81d350c29ar128],[8,6,6,12,3,4,4,6,6,12]⟩]
private theorem lp81d350c29ak8:FQ.allOk 9 lp81d350c29ac8=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac9:List FQ.C:=[⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar134,lp81d350c29ar135,lp81d350c29ar136,lp81d350c29ar137,lp81d350c29ar138,lp81d350c29ar139,lp81d350c29ar140],[1,3881435836,932612377,15307628330,7498633015,200,335497361,150,557389039,100,19814009281,557389039,-9081064951,1114778578]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar137,lp81d350c29ar139,lp81d350c29ar86],[1,3881435836,2047390355,15307628330,7498633015,200,335497361,1114778478,100,557389189,19814009381,-9081064951,1114777978]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar31,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar143,lp81d350c29ar137,lp81d350c29ar139,lp81d350c29ar144,lp81d350c29ar145,lp81d350c29ar146],[1,3881435836,62722039563,7498633215,335497361,1114778478,100,557389189,14439876841,21304010547,5358811890,557389189,23428511422,15929878007]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar137,lp81d350c29ar139,lp81d350c29ar144,lp81d350c29ar147],[2,7762871672,3537392321,31730033438,14439876841,557389589,670994722,2229556956,200,1114778378,39070628773,-18162129902,1114778378,557389989]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar143,lp81d350c29ar138,lp81d350c29ar139,lp81d350c29ar147,lp81d350c29ar148],[6,23288615016,78556845558,20671407658,24320391632,2012984166,6688670868,600,26305776429,48640780864,26305776429,-5845608842,70243275422,22961441295]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar139,lp81d350c29ar147,lp81d350c29ar150],[1,3881435836,13952524906,7908874830,3584659380,522370562,6976262653,335497361,1114778478,100,4871459955,5861484475,557389189]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar137,lp81d350c29ar138,lp81d350c29ar139,lp81d350c29ar147,lp81d350c29ar148],[2,7762871672,1865224754,14997266030,400,670994722,2229556956,200,8768592143,24320390432,8768592143,-18162129902,15307628330,7653813765]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar137,lp81d350c29ar139,lp81d350c29ar150],[1,3881435836,2229555956,2047390355,15307628330,6383855037,1114778178,335497361,1114778478,100,17584453425,-6851508995,557389189]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar138,lp81d350c29ar139,lp81d350c29ar151,lp81d350c29ar152,lp81d350c29ar153,lp81d350c29ar147],[41,159138869276,58159951687,249284010128,8316397973,45705917598,4100,22852956749,141765257466,353936518142,336472053837,2719496914,603882820003,798776900051]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar143,lp81d350c29ar138,lp81d350c29ar139,lp81d350c29ar152,lp81d350c29ar148,lp81d350c29ar154],[16,62102973376,388218171486,98597630426,21380501014,17836455648,1600,269558496551,303604255656,54840185511,-209895199108,2683978888,260640269527,488981465508]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar155,lp81d350c29ar137,lp81d350c29ar151,lp81d350c29ar150],[1,3881435836,9081064951,3417692154,12567024732,3643251439,3855381776,335497361,1114778478,100,1370301799,10732944430,1370301799,1927690988]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar143,lp81d350c29ar137,lp81d350c29ar139,lp81d350c29ar151,lp81d350c29ar156,lp81d350c29ar157],[8,31051486688,194502865125,25956072047,34032993673,8918227824,800,4459113512,50670235367,101131892461,45604447132,103866560354,7193206393,1341989444]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar141,lp81d350c29ar158,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar143,lp81d350c29ar137,lp81d350c29ar138,lp81d350c29ar159,lp81d350c29ar160],[2,7762871672,8995662144,13655277386,1341989044,2229556956,670994722,200,1114778378,25645559648,13311464392,1785773100,29000534858,10423055195]⟩,⟨[lp81d350c29ar129,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar161,lp81d350c29ar134,lp81d350c29ar162,lp81d350c29ar163],[3,11644307508,59442028143,6142171065,10753977340,1567111886,20928787759,1006492083,3344335734,600,1672167567,17584453225,16099416645]⟩]
private theorem lp81d350c29ak9:FQ.allOk 13 lp81d350c29ac9=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac10:List FQ.C:=[⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar102,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar166,lp81d350c29ar134,lp81d350c29ar167,lp81d350c29ar168,lp81d350c29ar159],[2,7762871672,8055460418,23262810565,6851508795,5916201079,9081065351,670994722,2229557156,200,1114778378,400,12316521060,14614379865]⟩,⟨[lp81d350c29ar164,lp81d350c29ar149,lp81d350c29ar31,lp81d350c29ar169,lp81d350c29ar131,lp81d350c29ar158,lp81d350c29ar170,lp81d350c29ar134,lp81d350c29ar171,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar174,lp81d350c29ar175,lp81d350c29ar176,lp81d350c29ar177],[2,54598236700,241451122799,6807928855,14997266430,113605433,5573892490,1114778378,7762871672,980884158,5843204352,70820994102,78851654214,20683272863,557389289]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar173,lp81d350c29ar175,lp81d350c29ar178,lp81d350c29ar10,lp81d350c29ar176,lp81d350c29ar179,lp81d350c29ar180,lp81d350c29ar181,lp81d350c29ar182],[2,7762871672,14997266430,2229556956,200,1114778378,29316221984,38858599769,55880344567,33824826909,15791012571,11145292819,14815955555,335497361,58632443568]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar175,lp81d350c29ar10,lp81d350c29ar176,lp81d350c29ar183,lp81d350c29ar184,lp81d350c29ar182],[6,23288615016,61057335457,44991799290,6688670868,600,3344335134,65342391188,185962252734,46948352388,199488067509,47373037713,33435878457,1006492083,110554939516]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar31,lp81d350c29ar169,lp81d350c29ar36,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar170,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar167,lp81d350c29ar168,lp81d350c29ar185,lp81d350c29ar173,lp81d350c29ar186],[1,3881435836,115117189113,28195977024,25814978253,11847722608,335497361,2229556956,1114778578,557389189,21465889060,20918935169,10732944430,-10732944430,36080268725]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar31,lp81d350c29ar187,lp81d350c29ar36,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar188,lp81d350c29ar134,lp81d350c29ar167,lp81d350c29ar185,lp81d350c29ar173,lp81d350c29ar189,lp81d350c29ar190,lp81d350c29ar191],[12,46577230032,60475706228,54427274566,86176601526,4025968332,13377342936,800,6688670268,285014753238,88080100053,-142507375419,98299973331,210311988921,129412530768]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar31,lp81d350c29ar36,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar170,lp81d350c29ar134,lp81d350c29ar167,lp81d350c29ar168,lp81d350c29ar192,lp81d350c29ar193,lp81d350c29ar194],[1,3881435836,14735800696,29253633673,4349089393,11847722608,335497361,2229556956,557389189,200,6183134473,10732944430,1114778578,14614379865]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar170,lp81d350c29ar135,lp81d350c29ar168,lp81d350c29ar173,lp81d350c29ar182,lp81d350c29ar189,lp81d350c29ar192,lp81d350c29ar193,lp81d350c29ar195],[5,19407179180,146102555082,23358765782,14134400293,1677486805,11147784780,2786945945,65064354988,2786945945,5573890890,21158633401,14134401293,5573892890,59453792971]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar36,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar196,lp81d350c29ar135,lp81d350c29ar167,lp81d350c29ar173,lp81d350c29ar189,lp81d350c29ar140,lp81d350c29ar197],[2,7762871672,20371981478,9828709414,16547693920,1299852666,16297119096,670994722,400,1114778378,14067563140,-7033781370,7216053745,2229557156,8148559748]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar31,lp81d350c29ar36,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar170,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar167,lp81d350c29ar168,lp81d350c29ar192,lp81d350c29ar194],[1,3881435836,14735800696,29253633673,4349089393,11847722608,335497361,2229556956,1114778578,557389189,200,6183134473,10732944430,14614379865]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar168,lp81d350c29ar173,lp81d350c29ar182,lp81d350c29ar189,lp81d350c29ar192,lp81d350c29ar198,lp81d350c29ar195],[4,15525743344,184727165472,29994532860,1341989444,4459113912,400,2229556756,97281564928,30498357342,60996713884,8446266545,56537601972,30498357342,53216794494]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar167,lp81d350c29ar189,lp81d350c29ar199,lp81d350c29ar200],[2,7762871672,20371981478,15817749660,7169318760,1044741124,13952525306,670994722,2229556956,200,400,4871459955,1114778378,11722968950]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar31,lp81d350c29ar36,lp81d350c29ar132,lp81d350c29ar141,lp81d350c29ar158,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar167,lp81d350c29ar168,lp81d350c29ar173,lp81d350c29ar189,lp81d350c29ar201],[2,7762871672,77357077662,99224999924,30442494964,45439761394,2229556956,670994722,200,1114778378,84623998900,10204509162,-42311999250,33674717155,44097772350]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar131,lp81d350c29ar158,lp81d350c29ar170,lp81d350c29ar135,lp81d350c29ar168,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar177],[2,7762871672,43729373397,14997266430,113605433,5573892490,1114778378,5693150477,14547783806,47658681674,5801103356,60330641148,20683272863,42947631987,557389289]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar203,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar179,lp81d350c29ar181],[2,7762871672,13662034658,29631911110,14997266430,2229556956,200,1114778378,29873611173,18693912365,59747221946,15791012571,48640782464,25403859185,335497361]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar203,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar183,lp81d350c29ar180,lp81d350c29ar204],[6,23288615016,116219802646,44991799290,6688670868,600,3344335134,89620833519,56081737095,179241665838,47373037713,159584382050,89873612213,76211577555,1006492083]⟩]
private theorem lp81d350c29ak10:FQ.allOk 14 lp81d350c29ac10=true:=by decide +kernel
@[reducible] private noncomputable def lp81d350c29ac11:List FQ.C:=[⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar155,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar182,lp81d350c29ar10,lp81d350c29ar205,lp81d350c29ar2,lp81d350c29ar206,lp81d350c29ar150,lp81d350c29ar207],[14,54340101704,112226662190,15606898692,1400,57794279348,-81279094618,58823368334,72735281300,387455107788,2348481527,104980865010,166311345934,65597727994,221074175994]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar182,lp81d350c29ar10,lp81d350c29ar183,lp81d350c29ar205,lp81d350c29ar208,lp81d350c29ar209],[30,116443075080,287288724218,224958996450,33443354340,3000,16721675670,-33602928480,97936763004,324541189056,895858673254,65597727994,5032460415,103361647596,473730377130]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar183,lp81d350c29ar205,lp81d350c29ar210,lp81d350c29ar211],[6,23288615016,373130253886,44991799290,6688670868,600,196027173564,185962252734,371924504268,47373037713,288039607670,121987418618,1006492083,192682838430,345105994740]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar173,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar205,lp81d350c29ar190,lp81d350c29ar212,lp81d350c29ar213,lp81d350c29ar214],[2,7762871672,43051805550,14997266430,2229556956,200,61987417578,123974834756,15791012571,55350729684,335497361,6952087038,65342391188,1114778378,121987418618]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar149,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar182,lp81d350c29ar10,lp81d350c29ar205,lp81d350c29ar209,lp81d350c29ar215,lp81d350c29ar216],[59,229004714324,593622530283,442419359685,65771930202,5900,32885962151,331534952222,241194668398,1627848566236,2273395743028,41924633017,2212768176389,64054921735,717895320241]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar167,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar10,lp81d350c29ar190,lp81d350c29ar217,lp81d350c29ar209,lp81d350c29ar218,lp81d350c29ar2],[1,3881435836,5955277796,1114778478,100,557389189,4390261650,-11557032947,4680951111,24320391232,19547892961,12114422136,9081065351,335497361,7498633215]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar183,lp81d350c29ar205,lp81d350c29ar219,lp81d350c29ar192],[6,23288615016,373130253886,44991799290,6688670868,600,196027173564,185962252734,371924504268,47373037713,288039607670,121987418618,1006492083,192682838430,345105994740]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar155,lp81d350c29ar167,lp81d350c29ar173,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar183,lp81d350c29ar205,lp81d350c29ar220,lp81d350c29ar221],[2,7762871672,47686530242,14997266430,2229556956,200,49692940392,106095828404,-53047914002,15791012571,57668092030,2317362346,335497361,50807718770,115035331580]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar141,lp81d350c29ar158,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar222,lp81d350c29ar2,lp81d350c29ar223,lp81d350c29ar224],[758,2942128363688,845002086324,121052622918,75800,422501005262,-1185621221662,3700454793920,12430576580756,3925934259701,18434856553856,1729174849842,5683963976970,133254376720,15242943190920]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar165,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar135,lp81d350c29ar168,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar202,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar10,lp81d350c29ar225],[6,23288615016,81945976724,44991799290,6688670868,600,3344335134,144046788420,44097773150,145702575414,20129840460,195533418868,67502879373,1875558972,2012984166]⟩,⟨[lp81d350c29ar164,lp81d350c29ar130,lp81d350c29ar8,lp81d350c29ar131,lp81d350c29ar141,lp81d350c29ar158,lp81d350c29ar134,lp81d350c29ar168,lp81d350c29ar173,lp81d350c29ar203,lp81d350c29ar182,lp81d350c29ar176,lp81d350c29ar54,lp81d350c29ar226,lp81d350c29ar73],[2,7762871672,138870430010,14997266430,2229557156,670994722,1114778378,115948466120,49909512582,94905489920,99819024764,11765044239,-67307683656,49238517860,400]⟩,⟨[lp81d350c29ar164,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar187,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar188,lp81d350c29ar134,lp81d350c29ar168,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar227,lp81d350c29ar228],[12,84413032033,119022336805,20554526185,35497206474,54486392106,4025968332,13377342936,800,6688670268,73899125560,36080268725,87686279190,-15525748952,-46577230032]⟩,⟨[lp81d350c29ar164,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar187,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar188,lp81d350c29ar134,lp81d350c29ar168,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar229,lp81d350c29ar230],[12,84413032033,119022336805,20554526185,35497206474,54486392106,4025968332,13377342936,800,6688670268,73899125560,36080268725,87686279190,-5608,15525743344]⟩,⟨[lp81d350c29ar164,lp81d350c29ar165,lp81d350c29ar8,lp81d350c29ar31,lp81d350c29ar131,lp81d350c29ar132,lp81d350c29ar133,lp81d350c29ar141,lp81d350c29ar142,lp81d350c29ar134,lp81d350c29ar171,lp81d350c29ar172,lp81d350c29ar173,lp81d350c29ar174,lp81d350c29ar231],[6,68878815304,32838869115,45268544760,17748603237,27243196053,2012984166,6688670868,600,3344335134,15525740540,7762870870,23288612610,20554526985,7762874476]⟩]
private theorem lp81d350c29ak11:FQ.allOk 14 lp81d350c29ac11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x267y2r7:EvenRules53 64 ⟨29360033351,21861400136,-24320391232,9081065351,10732944430,-19814009381,-11847722608,557389189,3881435836,30000000120,335497361,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn erz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 3 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp81d350c29ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 4 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp81d350c29ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lp81d350c29ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 lp81d350c29ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 8 ζ h.q.hc h.bi h.so h.pay.pos h.pay.pole.1 ut ay az d0x0 d1x1 d1x3 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 9 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 ut ay ez az d0x0 d1x3 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ya erz d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 11 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x2 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor ut ay ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp81d350c29ak9 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 uk yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 ur yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·exact False.elim (FQ.f6 lp81d350c29ak5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0)
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact False.elim (FQ.f9 lp81d350c29ak8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d3x0)
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp81d350c29ak0 0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 1 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.floor un yn cm lm high.eq high.w2 d0x0 d3x0 d5x1
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 2 ζ h.q.hc h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3 d5x0
       ·exact False.elim (FQ.f6 lp81d350c29ak5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lp81d350c29ak5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lp81d350c29ak5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn lm high.eq d0x0 d2x0 d3x0 d4x1 d4x3 d5x0
       ·exact False.elim (FQ.f6 lp81d350c29ak5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lp81d350c29ak5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lp81d350c29ak5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
      ·exact False.elim (FQ.f7 lp81d350c29ak6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1)
      ·exact False.elim (FQ.f7 lp81d350c29ak6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1)
    ·exact False.elim (FQ.f7 lp81d350c29ak6 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (25) with d3x0|d3x0
     ·rcases step53 k (37) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg ie la high.eq d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 5 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.pay.pos h.pay.pole.1 av yn hg la high.eq d2x0 d3x0 d4x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lp81d350c29ak1 0 d4x0 d5x0 d6x0)
        ·rcases step53 k (38) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un yn hg ie d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 7 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos un ay ie high.eq d1x0 d2x0 d3x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um ay hg high.eq d2x0 d4x0 d5x2
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un ut yn hg ie d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 10 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 ut yn ie high.eq d1x0 d2x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lp81d350c29ak1 1 ay d4x1 d5x0)
       ·rcases step53 r (52) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lp81d350c29ak8 1 h.q.hv.1 h.b0 h.so hg ie high.eq d2x0 d3x0 d4x1 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut hg d2x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg ie high.eq d2x0 d4x2
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lp81d350c29ak0 0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 13 ζ h.q.hc h.q.he.1 h.bi h.pay.floor un ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 lp81d350c29ak0 1 d4x0 d5x0)
       ·exact False.elim (FQ.f7 lp81d350c29ak6 2 h.q.hi high.eq d0x0 d1x0 d3x0 d4x1 d4x2 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak10 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x2 d5x3
       ·rcases step53 a (18) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (25) with d8x0|d8x0
          ·rcases step53 a (14) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (24) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 a (7) with d14x0|d14x0
                ·rcases step53 r (46) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d16x0|d16x0
                  ·rcases splitGap53 h.q.hp (by decide) (22) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d18x0|d18x0
                    ·exact False.elim (FQ.f9 lp81d350c29ak8 2 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d12x0 d18x0)
                    ·rcases step53 k (53) with d19x0|d19x0
                     ·exact False.elim (FQ.f7 lp81d350c29ak6 3 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x0 d4x1 d19x0)
                     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut ya high.eq high.w5 d1x0 d3x0 d5x3 d13x0 d17x0 d18x0 d19x0
                   ·exact False.elim (FQ.f9 lp81d350c29ak8 3 h.q.hi ay high.eq d1x0 d2x0 d3x0 d4x1 d12x0 d16x0 d17x0)
                  ·rcases step53 p (141) with d17x0|d17x0
                   ·rcases splitGap53 h.q.hp (by decide) (22) with d18x0|d18x0
                    ·exact False.elim (FQ.f8 lp81d350c29ak7 0 h.q.he.2 ya hg high.eq high.w5 d3x0 d4x1 d16x0 d18x0)
                    ·exact False.elim (FQ.f4 lp81d350c29ak3 0 h.q.hi d3x0 d4x1 d15x0 d18x0)
                   ·rcases splitGap53 h.q.hp (by decide) (22) with d18x0|d18x0
                    ·exact False.elim (FQ.f8 lp81d350c29ak7 0 h.q.he.2 ya hg high.eq high.w5 d3x0 d4x1 d16x0 d18x0)
                    ·exact False.elim (FQ.f4 lp81d350c29ak3 0 h.q.hi d3x0 d4x1 d15x0 d18x0)
                 ·exact False.elim (FQ.f5 lp81d350c29ak4 1 high.eq d1x0 d2x0 d12x0 d14x0 d15x0)
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d15x0|d15x0
                 ·exact False.elim (FQ.f2 lp81d350c29ak1 2 ay d14x0 d15x0)
                 ·rcases step53 e (0) with d16x0|d16x0
                  ·exact False.elim (FQ.f3 lp81d350c29ak2 0 h.q.hi d3x0 d4x1 d16x0)
                  ·rcases step53 i (0) with d17x0|d17x0
                   ·exact False.elim (FQ.f7 lp81d350c29ak6 4 high.eq high.w5 d1x0 d2x0 d12x0 d14x0 d16x0 d17x0)
                   ·exact False.elim (FQ.f3 lp81d350c29ak2 1 h.q.he.2 d3x0 d4x1 d17x0)
               ·exact False.elim (FQ.f4 lp81d350c29ak3 1 h.q.he.2 h.bi d3x0 d4x1 d13x0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 1 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d4x1 d5x3 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x1 d5x3 d10x0 d11x0
            ·rcases step53 r (50) with d11x0|d11x0
             ·exact False.elim (FQ.f8 lp81d350c29ak7 1 h.q.he.2 ya hg high.eq high.w5 d3x0 d4x1 d10x0 d11x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d1x0 d2x0 d3x0 d5x3 d8x0 d9x0 d10x0 d11x0
           ·rcases step53 k (54) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lp81d350c29ak7 2 h.q.he.2 high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d9x0 d10x0)
            ·rcases step53 p (74) with d11x0|d11x0
             ·rcases step53 a (15) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 4 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d5x3 d10x0 d11x0 d12x0
              ·exact False.elim (FQ.f7 lp81d350c29ak6 5 h.q.he.2 hg high.eq high.w5 d3x0 d4x1 d8x0 d12x0)
             ·rcases step53 b (0) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 5 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay hg high.eq high.w5 d3x0 d8x0 d9x0 d10x0 d11x0 d12x0
              ·exact False.elim (FQ.f4 lp81d350c29ak3 1 h.q.he.2 h.bi d3x0 d4x1 d12x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d4x1 d5x3 d7x0 d8x0
         ·rcases step53 w (93) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d2x0 d3x0 d4x1 d5x3 d7x0 d8x0
          ·exact False.elim (FQ.f7 lp81d350c29ak6 6 h.q.he.2 high.eq high.w5 d1x0 d3x0 d4x1 d6x0 d8x0)
        ·rcases step53 b (0) with d7x0|d7x0
         ·rcases step53 p (52) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 lp81d350c29ak2 0 h.q.hi d3x0 d4x1 d9x0)
           ·rcases step53 i (0) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lp81d350c29ak7 3 h.pay.floor high.eq high.w5 d1x0 d2x0 d6x0 d8x0 d9x0 d10x0)
            ·exact False.elim (FQ.f3 lp81d350c29ak2 1 h.q.he.2 d3x0 d4x1 d10x0)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 lp81d350c29ak2 0 h.q.hi d3x0 d4x1 d9x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 8 ζ h.q.hc h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d1x0 d2x0 d3x0 d6x0 d7x0 d8x0 d9x0
         ·exact False.elim (FQ.f4 lp81d350c29ak3 1 h.q.he.2 h.bi d3x0 d4x1 d7x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 9 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 9 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor yn ie high.eq d0x0 d1x0 d2x0 d3x0 d3x1 d3x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 11 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.pay.pos h.pay.pole.1 av yn ie lm high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 12 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.so h.pay.pos h.pay.pole.1 av yn ie lm high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp81d350c29ak11 13 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x267y2r7

section ProofsLocalPay71PriceProofE6463x177y0r3
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp368dacc9e9r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp368dacc9e9r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp368dacc9e9r2:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp368dacc9e9r3:FQ.R:=.le (.add (.k 61) (.k 1)) (.v 0)
private noncomputable def lp368dacc9e9r4:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 30))
private noncomputable def lp368dacc9e9r5:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp368dacc9e9r6:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lp368dacc9e9r7:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp368dacc9e9r8:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lp368dacc9e9r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp368dacc9e9r10:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 1)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp368dacc9e9r11:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp368dacc9e9r12:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp368dacc9e9r13:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp368dacc9e9r14:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp368dacc9e9r15:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp368dacc9e9r16:FQ.R:=.le (.v 3) (.k 204)
private noncomputable def lp368dacc9e9r17:FQ.R:=.le (.mul (2) (.add (.k 101) (.k 1))) (.sub (.v 3) (.v 1))
private noncomputable def lp368dacc9e9r18:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def lp368dacc9e9r19:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def lp368dacc9e9r20:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def lp368dacc9e9r21:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp368dacc9e9r22:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp368dacc9e9r23:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 4) (.v 3)) (.v 0)))
private noncomputable def lp368dacc9e9r24:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lp368dacc9e9r25:FQ.R:=.le (.v 4) (.k 219)
private noncomputable def lp368dacc9e9r26:FQ.R:=.le (.v 2) (.k 50)
private noncomputable def lp368dacc9e9r27:FQ.R:=.le (.add (.k 198) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r28:FQ.R:=.le (.v 4) (.k 220)
private noncomputable def lp368dacc9e9r29:FQ.R:=.le (.v 2) (.k 61)
private noncomputable def lp368dacc9e9r30:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r31:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp368dacc9e9r32:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp368dacc9e9r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp368dacc9e9r34:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp368dacc9e9r35:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp368dacc9e9r36:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 3))) (.mul (2) (.v 4))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp368dacc9e9r37:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 3)) (.v 0)))
private noncomputable def lp368dacc9e9r38:FQ.R:=.le (.v 6) (.k 220)
private noncomputable def lp368dacc9e9r39:FQ.R:=.le (.add (.k 61) (.k 1)) (.v 2)
private noncomputable def lp368dacc9e9r40:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp368dacc9e9r41:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp368dacc9e9r42:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp368dacc9e9r43:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp368dacc9e9r44:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp368dacc9e9r45:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp368dacc9e9r46:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lp368dacc9e9r47:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp368dacc9e9r48:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (256) (.k 2))
private noncomputable def lp368dacc9e9r49:FQ.R:=.le (.v 7) (.k 204)
private noncomputable def lp368dacc9e9r50:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp368dacc9e9r51:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lp368dacc9e9r52:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lp368dacc9e9r53:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp368dacc9e9r54:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lp368dacc9e9r55:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp368dacc9e9r56:FQ.R:=.le (.mul (2) (.add (.k 24) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp368dacc9e9r57:FQ.R:=.le (.v 5) (.k 198)
private noncomputable def lp368dacc9e9r58:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp368dacc9e9r59:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lp368dacc9e9r60:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 4)) (.v 1)))
private noncomputable def lp368dacc9e9r61:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lp368dacc9e9r62:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp368dacc9e9r63:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r64:FQ.R:=.le (.v 6) (.k 218)
private noncomputable def lp368dacc9e9r65:FQ.R:=.le (.mul (2) (.add (.k 29) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp368dacc9e9r66:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 101))
private noncomputable def lp368dacc9e9r67:FQ.R:=.le (.mul (2) (.add (.k 33) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp368dacc9e9r68:FQ.R:=.le (.v 5) (.k 208)
private noncomputable def lp368dacc9e9r69:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r70:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp368dacc9e9r71:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp368dacc9e9r72:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lp368dacc9e9r73:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lp368dacc9e9r74:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 7)) (.v 8)) (.mul (2) (.v 0)))
private noncomputable def lp368dacc9e9r75:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp368dacc9e9r76:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def lp368dacc9e9r77:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 24))
private noncomputable def lp368dacc9e9r78:FQ.R:=.le (.mul (2) (.add (.k 98) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def lp368dacc9e9r79:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5)))
private noncomputable def lp368dacc9e9r80:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 0))) (.v 2)) (.v 4))) (.mul (15) (.v 4))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 2))) (.mul (20) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lp368dacc9e9r81:FQ.R:=.le (.v 8) (.k 418)
private noncomputable def lp368dacc9e9r82:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp368dacc9e9r83:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp368dacc9e9r84:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp368dacc9e9r85:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp368dacc9e9r86:FQ.R:=.le (.v 7) (.k 219)
private noncomputable def lp368dacc9e9r87:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 29))
private noncomputable def lp368dacc9e9r88:FQ.R:=.le (.mul (2) (.add (.k 101) (.k 1))) (.sub (.v 5) (.v 7))
private noncomputable def lp368dacc9e9r89:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lp368dacc9e9r90:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp368dacc9e9r91:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 2)))
private noncomputable def lp368dacc9e9r92:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 7)))
private noncomputable def lp368dacc9e9r93:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp368dacc9e9r94:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 5)) (.mul (4) (.v 2))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 7))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 7))))) (.mul (2) (.v 8))
private noncomputable def lp368dacc9e9r95:FQ.R:=.le (.mul (2) (.add (.k 104) (.k 1))) (.sub (.v 4) (.v 0))
private noncomputable def lp368dacc9e9r96:FQ.R:=.le (.v 8) (.k 314)
private noncomputable def lp368dacc9e9r97:FQ.R:=.le (.v 2) (.k 373)
private noncomputable def lp368dacc9e9r98:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (12177338636) (.sub (.v 0) (.v 1))) (.mul (10879225720) (.v 1))) (.mul (-10466844132) (.v 2))) (.mul (3784341456) (.v 3))) (.mul (4755444875) (.sub (.v 4) (.v 5)))) (.mul (-8329278540) (.v 6))) (.mul (-5073451004) (.sub (.v 7) (.v 5)))) (.mul (106376316) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1607116076) (.v 11))) (.mul (139567346) (.v 12))) (.mul (8380782967) (.v 10))) (.k 0)
private noncomputable def lp368dacc9e9r99:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp368dacc9e9r100:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp368dacc9e9r101:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp368dacc9e9r102:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp368dacc9e9r103:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp368dacc9e9r104:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp368dacc9e9r105:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp368dacc9e9r106:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp368dacc9e9r107:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp368dacc9e9r108:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp368dacc9e9r109:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp368dacc9e9r110:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp368dacc9e9r111:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp368dacc9e9r112:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp368dacc9e9r113:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp368dacc9e9r114:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp368dacc9e9r115:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lp368dacc9e9r116:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp368dacc9e9r117:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r118:FQ.R:=.le (.v 4) (.k 2)
private noncomputable def lp368dacc9e9r119:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp368dacc9e9r120:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def lp368dacc9e9r121:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp368dacc9e9r122:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp368dacc9e9r123:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp368dacc9e9r124:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp368dacc9e9r125:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp368dacc9e9r126:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp368dacc9e9r127:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp368dacc9e9r128:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp368dacc9e9r129:FQ.R:=.le (.k 256) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp368dacc9e9r130:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp368dacc9e9r131:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lp368dacc9e9r132:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (12177338636) (.sub (.v 0) (.v 1))) (.mul (10879225720) (.v 1))) (.mul (-10466844132) (.v 2))) (.mul (3784341456) (.v 3))) (.mul (4755444875) (.sub (.v 4) (.v 5)))) (.mul (-8329278540) (.v 6))) (.mul (-5073451004) (.sub (.v 7) (.v 5)))) (.mul (106376316) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1607116076) (.v 11))) (.mul (12832721950) (.v 6))) (.mul (139567346) (.v 12))) (.mul (8380782967) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp368dacc9e9r133:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp368dacc9e9r134:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def lp368dacc9e9r135:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp368dacc9e9r136:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp368dacc9e9r137:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp368dacc9e9r138:FQ.R:=.le (.sub (.v 13) (.k 256)) (.v 11)
private noncomputable def lp368dacc9e9r139:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp368dacc9e9r140:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp368dacc9e9r141:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.k 2))
private noncomputable def lp368dacc9e9r142:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 102))
private noncomputable def lp368dacc9e9r143:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 4)
private noncomputable def lp368dacc9e9r144:FQ.R:=.le (.mul (2) (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp368dacc9e9r145:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def lp368dacc9e9r146:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp368dacc9e9r147:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp368dacc9e9r148:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp368dacc9e9r149:FQ.R:=.le (.mul (256) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp368dacc9e9r150:FQ.R:=.eq (.v 13) (.k 256)
private noncomputable def lp368dacc9e9r151:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lp368dacc9e9r152:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp368dacc9e9r153:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp368dacc9e9r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp368dacc9e9r155:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp368dacc9e9r156:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp368dacc9e9r157:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp368dacc9e9r158:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp368dacc9e9r159:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp368dacc9e9r160:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp368dacc9e9r161:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp368dacc9e9r162:FQ.R:=.le (.v 8) (.k 43)
private noncomputable def lp368dacc9e9r163:FQ.R:=.le (.v 3) (.k 218)
private noncomputable def lp368dacc9e9r164:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 8)
private noncomputable def lp368dacc9e9r165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 98))
private noncomputable def lp368dacc9e9r166:FQ.R:=.le (.add (.k 218) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r167:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 99))
private noncomputable def lp368dacc9e9r168:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 8)
private noncomputable def lp368dacc9e9r169:FQ.R:=.le (.v 3) (.k 219)
private noncomputable def lp368dacc9e9r170:FQ.R:=.le (.mul (2) (.add (.k 99) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp368dacc9e9r171:FQ.R:=.le (.add (.k 418) (.k 1)) (.v 12)
private noncomputable def lp368dacc9e9r172:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 28))
private noncomputable def lp368dacc9e9r173:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r174:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 101))
private noncomputable def lp368dacc9e9r175:FQ.R:=.le (.mul (2) (.add (.k 28) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp368dacc9e9r176:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 103))
private noncomputable def lp368dacc9e9r177:FQ.R:=.le (.add (.k 220) (.k 1)) (.v 3)
private noncomputable def lp368dacc9e9r178:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 33))
private noncomputable def lp368dacc9e9r179:FQ.R:=.le (.mul (2) (.add (.k 103) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp368dacc9e9r180:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 104))
private noncomputable def lp368dacc9e9r181:FQ.R:=.le (.v 8) (.k 68)
private noncomputable def lp368dacc9e9r182:FQ.R:=.le (.mul (2) (.add (.k 33) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp368dacc9e9r183:FQ.R:=.le (.add (.k 208) (.k 1)) (.v 4)
private noncomputable def lp368dacc9e9r184:FQ.R:=.le (.v 12) (.k 324)
private noncomputable def lp368dacc9e9r185:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 8)
private noncomputable def lp368dacc9e9r186:FQ.R:=.le (.add (.k 324) (.k 1)) (.v 12)
private noncomputable def lp368dacc9e9r187:FQ.R:=.le (.mul (2) (.add (.k 104) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp368dacc9e9r188:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 35))
private noncomputable def lp368dacc9e9r189:FQ.R:=.le (.mul (2) (.add (.k 35) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp368dacc9e9r190:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 7)
private noncomputable def lp368dacc9e9r191:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 105))
private noncomputable def lp368dacc9e9r192:FQ.R:=.le (.v 12) (.k 314)
private noncomputable def lp368dacc9e9r193:FQ.R:=.le (.mul (2) (.add (.k 105) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp368dacc9e9r194:FQ.R:=.le (.v 7) (.k 373)
private noncomputable def lp368dacc9e9r195:FQ.R:=.le (.add (.k 314) (.k 1)) (.v 12)
private noncomputable def lp368dacc9e9r196:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp368dacc9e9r197:FQ.R:=.eq (.v 13) (.mul (2) (.k 256))
private noncomputable def lp368dacc9e9r198:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp368dacc9e9r199:FQ.R:=.eq (.v 13) (.mul (3) (.k 256))
private noncomputable def lp368dacc9e9r200:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp368dacc9e9r201:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
@[reducible] private noncomputable def lp368dacc9e9c0:List FQ.C:=[⟨[lp368dacc9e9r0,lp368dacc9e9r1],[1,1]⟩]
private theorem lp368dacc9e9k0:FQ.allOk 1 lp368dacc9e9c0=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c1:List FQ.C:=[⟨[lp368dacc9e9r2,lp368dacc9e9r3,lp368dacc9e9r4],[1,1,1]⟩]
private theorem lp368dacc9e9k1:FQ.allOk 2 lp368dacc9e9c1=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c2:List FQ.C:=[⟨[lp368dacc9e9r5,lp368dacc9e9r6,lp368dacc9e9r7,lp368dacc9e9r8],[3,1,1,2]⟩,⟨[lp368dacc9e9r9,lp368dacc9e9r10,lp368dacc9e9r11,lp368dacc9e9r7],[2,1,1,3]⟩]
private theorem lp368dacc9e9k2:FQ.allOk 3 lp368dacc9e9c2=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c3:List FQ.C:=[⟨[lp368dacc9e9r5,lp368dacc9e9r12,lp368dacc9e9r13,lp368dacc9e9r14,lp368dacc9e9r15],[3,2,1,1,2]⟩,⟨[lp368dacc9e9r9,lp368dacc9e9r10,lp368dacc9e9r11,lp368dacc9e9r16,lp368dacc9e9r17],[2,1,1,3,3]⟩]
private theorem lp368dacc9e9k3:FQ.allOk 4 lp368dacc9e9c3=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c4:List FQ.C:=[⟨[lp368dacc9e9r5,lp368dacc9e9r18,lp368dacc9e9r19,lp368dacc9e9r20,lp368dacc9e9r21],[1,2,2,1,1]⟩,⟨[lp368dacc9e9r22,lp368dacc9e9r23,lp368dacc9e9r24,lp368dacc9e9r25,lp368dacc9e9r26,lp368dacc9e9r27],[2,1,4,2,2,4]⟩,⟨[lp368dacc9e9r22,lp368dacc9e9r23,lp368dacc9e9r24,lp368dacc9e9r28,lp368dacc9e9r29,lp368dacc9e9r30],[2,1,4,2,2,4]⟩]
private theorem lp368dacc9e9k4:FQ.allOk 5 lp368dacc9e9c4=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c5:List FQ.C:=[⟨[lp368dacc9e9r5,lp368dacc9e9r31,lp368dacc9e9r32,lp368dacc9e9r33,lp368dacc9e9r34,lp368dacc9e9r35],[2,1,1,1,-3,1]⟩]
private theorem lp368dacc9e9k5:FQ.allOk 6 lp368dacc9e9c5=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c6:List FQ.C:=[⟨[lp368dacc9e9r22,lp368dacc9e9r36,lp368dacc9e9r37,lp368dacc9e9r24,lp368dacc9e9r38,lp368dacc9e9r39,lp368dacc9e9r40,lp368dacc9e9r41],[-2,4,9,12,18,2,8,20]⟩]
private theorem lp368dacc9e9k6:FQ.allOk 7 lp368dacc9e9c6=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c7:List FQ.C:=[⟨[lp368dacc9e9r9,lp368dacc9e9r42,lp368dacc9e9r43,lp368dacc9e9r44,lp368dacc9e9r45,lp368dacc9e9r46,lp368dacc9e9r47,lp368dacc9e9r48,lp368dacc9e9r49],[7,3,3,1,1,6,-3,1,5]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r50,lp368dacc9e9r51,lp368dacc9e9r52,lp368dacc9e9r53,lp368dacc9e9r54,lp368dacc9e9r55,lp368dacc9e9r56,lp368dacc9e9r57],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r58,lp368dacc9e9r59,lp368dacc9e9r60,lp368dacc9e9r61,lp368dacc9e9r62,lp368dacc9e9r55,lp368dacc9e9r63,lp368dacc9e9r64],[22,-2,4,9,12,10,10,2,18]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r50,lp368dacc9e9r51,lp368dacc9e9r52,lp368dacc9e9r53,lp368dacc9e9r54,lp368dacc9e9r55,lp368dacc9e9r65,lp368dacc9e9r66],[29,10,12,-10,2,5,5,10,18]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r50,lp368dacc9e9r51,lp368dacc9e9r52,lp368dacc9e9r53,lp368dacc9e9r54,lp368dacc9e9r55,lp368dacc9e9r67,lp368dacc9e9r68],[11,10,12,-10,2,5,5,10,18]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r58,lp368dacc9e9r59,lp368dacc9e9r60,lp368dacc9e9r61,lp368dacc9e9r62,lp368dacc9e9r55,lp368dacc9e9r69,lp368dacc9e9r38],[22,-2,4,9,12,10,10,2,18]⟩]
private theorem lp368dacc9e9k7:FQ.allOk 8 lp368dacc9e9c7=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c8:List FQ.C:=[⟨[lp368dacc9e9r9,lp368dacc9e9r70,lp368dacc9e9r71,lp368dacc9e9r72,lp368dacc9e9r73,lp368dacc9e9r74,lp368dacc9e9r75,lp368dacc9e9r76,lp368dacc9e9r77,lp368dacc9e9r78],[8,6,6,3,12,4,4,6,6,12]⟩,⟨[lp368dacc9e9r22,lp368dacc9e9r36,lp368dacc9e9r37,lp368dacc9e9r24,lp368dacc9e9r79,lp368dacc9e9r55,lp368dacc9e9r80,lp368dacc9e9r76,lp368dacc9e9r81,lp368dacc9e9r41],[-30,120,255,420,40,100,3,390,6,526]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r50,lp368dacc9e9r71,lp368dacc9e9r82,lp368dacc9e9r83,lp368dacc9e9r73,lp368dacc9e9r84,lp368dacc9e9r75,lp368dacc9e9r85,lp368dacc9e9r86],[22,2,-2,4,9,12,10,10,2,18]⟩,⟨[lp368dacc9e9r9,lp368dacc9e9r70,lp368dacc9e9r71,lp368dacc9e9r72,lp368dacc9e9r73,lp368dacc9e9r74,lp368dacc9e9r75,lp368dacc9e9r38,lp368dacc9e9r87,lp368dacc9e9r88],[8,6,6,3,12,4,4,6,6,12]⟩,⟨[lp368dacc9e9r5,lp368dacc9e9r89,lp368dacc9e9r90,lp368dacc9e9r91,lp368dacc9e9r92,lp368dacc9e9r93,lp368dacc9e9r94,lp368dacc9e9r95,lp368dacc9e9r96,lp368dacc9e9r97],[13,20,-10,20,1,21,1,30,2,70]⟩]
private theorem lp368dacc9e9k8:FQ.allOk 9 lp368dacc9e9c8=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c9:List FQ.C:=[⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r100,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r105,lp368dacc9e9r106,lp368dacc9e9r107,lp368dacc9e9r108,lp368dacc9e9r109],[4,6428464304,8506748622,26450914120,4771436082,421015582,558269384,421013988,797,425504467,33317114160,425504467,-14295334660,34374142396]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r100,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r106,lp368dacc9e9r111,lp368dacc9e9r108,lp368dacc9e9r55],[1,1607116076,2339439389,6612728530,1298112916,139567346,8593535599,105253497,106376316,8329278540,210507791,-3573833665,318006129]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r43,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r112,lp368dacc9e9r106,lp368dacc9e9r111,lp368dacc9e9r113,lp368dacc9e9r114,lp368dacc9e9r115],[1,1607116076,22013108303,1298112916,139567346,8593535599,105253497,106376316,3573833665,10562341613,1294491940,106376316,6999756157,5806896738]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r100,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r106,lp368dacc9e9r108,lp368dacc9e9r113,lp368dacc9e9r116],[2,3214232152,4572503259,13438208098,2279341725,316884107,279134692,17187071198,210506994,212752632,16552179967,-7147667330,212752632,106377113]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r107,lp368dacc9e9r108,lp368dacc9e9r117,lp368dacc9e9r118,lp368dacc9e9r116],[1,1607116076,2524639447,1318598117,2616711033,139567346,8593535599,105253497,106376316,901283045,2243987339,794906729,5817821004,8329278540]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r112,lp368dacc9e9r107,lp368dacc9e9r108,lp368dacc9e9r119,lp368dacc9e9r120],[1,1607116076,10885103198,763721518,534391398,139567346,8593535599,105253497,3627309133,8329278540,3627309133,-2715558660,3520932817,7471003535]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r121,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r122,lp368dacc9e9r108,lp368dacc9e9r117,lp368dacc9e9r123],[5,8035580380,41646392700,8693956807,17256094504,10907014211,17397578791,697836730,42967677995,526267485,7903774073,23777224375,7903774073,8435655653]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r121,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r100,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r106,lp368dacc9e9r108,lp368dacc9e9r123],[1,1607116076,425504467,2339439389,6612728530,980106787,318006129,139567346,8593535599,105253497,7903774073,-3148329198,106376316]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r43,lp368dacc9e9r100,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r106,lp368dacc9e9r107,lp368dacc9e9r108,lp368dacc9e9r117,lp368dacc9e9r124,lp368dacc9e9r119],[134,215353554184,793471025652,173947130744,11458322488,1151533770266,14103968598,57524920023,1098014069670,103842218707,-315910418900,336065373724,3621850938,43270493679]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r121,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r122,lp368dacc9e9r106,lp368dacc9e9r117,lp368dacc9e9r123],[5,8035580380,17869168325,13449401682,26766984254,1396124461,7886689041,697836730,42967677995,526267485,3148329198,23777224375,3148329198,3680210778]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r121,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r112,lp368dacc9e9r106,lp368dacc9e9r108,lp368dacc9e9r117,lp368dacc9e9r125],[1,1607116076,39712748,9819656586,202814041,1500926957,8593535599,105253497,106376316,1598501964,6342145463,1204646332,4778480794,69783673]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r126,lp368dacc9e9r43,lp368dacc9e9r127,lp368dacc9e9r100,lp368dacc9e9r101,lp368dacc9e9r110,lp368dacc9e9r128,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r106,lp368dacc9e9r107,lp368dacc9e9r129],[1,1607116076,697837527,12441380495,3595574429,913724727,384388189,8593535599,139567346,105253497,106376316,8887548721,245943662,2066051923]⟩,⟨[lp368dacc9e9r98,lp368dacc9e9r99,lp368dacc9e9r121,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r130,lp368dacc9e9r131],[6,9642696456,49975671240,4109728910,8061274888,9926907424,17715584920,837404076,51561213594,631520982,638257896,15807548146,14266334625]⟩]
private theorem lp368dacc9e9k9:FQ.allOk 13 lp368dacc9e9c9=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c10:List FQ.C:=[⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r133,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r134,lp368dacc9e9r135,lp368dacc9e9r136],[1,1607116076,1605282190,6217707396,1574164599,594057812,1892170728,139567346,8593535599,105253497,106376316,200,2898161220,3181280276]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r103,lp368dacc9e9r137,lp368dacc9e9r104,lp368dacc9e9r138,lp368dacc9e9r134,lp368dacc9e9r139,lp368dacc9e9r140,lp368dacc9e9r141,lp368dacc9e9r142,lp368dacc9e9r143],[3,10669729796,11602546064,5538246284,418702038,51876974085,25780606797,319128948,4821348228,14779987356,4979319264,-4979319264,4841053364,18489649494,18094558127]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r138,lp368dacc9e9r140,lp368dacc9e9r141,lp368dacc9e9r144,lp368dacc9e9r145],[1,8477298331,4123104314,272134964,1386631858,2684744774,139567346,8593535599,105253497,803558138,1607116076,803558138,792574046,3973854921,697181822]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r138,lp368dacc9e9r134,lp368dacc9e9r141,lp368dacc9e9r144,lp368dacc9e9r146],[3,21414104303,9958638528,4030637444,4963453712,8857792460,418702038,25780606797,315760491,4821348228,4821348828,3181280276,7903774073,319128948]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r135,lp368dacc9e9r147,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r109,lp368dacc9e9r151],[1,1607116076,710618385,4918449678,1298112916,1500926957,106376316,10466844132,2974328463,9727198435,1500926957,4683517648,13560790646,6081323371,139567346]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r105,lp368dacc9e9r135,lp368dacc9e9r140,lp368dacc9e9r152,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r153,lp368dacc9e9r154],[15,24106741140,85831694405,19471693740,128903033985,1578802455,1136234223,459410517,4686150472,73792462145,38079127877,49317662820,147584921290,62865500678,1046755095]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r147,lp368dacc9e9r140,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r156,lp368dacc9e9r11,lp368dacc9e9r157],[18,28928089368,43227385975,23366032488,154683640782,1894562946,1914773688,73127838273,234806631120,59181195384,177101905548,34648525031,1256106114,248173841687,27984177441]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r158,lp368dacc9e9r159,lp368dacc9e9r160],[9,14464044684,58177612124,11683016244,77341820391,947281473,957386844,44275477287,29590597692,88550952774,53888181652,87523001707,23529217260,60566777133,628053057]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r162],[27,43392134052,52653105917,35049048732,232025461173,2841844419,2872160532,-13429244685,73127838273,88771793076,265652858322,64160760592,384448735576,1884159171,2540186493]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r163,lp368dacc9e9r164],[44,70713107344,57116968304,378115566356,4631153868,4680557904,-33585385246,142572672408,197318250189,503119910340,120159196792,642109970840,3070481612,105306211834,7561127030]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r165,lp368dacc9e9r166],[15,24106741140,85704572438,19471693740,128903033985,1578802455,1595644740,-8871906210,21181754634,66983203116,15259234999,193196998879,1046755095,22267251621,98635325640]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r150,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r167,lp368dacc9e9r168,lp368dacc9e9r166],[7,11249812532,10494279473,9086790412,60154749193,736774479,744634212,-19399457897,12936665829,12947746122,83037623144,488485711,37858007088,15259234999,46029818632]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r169,lp368dacc9e9r170,lp368dacc9e9r171,lp368dacc9e9r7],[9,14464044684,77341820391,947281473,957386844,957386844,45328395734,90969153239,183228354824,58522965473,152724562661,147879233374,44381114261,1256106114,11683016244]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r172,lp368dacc9e9r173],[3,4821348228,21924250021,3894338748,25780606797,315760491,2793268017,699757827,3741523113,16365607506,4206445232,39793998008,209351019,2474139069,19727065128]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r122,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r150,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r174,lp368dacc9e9r175,lp368dacc9e9r173],[7,11249812532,10494279473,9086790412,60154749193,736774479,14514600787,-19399457897,12936665829,12947746122,83037623144,488485711,37858007088,15259234999,46029818632]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r176,lp368dacc9e9r177],[15,24106741140,85704572438,19471693740,128903033985,1578802455,1595644740,-8871906210,21181754634,66983203116,15259234999,193196998879,1046755095,22267251621,98635325640]⟩]
private theorem lp368dacc9e9k10:FQ.allOk 14 lp368dacc9e9c10=true:=by decide +kernel
@[reducible] private noncomputable def lp368dacc9e9c11:List FQ.C:=[⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r178,lp368dacc9e9r179],[3,4821348228,84395060284,3894338748,25780606797,315760491,41227948710,39134438520,9863532564,78268876440,26088042581,61675595357,209351019,40908819762,73127838273]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r140,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r180,lp368dacc9e9r181,lp368dacc9e9r182,lp368dacc9e9r183],[1,1607116076,10739658374,1298112916,8593535599,105253497,13044812840,3287844188,26089625480,11862517592,69783673,1712096490,13742649570,106376316,26088042581]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r121,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r150,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r180,lp368dacc9e9r177,lp368dacc9e9r184],[20,32142321520,81527157974,25962258320,171870711980,2105069940,2127526320,-34823417630,42038865122,98508621228,283238770540,3695094395,107869980618,223490604920,4598841870]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r134,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r11,lp368dacc9e9r180,lp368dacc9e9r185,lp368dacc9e9r177,lp368dacc9e9r186],[7,11249812532,4492883595,9086790412,60154749193,736774479,744634212,14965723078,-36147539417,14332339289,73267908924,60188782448,36892173629,26490390192,976971422]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r187,lp368dacc9e9r188],[3,4821348228,84395060284,3894338748,25780606797,315760491,41227948710,39134438520,9863532564,78268876440,26088042581,61675595357,209351019,73127838273,40908819762]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r110,lp368dacc9e9r128,lp368dacc9e9r103,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r189,lp368dacc9e9r190,lp368dacc9e9r191,lp368dacc9e9r7],[19,30535205444,163277176381,2651779574,1999816443,2651779574,52430059132,46558362128,215023791876,56493014185,255363052693,2021150004,64682663606,23598280073,24664145404]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r128,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r192,lp368dacc9e9r193],[287,461242313812,372558406892,2466344716913,64203769817,30207753639,30530002692,94733772509,643579580263,799868078204,2763785808670,1042938492001,4046922757885,24147941515,484964286990]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r122,lp368dacc9e9r134,lp368dacc9e9r140,lp368dacc9e9r149,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r161,lp368dacc9e9r189,lp368dacc9e9r194],[1,1607116076,11881056034,1298112916,8593535599,105253497,10633296521,22662266702,-11331133251,3287844188,570698830,12433216422,69783673,10739672837,24375946091]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r189,lp368dacc9e9r195,lp368dacc9e9r190,lp368dacc9e9r191],[19,30535205444,24664145404,163277176381,1999816443,58724136642,35951243832,234896542768,43457697265,242327735773,2021150004,2651779574,125322626470,72640606279]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r155,lp368dacc9e9r11,lp368dacc9e9r195,lp368dacc9e9r193],[15,24106741140,128407539634,19471693740,128903033985,1578802455,1595644740,1595644740,26254248432,28382560920,108208280208,48245197997,205247859977,2093510190,24675445977]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r99,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r100,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r105,lp368dacc9e9r135,lp368dacc9e9r147,lp368dacc9e9r140,lp368dacc9e9r148,lp368dacc9e9r149,lp368dacc9e9r150,lp368dacc9e9r196],[1,1607116076,5595475495,1987535412,1298112916,8593535599,105253497,106376316,10466844132,2974328463,9727198435,1500926957,4683517648,13560790646,139567346]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r147,lp368dacc9e9r139,lp368dacc9e9r140,lp368dacc9e9r152,lp368dacc9e9r197,lp368dacc9e9r198],[3,17666318789,7409765646,3056609877,4402075743,418702038,25780606797,315760491,319128948,2881552118,1274436441,7370219913,2173620915,-1607117474,-4821348228]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r147,lp368dacc9e9r139,lp368dacc9e9r140,lp368dacc9e9r152,lp368dacc9e9r199,lp368dacc9e9r200],[3,17666318789,7409765646,3056609877,4402075743,418702038,25780606797,315760491,319128948,2881552118,1274436441,7370219913,2173620915,-1398,1607116076]⟩,⟨[lp368dacc9e9r132,lp368dacc9e9r126,lp368dacc9e9r9,lp368dacc9e9r43,lp368dacc9e9r31,lp368dacc9e9r101,lp368dacc9e9r102,lp368dacc9e9r110,lp368dacc9e9r103,lp368dacc9e9r104,lp368dacc9e9r138,lp368dacc9e9r147,lp368dacc9e9r140,lp368dacc9e9r152,lp368dacc9e9r201],[3,15117445907,9958638528,10195491528,1782173436,5676512184,418702038,25780606797,315760491,319128948,3214230754,1607115677,4821347031,4722493797,1607117474]⟩]
private theorem lp368dacc9e9k11:FQ.allOk 14 lp368dacc9e9c11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x177y0r3:EvenRules53 256 ⟨12177338636,10879225720,-10466844132,3784341456,4755444875,-8329278540,-5073451004,106376316,1607116076,12832721950,139567346,8380782967,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un yn erz kz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 3 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 lp368dacc9e9k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 lp368dacc9e9k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 r (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 lp368dacc9e9k4 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay az d0x0 d1x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 5 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ya erz d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 h.pay.floor un ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp368dacc9e9k9 12 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg ie hw
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitMultiple53 hb0 (by decide) (2) with d0x0|d0x0
  ·rcases splitGap53 h.q.hp (by decide) (102) with d1x0|d1x0
   ·rcases step53 r (204) with d2x0|d2x0
    ·exact False.elim (FQ.f8 lp368dacc9e9k7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d2x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 1 ζ h.q.hv.1 h.b0 h.so h.pay.pos un ut yn cm hg la high.eq d0x0 d1x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay cm high.eq d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un cm hg d0x0 d1x0 d2x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ay ie high.eq high.w2 d0x0 d1x0 d2x1 d2x3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 lp368dacc9e9k0 0 d2x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x1 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x1 d3x0 d4x1 d4x2 d4x3
      ·rcases splitGap53 h.q.hp (by decide) (104) with d5x0|d5x0
       ·rcases step53 a (68) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (33) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (103) with d8x0|d8x0
          ·rcases step53 k (220) with d9x0|d9x0
           ·rcases step53 a (61) with d10x0|d10x0
            ·rcases step53 r (204) with d11x0|d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (29) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (101) with d13x0|d13x0
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (28) with d14x0|d14x0
                ·rcases step53 k (219) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (99) with d16x0|d16x0
                  ·rcases step53 a (50) with d17x0|d17x0
                   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (24) with d18x0|d18x0
                    ·rcases splitGap53 h.q.hp (by decide) (98) with d19x0|d19x0
                     ·rcases step53 k (218) with d20x0|d20x0
                      ·rcases step53 a (43) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x3 d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 9 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x3 d20x0 d21x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d19x0 d20x0
                     ·exact False.elim (FQ.f9 lp368dacc9e9k8 0 h.q.hi ay high.eq d0x0 d1x0 d2x1 d3x0 d15x0 d18x0 d19x0)
                    ·rcases step53 r (198) with d19x0|d19x0
                     ·exact False.elim (FQ.f8 lp368dacc9e9k7 1 h.q.he.2 ya hg high.eq high.w5 d2x1 d3x0 d18x0 d19x0)
                     ·exact False.elim (FQ.f5 lp368dacc9e9k4 1 high.eq d0x0 d1x0 d15x0 d17x0 d19x0)
                   ·rcases step53 k (218) with d18x0|d18x0
                    ·exact False.elim (FQ.f8 lp368dacc9e9k7 2 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d17x0 d18x0)
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 11 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d3x0 d4x3 d16x0 d17x0 d18x0
                  ·rcases step53 p (418) with d17x0|d17x0
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·rcases step53 i (0) with d19x0|d19x0
                     ·exact False.elim (FQ.f9 lp368dacc9e9k8 1 high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d4x3 d15x0 d17x0 d19x0)
                     ·exact False.elim (FQ.f3 lp368dacc9e9k2 0 h.q.he.2 d2x1 d3x0 d19x0)
                    ·exact False.elim (FQ.f4 lp368dacc9e9k3 0 h.q.he.2 h.bi d2x1 d3x0 d18x0)
                   ·rcases step53 b (0) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 12 ζ h.q.hc h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d15x0 d16x0 d17x0 d18x0
                    ·exact False.elim (FQ.f4 lp368dacc9e9k3 0 h.q.he.2 h.bi d2x1 d3x0 d18x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d14x0 d15x0
                ·rcases step53 k (219) with d15x0|d15x0
                 ·exact False.elim (FQ.f9 lp368dacc9e9k8 2 h.q.he.2 ya high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d14x0 d15x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d3x0 d4x3 d13x0 d14x0 d15x0
               ·exact False.elim (FQ.f9 lp368dacc9e9k8 3 h.q.hi ay high.eq d0x0 d1x0 d2x1 d3x0 d9x0 d12x0 d13x0)
              ·rcases step53 p (391) with d13x0|d13x0
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·exact False.elim (FQ.f8 lp368dacc9e9k7 3 h.q.he.2 ya hg high.eq high.w5 d2x1 d3x0 d12x0 d14x0)
                ·exact False.elim (FQ.f4 lp368dacc9e9k3 1 h.q.hi d2x1 d3x0 d11x0 d14x0)
               ·rcases splitGap53 h.q.hp (by decide) (101) with d14x0|d14x0
                ·exact False.elim (FQ.f8 lp368dacc9e9k7 3 h.q.he.2 ya hg high.eq high.w5 d2x1 d3x0 d12x0 d14x0)
                ·exact False.elim (FQ.f4 lp368dacc9e9k3 1 h.q.hi d2x1 d3x0 d11x0 d14x0)
             ·exact False.elim (FQ.f5 lp368dacc9e9k4 2 high.eq d0x0 d1x0 d9x0 d10x0 d11x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (30) with d11x0|d11x0
             ·exact False.elim (FQ.f2 lp368dacc9e9k1 0 ay d10x0 d11x0)
             ·rcases step53 e (0) with d12x0|d12x0
              ·exact False.elim (FQ.f3 lp368dacc9e9k2 1 h.q.hi d2x1 d3x0 d12x0)
              ·rcases step53 b (0) with d13x0|d13x0
               ·rcases step53 i (0) with d14x0|d14x0
                ·exact False.elim (FQ.f7 lp368dacc9e9k6 0 high.eq high.w5 d0x0 d1x0 d9x0 d10x0 d12x0 d14x0)
                ·exact False.elim (FQ.f3 lp368dacc9e9k2 0 h.q.he.2 d2x1 d3x0 d14x0)
               ·exact False.elim (FQ.f4 lp368dacc9e9k3 0 h.q.he.2 h.bi d2x1 d3x0 d13x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k10 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x1 d3x0 d4x3 d8x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x1 d3x0 d4x3 d7x0 d8x0
         ·rcases step53 r (208) with d8x0|d8x0
          ·exact False.elim (FQ.f8 lp368dacc9e9k7 4 h.q.he.2 ya hg high.eq high.w5 d2x1 d3x0 d7x0 d8x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 1 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d3x0 d4x3 d5x0 d6x0 d7x0 d8x0
        ·rcases step53 k (220) with d7x0|d7x0
         ·exact False.elim (FQ.f8 lp368dacc9e9k7 5 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d6x0 d7x0)
         ·rcases step53 p (324) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 2 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d3x0 d4x3 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay hg high.eq high.w5 d3x0 d5x0 d6x0 d7x0 d8x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (35) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x1 d3x0 d4x3 d5x0 d6x0
        ·rcases step53 p (314) with d7x0|d7x0
         ·rcases step53 w (373) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lp368dacc9e9k8 4 h.q.he.2 hg high.eq d0x0 d2x1 d3x0 d4x3 d5x0 d7x0 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 5 ζ h.q.hc h.pay.pole.1 h.pay.floor un high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d6x0 d8x0 d9x0 d10x0
            ·exact False.elim (FQ.f4 lp368dacc9e9k3 0 h.q.he.2 h.bi d2x1 d3x0 d10x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 6 ζ h.q.hc h.bi h.pay.pole.1 h.pay.floor un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d7x0 d9x0
         ·rcases step53 w (373) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x1 d3x0 d4x3 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (105) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 8 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x1 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x1 d3x0 d7x0 d9x0
     ·exact False.elim (FQ.f6 lp368dacc9e9k5 0 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay ie lm high.eq high.w5 d0x0 d1x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay ie lm high.eq high.w5 d0x0 d1x0 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 11 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 12 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp368dacc9e9k11 13 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x177y0r3

section ProofsLocalPay71PriceProofE6463x268p0r0
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpe1d8f32c2ar0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpe1d8f32c2ar1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpe1d8f32c2ar2:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpe1d8f32c2ar3:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpe1d8f32c2ar4:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpe1d8f32c2ar5:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpe1d8f32c2ar6:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpe1d8f32c2ar7:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpe1d8f32c2ar8:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpe1d8f32c2ar9:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpe1d8f32c2ar10:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpe1d8f32c2ar11:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpe1d8f32c2ar12:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpe1d8f32c2ar13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpe1d8f32c2ar14:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lpe1d8f32c2ar15:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 2))
private noncomputable def lpe1d8f32c2ar16:FQ.R:=.le (.v 3) (.k 46)
private noncomputable def lpe1d8f32c2ar17:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def lpe1d8f32c2ar18:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def lpe1d8f32c2ar19:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def lpe1d8f32c2ar20:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lpe1d8f32c2ar21:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpe1d8f32c2ar22:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpe1d8f32c2ar23:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpe1d8f32c2ar24:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 4)
private noncomputable def lpe1d8f32c2ar25:FQ.R:=.le (.v 3) (.k 37)
private noncomputable def lpe1d8f32c2ar26:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 3))) (.mul (2) (.v 0))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpe1d8f32c2ar27:FQ.R:=.eq (.v 2) (.k 64)
private noncomputable def lpe1d8f32c2ar28:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lpe1d8f32c2ar29:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lpe1d8f32c2ar30:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 1)
private noncomputable def lpe1d8f32c2ar31:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def lpe1d8f32c2ar32:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpe1d8f32c2ar33:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpe1d8f32c2ar34:FQ.R:=.le (.v 5) (.k 42)
private noncomputable def lpe1d8f32c2ar35:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpe1d8f32c2ar36:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpe1d8f32c2ar37:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpe1d8f32c2ar38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 2))) (.v 0))
private noncomputable def lpe1d8f32c2ar39:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpe1d8f32c2ar40:FQ.R:=.eq (.v 5) (.mul (2) (.k 64))
private noncomputable def lpe1d8f32c2ar41:FQ.R:=.eq (.v 5) (.mul (3) (.k 64))
private noncomputable def lpe1d8f32c2ar42:FQ.R:=.le (.mul (4) (.k 64)) (.v 5)
private noncomputable def lpe1d8f32c2ar43:FQ.R:=.le (.k 64) (.v 2)
private noncomputable def lpe1d8f32c2ar44:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpe1d8f32c2ar45:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lpe1d8f32c2ar46:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lpe1d8f32c2ar47:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 21))
private noncomputable def lpe1d8f32c2ar48:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lpe1d8f32c2ar49:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpe1d8f32c2ar50:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpe1d8f32c2ar51:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpe1d8f32c2ar52:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpe1d8f32c2ar53:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpe1d8f32c2ar54:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpe1d8f32c2ar55:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpe1d8f32c2ar56:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lpe1d8f32c2ar57:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpe1d8f32c2ar58:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpe1d8f32c2ar59:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 5)) (.v 3)) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpe1d8f32c2ar60:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lpe1d8f32c2ar61:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpe1d8f32c2ar62:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lpe1d8f32c2ar63:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpe1d8f32c2ar64:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpe1d8f32c2ar65:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 23))
private noncomputable def lpe1d8f32c2ar66:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpe1d8f32c2ar67:FQ.R:=.eq (.v 1) (.k 64)
private noncomputable def lpe1d8f32c2ar68:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 5) (.v 2)) (.v 0)))
private noncomputable def lpe1d8f32c2ar69:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lpe1d8f32c2ar70:FQ.R:=.le (.mul (2) (.add (.k 23) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lpe1d8f32c2ar71:FQ.R:=.le (.v 5) (.k 54)
private noncomputable def lpe1d8f32c2ar72:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lpe1d8f32c2ar73:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def lpe1d8f32c2ar74:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (64) (.k 2))
private noncomputable def lpe1d8f32c2ar75:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpe1d8f32c2ar76:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpe1d8f32c2ar77:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpe1d8f32c2ar78:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def lpe1d8f32c2ar79:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpe1d8f32c2ar80:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 21))
private noncomputable def lpe1d8f32c2ar81:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 2))
private noncomputable def lpe1d8f32c2ar82:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def lpe1d8f32c2ar83:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lpe1d8f32c2ar84:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lpe1d8f32c2ar85:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 25))
private noncomputable def lpe1d8f32c2ar86:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpe1d8f32c2ar87:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (64) (.k 1))
private noncomputable def lpe1d8f32c2ar88:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpe1d8f32c2ar89:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def lpe1d8f32c2ar90:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lpe1d8f32c2ar91:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (64) (.k 2))
private noncomputable def lpe1d8f32c2ar92:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lpe1d8f32c2ar93:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lpe1d8f32c2ar94:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 2)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 0) (.v 4))) (.v 5))
private noncomputable def lpe1d8f32c2ar95:FQ.R:=.le (.mul (5) (.v 6)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 2))) (.mul (2) (.v 5))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpe1d8f32c2ar96:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def lpe1d8f32c2ar97:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 2)) (.v 6)))
private noncomputable def lpe1d8f32c2ar98:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpe1d8f32c2ar99:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 8)) (.mul (2) (.v 4)))
private noncomputable def lpe1d8f32c2ar100:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpe1d8f32c2ar101:FQ.R:=.le (.v 7) (.k 53)
private noncomputable def lpe1d8f32c2ar102:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 2)) (.mul (4) (.v 4))) (.mul (2) (.v 0))) (.mul (5) (.v 5))) (.k 2))
private noncomputable def lpe1d8f32c2ar103:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 1))) (.v 3)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 5))) (.k 21)) (.mul (15) (.v 3))) (.mul (20) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 5))))) (.mul (2) (.v 8))
private noncomputable def lpe1d8f32c2ar104:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpe1d8f32c2ar105:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 22))
private noncomputable def lpe1d8f32c2ar106:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 7)
private noncomputable def lpe1d8f32c2ar107:FQ.R:=.le (.v 8) (.k 156)
private noncomputable def lpe1d8f32c2ar108:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (18650683194) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (8072458030) (.v 3))) (.mul (8290186445) (.sub (.v 4) (.v 5)))) (.mul (-16362644074) (.v 6))) (.mul (-9687214806) (.sub (.v 7) (.v 5)))) (.mul (698514281) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3011785538) (.v 11))) (.mul (209426907) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lpe1d8f32c2ar109:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpe1d8f32c2ar110:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpe1d8f32c2ar111:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpe1d8f32c2ar112:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpe1d8f32c2ar113:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lpe1d8f32c2ar114:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lpe1d8f32c2ar115:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpe1d8f32c2ar116:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpe1d8f32c2ar117:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lpe1d8f32c2ar118:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpe1d8f32c2ar119:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpe1d8f32c2ar120:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpe1d8f32c2ar121:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpe1d8f32c2ar122:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpe1d8f32c2ar123:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpe1d8f32c2ar124:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpe1d8f32c2ar125:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lpe1d8f32c2ar126:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpe1d8f32c2ar127:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lpe1d8f32c2ar128:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe1d8f32c2ar129:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lpe1d8f32c2ar130:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpe1d8f32c2ar131:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar132:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lpe1d8f32c2ar133:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lpe1d8f32c2ar134:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lpe1d8f32c2ar135:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def lpe1d8f32c2ar136:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lpe1d8f32c2ar137:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lpe1d8f32c2ar138:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar139:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpe1d8f32c2ar140:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lpe1d8f32c2ar141:FQ.R:=.le (.k 64) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe1d8f32c2ar142:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpe1d8f32c2ar143:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpe1d8f32c2ar144:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def lpe1d8f32c2ar145:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (18650683194) (.v 1))) (.mul (-19999997000) (.v 2))) (.mul (8072458030) (.v 3))) (.mul (8290186445) (.sub (.v 4) (.v 5)))) (.mul (-16362644074) (.v 6))) (.mul (-9687214806) (.sub (.v 7) (.v 5)))) (.mul (698514281) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (3011785538) (.v 11))) (.mul (16362644194) (.v 6))) (.mul (209426907) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lpe1d8f32c2ar146:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpe1d8f32c2ar147:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def lpe1d8f32c2ar148:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpe1d8f32c2ar149:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpe1d8f32c2ar150:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpe1d8f32c2ar151:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lpe1d8f32c2ar152:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lpe1d8f32c2ar153:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpe1d8f32c2ar154:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpe1d8f32c2ar155:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lpe1d8f32c2ar156:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar157:FQ.R:=.le (.sub (.v 13) (.k 64)) (.v 11)
private noncomputable def lpe1d8f32c2ar158:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lpe1d8f32c2ar159:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lpe1d8f32c2ar160:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpe1d8f32c2ar161:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lpe1d8f32c2ar162:FQ.R:=.le (.mul (64) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe1d8f32c2ar163:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lpe1d8f32c2ar164:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lpe1d8f32c2ar165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lpe1d8f32c2ar166:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lpe1d8f32c2ar167:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpe1d8f32c2ar168:FQ.R:=.eq (.v 13) (.k 64)
private noncomputable def lpe1d8f32c2ar169:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpe1d8f32c2ar170:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpe1d8f32c2ar171:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def lpe1d8f32c2ar172:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpe1d8f32c2ar173:FQ.R:=.le (.mul (64) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpe1d8f32c2ar174:FQ.R:=.le (.mul (2) (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe1d8f32c2ar175:FQ.R:=.le (.v 3) (.k 38)
private noncomputable def lpe1d8f32c2ar176:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (64) (.k 2))
private noncomputable def lpe1d8f32c2ar177:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar178:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lpe1d8f32c2ar179:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 7)
private noncomputable def lpe1d8f32c2ar180:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpe1d8f32c2ar181:FQ.R:=.le (.add (.k 37) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar182:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpe1d8f32c2ar183:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lpe1d8f32c2ar184:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpe1d8f32c2ar185:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpe1d8f32c2ar186:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpe1d8f32c2ar187:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lpe1d8f32c2ar188:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpe1d8f32c2ar189:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpe1d8f32c2ar190:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpe1d8f32c2ar191:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpe1d8f32c2ar192:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar193:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def lpe1d8f32c2ar194:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def lpe1d8f32c2ar195:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 3))
private noncomputable def lpe1d8f32c2ar196:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def lpe1d8f32c2ar197:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 25))
private noncomputable def lpe1d8f32c2ar198:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lpe1d8f32c2ar199:FQ.R:=.eq (.v 13) (.mul (2) (.k 64))
private noncomputable def lpe1d8f32c2ar200:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lpe1d8f32c2ar201:FQ.R:=.eq (.v 13) (.mul (3) (.k 64))
private noncomputable def lpe1d8f32c2ar202:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lpe1d8f32c2ar203:FQ.R:=.le (.mul (4) (.k 64)) (.v 11)
@[reducible] private noncomputable def lpe1d8f32c2ac0:List FQ.C:=[⟨[lpe1d8f32c2ar0,lpe1d8f32c2ar1],[1,1]⟩,⟨[lpe1d8f32c2ar1,lpe1d8f32c2ar0],[1,1]⟩]
private theorem lpe1d8f32c2ak0:FQ.allOk 1 lpe1d8f32c2ac0=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac1:List FQ.C:=[⟨[lpe1d8f32c2ar0,lpe1d8f32c2ar2,lpe1d8f32c2ar3],[1,2,1]⟩,⟨[lpe1d8f32c2ar4,lpe1d8f32c2ar0,lpe1d8f32c2ar5],[1,1,1]⟩]
private theorem lpe1d8f32c2ak1:FQ.allOk 2 lpe1d8f32c2ac1=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac2:List FQ.C:=[⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar2,lpe1d8f32c2ar7,lpe1d8f32c2ar8],[3,1,1,2]⟩]
private theorem lpe1d8f32c2ak2:FQ.allOk 3 lpe1d8f32c2ac2=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac3:List FQ.C:=[⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar9,lpe1d8f32c2ar10,lpe1d8f32c2ar11,lpe1d8f32c2ar12],[3,2,1,1,2]⟩,⟨[lpe1d8f32c2ar13,lpe1d8f32c2ar2,lpe1d8f32c2ar14,lpe1d8f32c2ar15,lpe1d8f32c2ar16],[2,1,1,3,3]⟩]
private theorem lpe1d8f32c2ak3:FQ.allOk 4 lpe1d8f32c2ac3=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac4:List FQ.C:=[⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar17,lpe1d8f32c2ar18,lpe1d8f32c2ar19,lpe1d8f32c2ar20],[1,2,2,1,1]⟩,⟨[lpe1d8f32c2ar13,lpe1d8f32c2ar21,lpe1d8f32c2ar22,lpe1d8f32c2ar23,lpe1d8f32c2ar24,lpe1d8f32c2ar25],[7,3,1,1,1,2]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar26,lpe1d8f32c2ar27,lpe1d8f32c2ar28,lpe1d8f32c2ar29,lpe1d8f32c2ar30],[2,1,4,5,4,5]⟩]
private theorem lpe1d8f32c2ak4:FQ.allOk 5 lpe1d8f32c2ac4=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac5:List FQ.C:=[⟨[lpe1d8f32c2ar13,lpe1d8f32c2ar21,lpe1d8f32c2ar22,lpe1d8f32c2ar31,lpe1d8f32c2ar32,lpe1d8f32c2ar33,lpe1d8f32c2ar34],[3,2,3,4,1,1,6]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar36,lpe1d8f32c2ar37,lpe1d8f32c2ar38,lpe1d8f32c2ar39,lpe1d8f32c2ar40],[5,3,3,3,1,6,-4]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar36,lpe1d8f32c2ar37,lpe1d8f32c2ar38,lpe1d8f32c2ar39,lpe1d8f32c2ar41],[5,3,3,3,1,6,-4]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar36,lpe1d8f32c2ar37,lpe1d8f32c2ar38,lpe1d8f32c2ar39,lpe1d8f32c2ar42],[5,3,3,3,1,6,4]⟩]
private theorem lpe1d8f32c2ak5:FQ.allOk 6 lpe1d8f32c2ac5=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac6:List FQ.C:=[⟨[lpe1d8f32c2ar13,lpe1d8f32c2ar21,lpe1d8f32c2ar43,lpe1d8f32c2ar44,lpe1d8f32c2ar45,lpe1d8f32c2ar46,lpe1d8f32c2ar47,lpe1d8f32c2ar48],[6,4,2,2,2,3,3,3]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar49,lpe1d8f32c2ar31,lpe1d8f32c2ar50,lpe1d8f32c2ar51,lpe1d8f32c2ar52,lpe1d8f32c2ar53,lpe1d8f32c2ar54],[3,1,2,-1,1,3,-5,-1]⟩,⟨[lpe1d8f32c2ar13,lpe1d8f32c2ar55,lpe1d8f32c2ar56,lpe1d8f32c2ar27,lpe1d8f32c2ar57,lpe1d8f32c2ar58,lpe1d8f32c2ar59,lpe1d8f32c2ar60],[8,3,9,6,4,1,3,6]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar61,lpe1d8f32c2ar31,lpe1d8f32c2ar62,lpe1d8f32c2ar63,lpe1d8f32c2ar57,lpe1d8f32c2ar64,lpe1d8f32c2ar65],[7,5,6,-5,1,5,5,9]⟩,⟨[lpe1d8f32c2ar66,lpe1d8f32c2ar67,lpe1d8f32c2ar68,lpe1d8f32c2ar57,lpe1d8f32c2ar69,lpe1d8f32c2ar28,lpe1d8f32c2ar70,lpe1d8f32c2ar71],[2,8,5,2,2,6,2,10]⟩]
private theorem lpe1d8f32c2ak6:FQ.allOk 7 lpe1d8f32c2ac6=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac7:List FQ.C:=[⟨[lpe1d8f32c2ar13,lpe1d8f32c2ar21,lpe1d8f32c2ar22,lpe1d8f32c2ar23,lpe1d8f32c2ar72,lpe1d8f32c2ar73,lpe1d8f32c2ar74,lpe1d8f32c2ar24,lpe1d8f32c2ar75],[7,3,1,1,2,4,1,5,2]⟩]
private theorem lpe1d8f32c2ak7:FQ.allOk 8 lpe1d8f32c2ac7=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac8:List FQ.C:=[⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar36,lpe1d8f32c2ar37,lpe1d8f32c2ar76,lpe1d8f32c2ar77,lpe1d8f32c2ar78,lpe1d8f32c2ar79,lpe1d8f32c2ar80,lpe1d8f32c2ar81],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar22,lpe1d8f32c2ar37,lpe1d8f32c2ar82,lpe1d8f32c2ar83,lpe1d8f32c2ar84,lpe1d8f32c2ar81,lpe1d8f32c2ar85,lpe1d8f32c2ar86],[4,4,2,2,6,1,-3,1,5,4]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar36,lpe1d8f32c2ar37,lpe1d8f32c2ar76,lpe1d8f32c2ar77,lpe1d8f32c2ar78,lpe1d8f32c2ar79,lpe1d8f32c2ar85,lpe1d8f32c2ar87],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar35,lpe1d8f32c2ar36,lpe1d8f32c2ar37,lpe1d8f32c2ar88,lpe1d8f32c2ar89,lpe1d8f32c2ar90,lpe1d8f32c2ar91,lpe1d8f32c2ar92,lpe1d8f32c2ar85],[5,7,3,1,1,6,-3,1,3,5]⟩,⟨[lpe1d8f32c2ar93,lpe1d8f32c2ar94,lpe1d8f32c2ar95,lpe1d8f32c2ar96,lpe1d8f32c2ar97,lpe1d8f32c2ar98,lpe1d8f32c2ar99,lpe1d8f32c2ar28,lpe1d8f32c2ar100,lpe1d8f32c2ar101],[9,3,18,60,45,13,13,73,9,90]⟩,⟨[lpe1d8f32c2ar6,lpe1d8f32c2ar55,lpe1d8f32c2ar102,lpe1d8f32c2ar27,lpe1d8f32c2ar57,lpe1d8f32c2ar103,lpe1d8f32c2ar104,lpe1d8f32c2ar105,lpe1d8f32c2ar106,lpe1d8f32c2ar107],[62,-10,6,4,20,1,32,34,40,2]⟩]
private theorem lpe1d8f32c2ak8:FQ.allOk 9 lpe1d8f32c2ac8=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac9:List FQ.C:=[⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar110,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar113,lpe1d8f32c2ar114,lpe1d8f32c2ar115,lpe1d8f32c2ar116,lpe1d8f32c2ar117,lpe1d8f32c2ar118,lpe1d8f32c2ar119],[2,6023571076,1782021117,25450583900,2698639211,401,418853814,301,1397028261,201,32725287947,1397028261,-16144915258,2794057524]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar110,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar121,lpe1d8f32c2ar113,lpe1d8f32c2ar115,lpe1d8f32c2ar118,lpe1d8f32c2ar86],[2,6023571076,37301365586,25450583900,2698639211,401,418853814,2794057524,65450575894,1397028562,32725288148,-16144915258,35519344469]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar116,lpe1d8f32c2ar124,lpe1d8f32c2ar125,lpe1d8f32c2ar126,lpe1d8f32c2ar127],[2,6023571076,83037484550,2698639612,418853814,2794057323,201,1397028562,16144915258,35904337024,12144665398,1397028562,22022604148,19323964134]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar116,lpe1d8f32c2ar118,lpe1d8f32c2ar125,lpe1d8f32c2ar128],[2,6023571076,4000249860,5877688890,22847360996,2698639612,418853814,2794057323,201,1397028562,26026398274,-12144665398,1397028562,2698640014]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar117,lpe1d8f32c2ar118,lpe1d8f32c2ar128,lpe1d8f32c2ar129],[12,36141426456,106883946760,23808157130,39999994802,2513122884,16764343938,1206,46558044813,79999984792,46558044813,-16869506756,116351744096,38175873441]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar118,lpe1d8f32c2ar128,lpe1d8f32c2ar130],[6,18070713228,71038688938,13441980984,22077400688,27423426836,35519345672,1256561442,8382171969,603,22603943164,27137175506,4191085686]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar110,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar116,lpe1d8f32c2ar117,lpe1d8f32c2ar118,lpe1d8f32c2ar128,lpe1d8f32c2ar129],[4,12047142152,3564042234,5397278422,802,837707628,5588114646,402,15519348271,39999992396,15519348271,-32289830516,25450583900,12725291147]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar116,lpe1d8f32c2ar118,lpe1d8f32c2ar130],[2,6023571076,5588112642,4480660328,25450583900,95417110,2794056722,418853814,2794057323,201,27137175506,-10556802616,1397028562]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar22,lpe1d8f32c2ar110,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar116,lpe1d8f32c2ar131,lpe1d8f32c2ar132,lpe1d8f32c2ar133,lpe1d8f32c2ar134],[2,6023571076,1103823225,20114219729,2698639612,2794057323,201,1397028562,1034447047,29539883341,24521992340,4582434171,209426907,8770971909]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar118,lpe1d8f32c2ar132,lpe1d8f32c2ar129,lpe1d8f32c2ar135],[2,6023571076,89692353012,21543125104,24241764716,418853814,2794057323,201,31516480964,32725288148,32338613372,15758240482,30119452402,68722429440]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar136,lpe1d8f32c2ar116,lpe1d8f32c2ar131,lpe1d8f32c2ar130],[10,30117855380,80724576290,11846499024,106139314268,21590690782,35083888842,2094269070,13970286615,1005,10556802616,82901864450,10556802616,17541945426]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar118,lpe1d8f32c2ar131,lpe1d8f32c2ar132,lpe1d8f32c2ar10],[2,6023571076,89692353012,21543125104,24241764716,418853814,2794057323,201,1397028562,32725288148,40822138008,47086501674,24241765118,38602977038]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar116,lpe1d8f32c2ar131,lpe1d8f32c2ar137,lpe1d8f32c2ar138],[2,6023571076,401717965,32988041770,1489898126,4188537738,2794057323,201,1397028562,6318986478,24957449170,13262854928,209426907,2882061936]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar139,lpe1d8f32c2ar22,lpe1d8f32c2ar110,lpe1d8f32c2ar111,lpe1d8f32c2ar120,lpe1d8f32c2ar140,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar123,lpe1d8f32c2ar116,lpe1d8f32c2ar117,lpe1d8f32c2ar141],[2,6023571076,17485256736,47543230984,1860932386,837707226,2794057323,418853814,201,1397028562,15390986060,34400705010,1815882376,8910166060]⟩,⟨[lpe1d8f32c2ar108,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar142,lpe1d8f32c2ar113,lpe1d8f32c2ar123,lpe1d8f32c2ar143,lpe1d8f32c2ar144],[6,18070713228,84480670324,35772593200,27423426434,35519345270,1256561442,8382172572,1206,4191085686,13695194120,27137175104,24870559335]⟩]
private theorem lpe1d8f32c2ak9:FQ.allOk 13 lpe1d8f32c2ac9=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac10:List FQ.C:=[⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar139,lpe1d8f32c2ar13,lpe1d8f32c2ar76,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar146,lpe1d8f32c2ar113,lpe1d8f32c2ar147,lpe1d8f32c2ar148,lpe1d8f32c2ar149],[2,6023571076,240,4480660127,5278401107,5373818418,8072458030,418853814,2794057524,201,1397028562,400,11301971582,7710161880]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar110,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar113,lpe1d8f32c2ar147,lpe1d8f32c2ar150,lpe1d8f32c2ar151,lpe1d8f32c2ar53,lpe1d8f32c2ar152,lpe1d8f32c2ar153,lpe1d8f32c2ar104],[1,3011785538,18650683314,1349319806,209426907,1397028762,698514281,200,120,11301971582,19999996880,8290186445,9687214806,201]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar154,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar155,lpe1d8f32c2ar113,lpe1d8f32c2ar114,lpe1d8f32c2ar147,lpe1d8f32c2ar150,lpe1d8f32c2ar148,lpe1d8f32c2ar156],[1,3011785538,21930614961,14411883369,47708555,1397028361,209426907,1397028762,67,698514214,67,200,120,8290186445,5278401308]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar75,lpe1d8f32c2ar22,lpe1d8f32c2ar154,lpe1d8f32c2ar110,lpe1d8f32c2ar121,lpe1d8f32c2ar113,lpe1d8f32c2ar157,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar160,lpe1d8f32c2ar161,lpe1d8f32c2ar162,lpe1d8f32c2ar119,lpe1d8f32c2ar163],[1,29887282161,92182491867,574977991,1349319806,2094268869,698514281,3011785538,458758334,2423409537,27901877719,31393175150,8224767155,559321134,209426907]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar110,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar113,lpe1d8f32c2ar159,lpe1d8f32c2ar161,lpe1d8f32c2ar164,lpe1d8f32c2ar149,lpe1d8f32c2ar162,lpe1d8f32c2ar165,lpe1d8f32c2ar166,lpe1d8f32c2ar167,lpe1d8f32c2ar168],[2,6023571076,2698639612,2794057323,201,1397028562,22995345511,21857078240,35775559819,25747275853,12260996170,6648358294,14252718147,209426907,45990690622]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar113,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar161,lpe1d8f32c2ar149,lpe1d8f32c2ar162,lpe1d8f32c2ar169,lpe1d8f32c2ar168,lpe1d8f32c2ar2,lpe1d8f32c2ar1],[6,18070713228,8465397964,8382171969,603,4191085686,50179229162,144254880276,33513399006,132565596420,36782988510,628280721,87792842704,8095918836,31794230928]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar154,lpe1d8f32c2ar170,lpe1d8f32c2ar110,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar155,lpe1d8f32c2ar113,lpe1d8f32c2ar147,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar171,lpe1d8f32c2ar172,lpe1d8f32c2ar173],[1,3011785538,19999996813,16362644408,1349319806,209426907,1397028762,67,698514281,32725289150,120,-16362644475,34122317311,38650680127,4036229015]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar121,lpe1d8f32c2ar122,lpe1d8f32c2ar113,lpe1d8f32c2ar114,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar168,lpe1d8f32c2ar174,lpe1d8f32c2ar175],[4,12047142152,105841830597,32580125147,37977404371,837707628,11176229292,5588115048,2022602271,771454853,33932201113,771454853,1542908906,33932200633,43664976622]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar139,lpe1d8f32c2ar13,lpe1d8f32c2ar110,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar113,lpe1d8f32c2ar147,lpe1d8f32c2ar176,lpe1d8f32c2ar171,lpe1d8f32c2ar177,lpe1d8f32c2ar149],[2,6023571076,240,37301366388,2698639612,418853814,2794057323,201,1397028562,400,8290186445,2794056722,32725288950,39999994000]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar113,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar168,lpe1d8f32c2ar174,lpe1d8f32c2ar53,lpe1d8f32c2ar178,lpe1d8f32c2ar104],[1,3011785538,21832488311,2686909209,4036229015,209426907,1397028762,698514281,13941172356,5650985791,11301971382,13941172236,-10086091416,5650985791,201]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar121,lpe1d8f32c2ar114,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar168,lpe1d8f32c2ar176,lpe1d8f32c2ar179,lpe1d8f32c2ar180,lpe1d8f32c2ar181],[3,9035356614,20000021840,15952043702,20000003120,628280721,8382171969,2095542843,360,2095542843,4191085086,13483051089,20000003723,4191086286,11183470028]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar154,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar182,lpe1d8f32c2ar114,lpe1d8f32c2ar147,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar176,lpe1d8f32c2ar119,lpe1d8f32c2ar183],[5,15058927690,38856221177,2366936333,27375718281,34122317311,1047134535,1005,3492571405,27137176506,600,-13568587753,13941172236,6985143810,17061159158]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar168,lpe1d8f32c2ar184,lpe1d8f32c2ar174,lpe1d8f32c2ar175],[4,12047142152,105841830597,32580125147,37977404371,837707628,5588114646,402,771454853,33932201113,771454853,1542908906,2022602271,33932200633,43664976622]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar139,lpe1d8f32c2ar13,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar147,lpe1d8f32c2ar176,lpe1d8f32c2ar179,lpe1d8f32c2ar184,lpe1d8f32c2ar177],[2,6023571076,240,10000010500,7301358888,9999998500,418853814,2794057323,201,400,8290186445,7205941778,1397028562,12725291950]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar22,lpe1d8f32c2ar154,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar120,lpe1d8f32c2ar140,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar147,lpe1d8f32c2ar159,lpe1d8f32c2ar176,lpe1d8f32c2ar185],[2,6023571076,72014320718,83714768360,11714171298,34355655000,37054294612,2794057323,418853814,201,1397028562,68801410420,-34400705010,27306421326,36216587386]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar139,lpe1d8f32c2ar110,lpe1d8f32c2ar121,lpe1d8f32c2ar114,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar186,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar119,lpe1d8f32c2ar187,lpe1d8f32c2ar163],[24,72282852912,270522490192,32383675344,50262452856,16764342744,144866352760,476494629864,50262452856,574573655312,197394411720,479999928000,12558953186,61768145,4964477623]⟩]
private theorem lpe1d8f32c2ak10:FQ.allOk 14 lpe1d8f32c2ac10=true:=by decide +kernel
@[reducible] private noncomputable def lpe1d8f32c2ac11:List FQ.C:=[⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar110,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar159,lpe1d8f32c2ar188,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar165,lpe1d8f32c2ar166,lpe1d8f32c2ar167],[2,6023571076,25713077962,2698639612,2794057323,201,1397028562,23693859792,16014024422,47387719184,12260996170,38603814834,18806382994,1396179166,209426907]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar110,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar159,lpe1d8f32c2ar188,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar189,lpe1d8f32c2ar166,lpe1d8f32c2ar190],[2,6023571076,25713077962,2698639612,2794057323,201,1397028562,23693859792,16014024422,47387719184,12260996170,38603814834,18806382994,20202562160,209426907]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar159,lpe1d8f32c2ar188,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar189,lpe1d8f32c2ar191,lpe1d8f32c2ar2,lpe1d8f32c2ar129],[6,18070713228,280363955122,8382171969,603,150537687486,144254880276,267561975966,288509759352,36782988510,213375845702,80810249282,628280721,8095918836,146346601800]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar136,lpe1d8f32c2ar147,lpe1d8f32c2ar159,lpe1d8f32c2ar188,lpe1d8f32c2ar149,lpe1d8f32c2ar191,lpe1d8f32c2ar2,lpe1d8f32c2ar130,lpe1d8f32c2ar192,lpe1d8f32c2ar193],[2,6023571076,39581152186,2794057323,201,6109027780,16406594100,-8203296850,8377076040,44188532140,209426907,2698639612,7506056342,24521992340,31766264602]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar13,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar159,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar191,lpe1d8f32c2ar2,lpe1d8f32c2ar194,lpe1d8f32c2ar195],[2,6023571076,8377076040,39581152186,2794057323,201,50179229162,48084960092,96169919784,12260996170,44188532140,209426907,2698639612,89187325322,48782200600]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar75,lpe1d8f32c2ar13,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar159,lpe1d8f32c2ar186,lpe1d8f32c2ar168,lpe1d8f32c2ar149,lpe1d8f32c2ar191,lpe1d8f32c2ar2,lpe1d8f32c2ar196,lpe1d8f32c2ar197],[2,6023571076,2198026962,15320943926,2794057323,201,1397028562,-697240508,4852041652,18013685192,44188532140,209426907,2698639612,24521992340,3525034226]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar159,lpe1d8f32c2ar186,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar189,lpe1d8f32c2ar191,lpe1d8f32c2ar2,lpe1d8f32c2ar1,lpe1d8f32c2ar174],[2,6023571076,2794057323,201,1397028562,-697240508,9756440120,37631279064,12260996170,48360254954,4171722814,209426907,2698639612,857602786,1379364242]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar139,lpe1d8f32c2ar110,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar114,lpe1d8f32c2ar150,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar186,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar149,lpe1d8f32c2ar198],[6,18070713228,25648751260,8095918836,8382171969,603,4191085686,85961521758,36216588190,119123657466,12565613214,143643413828,49348602930,34038460242,1256561442]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar109,lpe1d8f32c2ar13,lpe1d8f32c2ar110,lpe1d8f32c2ar120,lpe1d8f32c2ar140,lpe1d8f32c2ar113,lpe1d8f32c2ar150,lpe1d8f32c2ar159,lpe1d8f32c2ar188,lpe1d8f32c2ar168,lpe1d8f32c2ar162,lpe1d8f32c2ar53,lpe1d8f32c2ar178,lpe1d8f32c2ar104],[1,3011785538,50678731555,1349319806,1397028762,209426907,698514281,38520282478,20272795720,38310855451,40545591240,4873936643,-18520285478,20063368813,201]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar139,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar155,lpe1d8f32c2ar113,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar160,lpe1d8f32c2ar199,lpe1d8f32c2ar200],[1,1003928566,2240330097,6701721207,2686909209,4036229015,209426907,1397028762,67,698514281,1003928446,3011785271,2639200520,-1003928980,-3011785538]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar139,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar155,lpe1d8f32c2ar113,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar160,lpe1d8f32c2ar201,lpe1d8f32c2ar202],[3,3011785698,6720990291,20105163621,8060727627,12108687045,628280721,4191086286,201,2095542843,3011785338,9035355813,7917601560,-1402,3011785538]⟩,⟨[lpe1d8f32c2ar145,lpe1d8f32c2ar139,lpe1d8f32c2ar13,lpe1d8f32c2ar22,lpe1d8f32c2ar35,lpe1d8f32c2ar111,lpe1d8f32c2ar112,lpe1d8f32c2ar120,lpe1d8f32c2ar122,lpe1d8f32c2ar113,lpe1d8f32c2ar157,lpe1d8f32c2ar158,lpe1d8f32c2ar159,lpe1d8f32c2ar160,lpe1d8f32c2ar203],[2,2007856998,4480660328,13403443352,5373818418,8072458030,418853814,2794057323,201,1397028562,4015713116,2007856758,6023570274,5278401308,2007857960]⟩]
private theorem lpe1d8f32c2ak11:FQ.allOk 14 lpe1d8f32c2ac11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE6463x268p0r0:EvenRules53 64 ⟨20000003000,18650683194,-19999997000,8072458030,8290186445,-16362644074,-9687214806,698514281,3011785538,16362644194,209426907,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos yn ay ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 un yn ezr d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pos h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lpe1d8f32c2ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lpe1d8f32c2ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 6 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut ay erz az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut erz d0x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact False.elim (FQ.f5 lpe1d8f32c2ak4 0 h.q.he.2 d0x0 d1x1 d1x2 d2x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d1x1 d1x2 d1x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x2 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ya erz d1x1 d2x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 11 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay ez erz d1x1 d1x3 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.so h.pay.pole.1 h.pay.floor ut ay ez erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpe1d8f32c2ak9 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 uk yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 ur yn hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 yn hg ie d0x0 d1x0 d1x2 d1x3 d1x5
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 2 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 av yn ay hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (21) with d0x0|d0x0
  ·rcases step53 r (42) with d1x0|d1x0
   ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 0 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d1x0)
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact False.elim (FQ.f9 lpe1d8f32c2ak8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d3x0)
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lpe1d8f32c2ak0 0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un yn cm lm high.eq high.w2 d0x0 d3x0 d4x0 d5x1
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 4 ζ h.q.hc h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3 d5x0
       ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
      ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 5 ζ h.q.hc h.q.he.2 h.pay.pole.1 ut yn lm high.eq d0x0 d2x0 d3x0 d4x3 d5x0 d6x0 d7x0
         ·exact False.elim (FQ.f3 lpe1d8f32c2ak2 0 h.q.he.2 d2x0 d4x1 d7x0)
        ·exact False.elim (FQ.f4 lpe1d8f32c2ak3 0 h.q.he.2 h.bi d2x0 d4x1 d6x0)
       ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
       ·exact False.elim (FQ.f6 lpe1d8f32c2ak5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d0x0 d5x0)
      ·exact False.elim (FQ.f7 lpe1d8f32c2ak6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1)
      ·exact False.elim (FQ.f7 lpe1d8f32c2ak6 0 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d4x1)
    ·exact False.elim (FQ.f7 lpe1d8f32c2ak6 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d0x0 d2x0 d2x1)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·rcases step53 i (0) with d5x0|d5x0
       ·exact False.elim (FQ.f9 lpe1d8f32c2ak8 1 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq d2x0 d4x0 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lpe1d8f32c2ak8 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 6 ζ h.q.hc h.q.hv.2 h.q.ha h.bi h.pay.pos h.pay.pole.1 av yn hg ie high.eq d3x0 d5x0 d6x0
      ·rcases step53 k (38) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 7 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos un ut yn ay ie high.eq d1x0 d4x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 8 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ut yn hg d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 9 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 yn ie high.eq d1x0 d4x0 d6x0 d6x1 d6x5
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 lpe1d8f32c2ak1 0 d4x0 d5x0 d6x0)
        ·rcases step53 k (37) with d7x0|d7x0
         ·exact False.elim (FQ.f5 lpe1d8f32c2ak4 1 h.q.hv.1 h.q.hv.2 h.b0 h.so d3x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 10 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos un ay ie high.eq d1x0 d2x0 d3x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 11 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos um ay hg ie high.eq d2x0 d4x0 d5x2
      ·exact False.elim (FQ.f8 lpe1d8f32c2ak7 0 h.q.hv.1 h.q.hv.2 h.b0 h.so high.eq d1x0 d2x0 d3x0 d4x0)
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact False.elim (FQ.f2 lpe1d8f32c2ak1 1 ay d4x1 d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (25) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lpe1d8f32c2ak8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq d2x0 d4x1 d6x0)
        ·rcases step53 k (38) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 12 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut ay ie high.eq d1x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut hg d2x0 d3x0 d5x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay hg high.eq d2x0 d4x2
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 lpe1d8f32c2ak0 0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak10 15 ζ h.q.hc h.q.he.1 h.bi un ay lm high.eq high.w5 d1x0 d2x0 d3x0 d4x0 d4x1 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 lpe1d8f32c2ak0 1 d4x0 d5x0)
       ·exact False.elim (FQ.f7 lpe1d8f32c2ak6 2 h.q.hi high.eq d0x0 d1x0 d3x0 d4x1 d4x2 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 1 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x2 d5x3
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 2 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d5x3 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact False.elim (FQ.f9 lpe1d8f32c2ak8 4 ya lm high.w5 d1x0 d2x0 d3x0 d4x1 d7x0 d8x0 d10x0)
            ·rcases step53 p (156) with d11x0|d11x0
             ·exact False.elim (FQ.f9 lpe1d8f32c2ak8 5 h.q.he.2 high.eq high.w5 d1x0 d3x0 d5x3 d7x0 d9x0 d10x0 d11x0)
             ·rcases step53 w (87) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 3 ζ h.q.hc h.q.hi h.pay.pole.1 ut ya hg high.eq d0x0 d3x0 d5x3 d6x0 d8x0 d10x0 d12x0
              ·exact False.elim (FQ.f5 lpe1d8f32c2ak4 2 h.q.he.2 high.w5 d1x0 d7x0 d9x0 d12x0)
           ·rcases step53 r (46) with d10x0|d10x0
            ·exact False.elim (FQ.f4 lpe1d8f32c2ak3 1 h.q.hi d3x0 d4x1 d9x0 d10x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 4 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq d1x0 d2x0 d3x0 d5x3 d6x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact False.elim (FQ.f7 lpe1d8f32c2ak6 3 h.q.he.2 ya hg high.eq high.w5 d7x0 d11x0 d12x0)
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact False.elim (FQ.f7 lpe1d8f32c2ak6 4 high.w5 d1x0 d2x0 d3x0 d4x1 d7x0 d12x0 d13x0)
               ·rcases splitGap53 h.q.hp (by decide) (25) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 5 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d3x0 d5x3 d6x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 6 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d3x0 d4x1 d5x3 d6x0 d7x0 d14x0
         ·exact False.elim (FQ.f3 lpe1d8f32c2ak2 0 h.q.he.2 d3x0 d4x1 d7x0)
        ·exact False.elim (FQ.f4 lpe1d8f32c2ak3 0 h.q.he.2 h.bi d3x0 d4x1 d6x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 7 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 7 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d1x0 d2x0 d3x0 d4x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor yn ie high.eq d0x0 d1x0 d2x0 d3x0 d3x1 d3x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 9 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpe1d8f32c2ak11 11 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE6463x268p0r0
